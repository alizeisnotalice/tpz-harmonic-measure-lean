module
public import Codimension.TorusBellmanPotentialPDE
public import Codimension.BellmanCompactBounds
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped NNReal ENNReal Laplacian Matrix

noncomputable local instance torusBellmanDominationHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusBellmanDominationHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem norm_torusHeatFloorLift_le {d : Type*} [Fintype d] (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ d) :
    ‖torusHeatFloorLift M hm B hb ell t x‖ ≤
      ‖ell‖ * B + ‖(show Mat3 from ((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))‖ := by
  have hB := (norm_nonneg _).trans (hb 0 0 0)
  have hnorm : ‖(fun i j => torusHeatMaskEntry M hm B hb i j t x : Mat3)‖ ≤ B := by
    refine (pi_norm_le_iff_of_nonneg hB).2 fun i => (pi_norm_le_iff_of_nonneg hB).2 fun j => ?_
    unfold torusHeatMaskEntry
    rw [unitTorusHeatLift_real_eq_repr ht.le (fun y => M y i j) (hm i j) B (fun y => hb y i j) x]
    apply abs_le.mpr
    exact torusRealHeatRep_bounds (t := t.toNNReal)
      (by simpa [Real.coe_toNNReal _ ht.le] using ht)
      _ (hm i j) B (fun y => hb y i j)
      (fun y => abs_le.mp (by simpa only [Real.norm_eq_abs] using hb y i j)) _
  unfold torusHeatFloorLift spectralFloorMask
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  change ‖ell • (fun i j => torusHeatMaskEntry M hm B hb i j t x : Mat3)‖ ≤ ‖ell‖ * B
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

theorem torusHeatFloorLift_uniform_time_bound {n : ℕ} (M : UnitAddTorus (Fin (n+1)) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ a, ∀ x : EuclideanSpace ℝ (Fin (n+1)),
      ‖(1/2:ℝ) • Δ (torusHeatFloorLift M hm B hb ell s) x‖ ≤ C := by
  classical
  choose C hC hbound using fun i j => torusHeatMaskEntry_uniform_time_bound M hm B hb ha i j
  let S := ∑ i, ∑ j, C i j
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  refine ⟨‖ell‖*S, mul_nonneg (norm_nonneg _) hS,?_⟩
  intro s hs x
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hS)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hS)).2 fun j => ?_
  let e : Mat3 →L[ℝ] ℝ := (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)
  have h := e.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_torusHeatFloorLift_half_laplacian M hm B hb ell (ha.trans_le hs) x)
  have h' := (hasDerivAt_unitTorusHeatLift_real_eq_half_laplacian
    (ha.trans_le hs) ((memLp_bounded_real_to_complex _ (hm i j) B
    (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))) x).const_mul ell
  have h'' := h'.add_const ((((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j)
  have he : ((1/2:ℝ) • Δ (torusHeatFloorLift M hm B hb ell s) x) i j =
      ell * (Δ (torusHeatMaskEntry M hm B hb i j s) x / 2) := h.unique h''
  rw [he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hbound i j s hs x).trans ((Finset.single_le_sum (fun j _ => hC i j)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i)))

end Codimension
