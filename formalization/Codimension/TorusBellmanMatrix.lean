module
public import Codimension.TorusActualDeBruijn
public import Codimension.BellmanEntropyAssembly
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section
open MeasureTheory InnerProductSpace
open scoped NNReal ENNReal Laplacian Matrix

noncomputable local instance torusBellmanMatrixHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusBellmanMatrixHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

variable {d : Type*} [Fintype d]

/-- The real spatial lift for the individual entries of the input mask. -/
noncomputable def torusHeatMaskEntry (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (i j : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  (unitTorusHeatLift t ((memLp_bounded_real_to_complex _ (hm i j) B
    (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))) x).re

/-- Applying the Fourier heat flow to the input mask and then adding the floor. -/
noncomputable def torusHeatFloorLift (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell t : ℝ) (x : EuclideanSpace ℝ d) : Mat3 :=
  spectralFloorMask ell (fun i j => torusHeatMaskEntry M hm B hb i j t x)

theorem contDiff_torusHeatFloorLift (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (torusHeatFloorLift M hm B hb ell t) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ 2 (fun x => ell * torusHeatMaskEntry M hm B hb i j t x +
    (((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j)
  have he : ContDiff ℝ 2 (torusHeatMaskEntry M hm B hb i j t) :=
    Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift ht _)
  exact (contDiff_const.mul he).add contDiff_const

theorem torusHeatFloorLift_valid (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) {ell t : ℝ} (hell : 0 ≤ ell) (hell₁ : ell < 1)
    (ht : 0 < t)
    (hM : ∀ y, Matrix.PosSemidef (M y) ∧ Matrix.trace (M y) = 1) (x : EuclideanSpace ℝ d) :
    let U : Matrix (Fin 3) (Fin 3) ℝ := torusHeatFloorLift M hm B hb ell t x
    U.PosDef ∧ U.trace = 1 ∧ (U - ((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  have hr (i j : Fin 3) := unitTorusHeatLift_real_eq_repr ht.le (fun y => M y i j)
    (hm i j) B (fun y => hb y i j) x
  change _ ∧ _ ∧ _
  simp only [torusHeatFloorLift,torusHeatMaskEntry,hr]
  exact torusRealHeatRep_matrix_floor
    (t := t.toNNReal) (by simpa [Real.coe_toNNReal _ ht.le] using ht)
    M hell hell₁ hM hm hb _

theorem hasDerivAt_torusHeatFloorLift_entry (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ d) (i j : Fin 3) :
    HasDerivAt (fun s => torusHeatFloorLift M hm B hb ell s x i j)
      (Δ (fun z => torusHeatFloorLift M hm B hb ell t z i j) x / 2) t := by
  let f := torusHeatMaskEntry M hm B hb i j t
  let c := (((1-ell)/3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j
  have hD : HasDerivAt (fun s => torusHeatMaskEntry M hm B hb i j s x) (Δ f x / 2) t :=
    hasDerivAt_unitTorusHeatLift_real_eq_half_laplacian ht _ x
  change HasDerivAt (fun s => ell * torusHeatMaskEntry M hm B hb i j s x + c)
    (Δ (fun z => ell * f z + c) x / 2) t
  have hF : ContDiff ℝ 2 f := Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift ht _)
  have hl : Δ (fun z => ell * f z + c) x = ell * Δ f x := by
    have he : (fun z => ell * f z + c) = ell • f + fun _ => c := rfl
    rw [he,(show ContDiffAt ℝ 2 (ell • f) x from (contDiff_const.mul hF).contDiffAt).laplacian_add contDiffAt_const,
      laplacian_smul ell hF.contDiffAt,laplacian_const]
    simp
  rw [hl,mul_div_assoc]
  exact (hD.const_mul ell).add_const c

theorem hasDerivAt_torusHeatFloorLift (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ d) :
    HasDerivAt (fun s => torusHeatFloorLift M hm B hb ell s x)
      (fun i j => Δ (fun z => torusHeatFloorLift M hm B hb ell t z i j) x / 2) t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_torusHeatFloorLift_entry M hm B hb ell ht x i j

theorem torusHeatMaskEntry_uniform_time_bound (M : UnitAddTorus d → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) {a : ℝ} (ha : 0 < a) (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ a, ∀ x : EuclideanSpace ℝ d,
      ‖Δ (torusHeatMaskEntry M hm B hb i j s) x / 2‖ ≤ C := by
  let g := (memLp_bounded_real_to_complex _ (hm i j) B
    (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))
  obtain ⟨C,hC,hbound⟩ := torusBrownianTimeDerivative_uniform_bound ha g
  refine ⟨C,hC,?_⟩
  intro s hs x
  let y : UnitAddTorus d := fun k => (x k : UnitAddCircle)
  let L : C(UnitAddTorus d,ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousMap.evalCLM ℝ y)
  have hD : HasDerivAt (fun v => torusHeatMaskEntry M hm B hb i j v x)
      (torusBrownianTimeDerivative s g y).re s :=
    L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_unitTorusBrownianHeat_geometric_rep s (ha.trans_le hs) g)
  change ‖Δ (fun z => (unitTorusHeatLift s g z).re) x / 2‖ ≤ C
  rw [← hD.unique (hasDerivAt_unitTorusHeatLift_real_eq_half_laplacian (ha.trans_le hs) g x)]
  exact (Complex.abs_re_le_norm _).trans (((torusBrownianTimeDerivative s g).norm_coe_le_norm
    y).trans (hbound s hs))

theorem torusHeatFloorLift_insertNth_periodic {n : ℕ} (M : UnitAddTorus (Fin (n+1)) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell t : ℝ)
    (i : Fin (n+1)) (y : Fin n → ℝ) (u : ℝ) :
    torusHeatFloorLift M hm B hb ell t (WithLp.toLp 2 (i.insertNth (u+1) y)) =
      torusHeatFloorLift M hm B hb ell t (WithLp.toLp 2 (i.insertNth u y)) := by
  unfold torusHeatFloorLift
  congr 1
  funext j k
  exact congrArg (fun z => (unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (t/2)
    ((memLp_bounded_real_to_complex _ (hm j k) B (fun y => hb y j k)).toLp
    (fun v => (M v j k : ℂ))) z).re) (unitTorusQuotient_insertNth_periodic i y u)

end Codimension
