module
public import Codimension.TorusGreenActualRiesz
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory
open scoped Matrix

namespace Codimension

/-- Insert the rank-one projection only where the directional curvature
is positive; the isotropic comparison elsewhere preserves mass one. -/
noncomputable def spectralObservationMask {X : Type*}
    (S : Set X) (v : S → EuclideanSpace ℝ (Fin 3)) (x : X) :
    Matrix (Fin 3) (Fin 3) ℝ := by
  classical
  exact if hx : x ∈ S then Matrix.vecMulVec (WithLp.ofLp (v ⟨x,hx⟩)) (WithLp.ofLp (v ⟨x,hx⟩))
    else (1/3:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem spectralObservationMask_valid {X : Type*}
    (S : Set X) (v : S → EuclideanSpace ℝ (Fin 3)) (hv : ∀ x, ‖v x‖ = 1)
    (x : X) : (spectralObservationMask S v x).PosSemidef ∧
      (spectralObservationMask S v x).trace = 1 := by
  classical
  unfold spectralObservationMask
  by_cases hx : x ∈ S
  · rw [dif_pos hx]
    constructor
    · simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp (v ⟨x,hx⟩))
    · rw [Matrix.trace_vecMulVec]
      have h := EuclideanSpace.norm_sq_eq (v ⟨x,hx⟩)
      rw [hv,one_pow] at h
      rw [dotProduct]
      rw [h]
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.norm_eq_abs,← pow_two, sq_abs,pow_two]
  · rw [dif_neg hx]
    constructor
    · exact Matrix.PosSemidef.one.smul (by norm_num)
    · simp [Matrix.trace_smul,Matrix.trace_one]

theorem spectralObservationMask_measurable_entries {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) (v : S → EuclideanSpace ℝ (Fin 3)) (hv : Measurable v)
    (i j : Fin 3) : Measurable (fun x => spectralObservationMask S v x i j) := by
  classical
  have hvi : Measurable (fun x => v x i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp hv
  have hvj : Measurable (fun x => v x j) :=
    (PiLp.continuous_apply 2 _ j).measurable.comp hv
  have he : (fun x => spectralObservationMask S v x i j) = (fun x =>
      if hx : x ∈ S then v ⟨x,hx⟩ i * v ⟨x,hx⟩ j
      else (((1/3:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [spectralObservationMask,hx,Matrix.vecMulVec]
  rw [he]
  exact Measurable.dite (hvi.mul hvj) measurable_const hS

theorem spectralObservationMask_abs_le_one {X : Type*}
    (S : Set X) (v : S → EuclideanSpace ℝ (Fin 3)) (hv : ∀ x, ‖v x‖ = 1)
    (x : X) (i j : Fin 3) : ‖spectralObservationMask S v x i j‖ ≤ 1 := by
  classical
  by_cases hx : x ∈ S
  · have hcoord (k : Fin 3) : ‖v ⟨x,hx⟩ k‖ ≤ 1 :=
      (PiLp.norm_apply_le (v ⟨x,hx⟩) k).trans_eq (hv _)
    rw [spectralObservationMask,dif_pos hx]
    change ‖v ⟨x,hx⟩ i * v ⟨x,hx⟩ j‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (hcoord i) (hcoord j) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · rw [spectralObservationMask,dif_neg hx]
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij] <;> norm_num

end Codimension
