module
public import Codimension.TorusLatticeSeparation
import Mathlib.Tactic

@[expose] public section
open Set ContinuousLinearMap

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance majorantHessianNormedGroup {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable def torusLatticeVec {n : ℕ} (m : Fin n → ℤ) : Ambient n :=
  WithLp.toLp 2 (fun i => (m i : ℝ))

/-- All noncentral Gaussian lattice images admit one summable bound,
uniform in space on the central half cube and in positive Brownian time≤1. -/
theorem exists_torusGreen_image_majorant :
    ∃ B : (Fin 3 → ℤ) → ℝ, Summable B ∧ (∀ m, 0 ≤ B m) ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ x : Ambient 3, (∀ i, |x i| ≤ 1/2) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖gaussianHeatKernel 3 t (torusLatticeVec m+x)‖ ≤ B m ∧
      ‖fderiv ℝ (gaussianHeatKernel 3 t) (torusLatticeVec m+x)‖ ≤ B m ∧
      ‖gaussianHeatKernelHessian t (torusLatticeVec m+x)‖ ≤ B m := by
  obtain ⟨C,hC,hCb⟩ := exists_gaussianShortEnvelope_3d (ρ := 1/2) (by norm_num)
  let B (m : Fin 3 → ℤ) := C * Real.exp (-(‖torusLatticeVec m‖^2/32))
  refine ⟨B, (summable_central_lattice_gaussian (n := 3)).mul_left C,
    (fun m => mul_nonneg hC (Real.exp_nonneg _)),?_⟩
  intro m hm x hx t ht ht'
  let z := torusLatticeVec m+x
  have hz₁ : 1/2 ≤ ‖z‖ := norm_nonzero_lattice_add_central_separated hm (WithLp.ofLp x) hx
  have hz₂ : ‖torusLatticeVec m‖/2 ≤ ‖z‖ := norm_lattice_add_central_lower m (WithLp.ofLp x) hx
  have he : Real.exp (-(‖z‖^2/8)) ≤ Real.exp (-(‖torusLatticeVec m‖^2/32)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hz₂, norm_nonneg z,norm_nonneg (torusLatticeVec m)]
  have hb := (hCb t ht ht' z hz₁).trans (mul_le_mul_of_nonneg_left he hC)
  obtain ⟨h₀,h₁,h₂⟩ := gaussianHeatKernel_short_derivative_envelope ht ht' z
  norm_num only [Nat.cast_ofNat] at h₀ h₁ h₂
  rw [show -(3:ℝ)/2 = -(3/2) by ring] at hb
  exact ⟨h₀.trans hb,h₁.trans hb,h₂.trans hb⟩

end Codimension
