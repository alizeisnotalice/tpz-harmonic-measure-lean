module
public import Codimension.TorusShortHeatDensity
public import Codimension.GaussianConvolutionHeat
public import Codimension.GaussianPolynomialAbsorption
import Mathlib.Tactic

@[expose] public section
open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance envelopeHessianNormedGroup {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance envelopeHessianNormedSpace {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

theorem norm_gaussianHeatKernelGradient_radial {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Ambient n) :
    ‖fderiv ℝ (gaussianHeatKernel n v) z‖ = gaussianHeatKernel n v z * (‖z‖/v) := by
  rw [(hasFDerivAt_gaussianHeatKernel hv z).fderiv,norm_smul,innerSL_apply_norm]
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (gaussianHeatKernel_pos hv _),abs_of_pos hv]
  ring

theorem norm_gaussianHeatKernelHessian_radial {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Ambient n) :
    ‖gaussianHeatKernelHessian v z‖ ≤
      gaussianHeatKernel n v z * (v⁻¹ + ‖z‖^2/v^2) := by
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  let p := gaussianHeatKernel n v z
  have hp : 0 < p := gaussianHeatKernel_pos hv z
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [innerSL_apply_norm,one_mul]
  have hLz : ‖L z‖ = ‖z‖ := by
    change ‖innerSL ℝ z‖ = ‖z‖
    rw [innerSL_apply_norm]
  change ‖(-p/v) • L + (p/v^2) • (L z).smulRight (L z)‖ ≤ _
  calc
    _ ≤ ‖(-p/v) • L‖ + ‖(p/v^2) • (L z).smulRight (L z)‖ := norm_add_le _ _
    _ ≤ ‖-p/v‖*‖L‖ + ‖p/v^2‖*‖(L z).smulRight (L z)‖ :=
      add_le_add (opNorm_smul_le _ _) (opNorm_smul_le _ _)
    _ ≤ (p/v)*1 + (p/v^2)*(‖z‖*‖z‖) := by
      rw [norm_smulRight_apply,hLz,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_neg,
        abs_of_pos hp,abs_of_pos hv,abs_of_nonneg (div_nonneg hp.le (sq_nonneg _))]
      exact add_le_add (mul_le_mul_of_nonneg_left hL (div_nonneg hp.le hv.le)) le_rfl
    _ = _ := by change _ = p * (v⁻¹ + ‖z‖^2/v^2); ring

/-- A short-time spatially decaying Gaussian majorant for the value and its
first two derivative operators. Keeping exponential decay is needed to sum
nonzero lattice images uniformly. -/
theorem gaussianHeatKernel_short_derivative_envelope {n : ℕ} {v : ℝ}
    (hv : 0 < v) (hv₁ : v ≤ 1) (z : Ambient n) :
    let B := (2*Real.pi*v)^(-((n:ℝ)/2)) * (5/v) * Real.exp (-(‖z‖^2/(4*v)))
    ‖gaussianHeatKernel n v z‖ ≤ B ∧
      ‖fderiv ℝ (gaussianHeatKernel n v) z‖ ≤ B ∧ ‖gaussianHeatKernelHessian v z‖ ≤ B := by
  dsimp only
  let P := (2*Real.pi*v)^(-((n:ℝ)/2))
  let u := ‖z‖^2/(4*v)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have h₁ : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have h₂ := mul_exp_neg_le_one u
  have hLE : (1+4*u)*Real.exp (-u) ≤ 5 := by
    rw [add_mul,one_mul,mul_assoc]
    linarith
  have hK : gaussianHeatKernel n v z = P*Real.exp (-u)*Real.exp (-u) := by
    unfold gaussianHeatKernel
    rw [show -(‖z‖^2/2)/v = -u + -u by dsimp [u]; ring,Real.exp_add]
    ring
  have hB : gaussianHeatKernel n v z * ((1+4*u)/v) ≤ P*(5/v)*Real.exp (-u) := by
    rw [hK]
    calc
      _ = (P*Real.exp (-u)/v)*((1+4*u)*Real.exp (-u)) := by ring
      _ ≤ (P*Real.exp (-u)/v)*5 := mul_le_mul_of_nonneg_left hLE (by positivity)
      _ = _ := by ring
  have hV : 1 ≤ (1+4*u)/v := (le_div_iff₀ hv).mpr (by nlinarith)
  have hGrad : ‖z‖/v ≤ (1+4*u)/v := by
    apply div_le_div_of_nonneg_right _ hv.le
    have hn : ‖z‖ ≤ 1+‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1)]
    have he : 4*u = ‖z‖^2/v := by dsimp [u]; ring
    rw [he]
    exact hn.trans (add_le_add le_rfl ((le_div_iff₀ hv).mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hv₁) (sq_nonneg ‖z‖)])))
  have hHess : v⁻¹+‖z‖^2/v^2 = (1+4*u)/v := by dsimp [u]; ring
  have hp := (gaussianHeatKernel_pos hv z).le
  have hhV : gaussianHeatKernel n v z ≤ gaussianHeatKernel n v z * ((1+4*u)/v) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hV hp
  exact ⟨(by rw [Real.norm_of_nonneg hp]; exact hhV.trans hB),
    (by rw [norm_gaussianHeatKernelGradient_radial hv]; exact (mul_le_mul_of_nonneg_left hGrad hp).trans hB),
    (norm_gaussianHeatKernelHessian_radial hv z).trans (by rw [hHess]; exact hB)⟩

/-- In three dimensions the small-time factors are uniformly bounded
away from the pole, while retaining Gaussian decay in the lattice shift. -/
theorem exists_gaussianShortEnvelope_3d {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ z : Ambient 3, ρ ≤ ‖z‖ →
      (2*Real.pi*v)^(-(3:ℝ)/2) * (5/v) * Real.exp (-(‖z‖^2/(4*v))) ≤
        C*Real.exp (-(‖z‖^2/8)) := by
  let c := ρ^2/8
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨D,hD,hDb⟩ := exists_pow_mul_exp_neg_le 3 c hc
  let A := 5*(2*Real.pi)^(-(3:ℝ)/2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  intro v hv hv₁ z hz
  have hvInv : 1 ≤ v⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hv).mpr (by simpa using hv₁)
  have hp : v ^ (-(3:ℝ)/2) ≤ (v⁻¹)^2 := by
    rw [show -(3:ℝ)/2 = -(3/2) by ring,Real.rpow_neg_eq_inv_rpow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hvInv (by norm_num)
  have hs (r : ℝ) (hr : ρ ≤ r) : -(r^2/(4*v)) ≤ -(r^2/8)+(-c*v⁻¹) := by
    have hh : ρ^2 ≤ r^2 := by nlinarith only [hρ,hr,mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+ρ by linarith)]
    have hg := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hv.le)
    have hb := mul_le_mul_of_nonneg_left hvInv (sq_nonneg r)
    dsimp [c] at *
    simp only [div_eq_mul_inv,show (4*v)⁻¹ = (4:ℝ)⁻¹*v⁻¹ by rw [mul_inv]] at *
    linarith only [hg,hb]
  have hD' : (v⁻¹)^3 * Real.exp (-c*v⁻¹) ≤ D := by
    have hh := hDb (v⁻¹) (inv_nonneg.mpr hv.le)
    have hex : Real.exp (-(c/2)*v⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hv.le))
    exact hh.trans ((mul_le_mul_of_nonneg_left hex hD).trans_eq (mul_one _))
  calc
    _ = A * (v ^ (-(3:ℝ)/2) * v⁻¹) * Real.exp (-(‖z‖^2/(4*v))) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*Real.pi) hv.le]
      unfold A
      ring
    _ ≤ A * ((v⁻¹)^2*v⁻¹) * Real.exp (-(‖z‖^2/8)+(-c*v⁻¹)) := by
      gcongr
      exact hs _ hz
    _ = A * ((v⁻¹)^3 * Real.exp (-c*v⁻¹)) * Real.exp (-(‖z‖^2/8)) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hA) (Real.exp_nonneg _)

end Codimension
