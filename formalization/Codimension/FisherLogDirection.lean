module
public import Codimension.FisherActualPairing
import Mathlib.Tactic

@[expose] public section

open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace 

namespace Codimension

/-- The pointwise sign needed to replace the density Hessian by the log
Hessian in the moving positive-curvature direction. -/
theorem neg_scaled_densityHessian_le_logHessian {n : ℕ}
    (ρ : Ambient n → ℝ) (hρ : ContDiff ℝ 2 ρ) (hp : ∀ x, 0 < ρ x)
    (x e : Ambient n) {t : ℝ} (ht : 0 ≤ t) :
    -t * (fderiv ℝ (fderiv ℝ ρ) x e e) / ρ x ≤
      -t * (fderiv ℝ (fderiv ℝ (fun z => Real.log (ρ z))) x e e) := by
  let u : Ambient n → ℝ := fun z => Real.log (ρ z)
  have hu := hρ.log (fun z => (hp z).ne')
  have hdf {f : Ambient n → ℝ} (hf : ContDiff ℝ 2 f) :
      Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by norm_num)
  let ev := ContinuousLinearMap.apply ℝ ℝ e
  have hex (z : Ambient n) : Real.exp (u z) = ρ z := Real.exp_log (hp z)
  have hd (z : Ambient n) : fderiv ℝ ρ z = ρ z • fderiv ℝ u z := by
    have hed := ((hu.differentiable (by norm_num) z).hasFDerivAt).exp
    rw [hex z] at hed
    have hh : (fun w => Real.exp (u w)) = ρ := funext hex
    rw [hh] at hed
    exact hed.fderiv
  have hρe : HasFDerivAt (fun z => fderiv ℝ ρ z e)
      (ev.comp (fderiv ℝ (fderiv ℝ ρ) x)) x :=
    ev.hasFDerivAt.comp x ((hdf hρ x).hasFDerivAt)
  have hue : HasFDerivAt (fun z => fderiv ℝ u z e)
      (ev.comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ev.hasFDerivAt.comp x ((hdf hu x).hasFDerivAt)
  have hm := ((hρ.differentiable (by norm_num) x).hasFDerivAt).mul hue
  have heq : (fun z => ρ z * fderiv ℝ u z e) = (fun z => fderiv ℝ ρ z e) := by
    funext z
    rw [hd z]
    rfl
  change HasFDerivAt (fun z => ρ z * fderiv ℝ u z e) _ x at hm
  rw [heq] at hm
  have hh := congrArg (fun L : Ambient n →L[ℝ] ℝ => L e)
    (hρe.fderiv.symm.trans hm.fderiv)
  simp only [ContinuousLinearMap.comp_apply,
    add_apply,smul_apply,smul_eq_mul] at hh
  conv at hh => rhs; rw [hd x]
  simp only [smul_apply,smul_eq_mul,ev,ContinuousLinearMap.apply_apply] at hh
  rw [hh]
  have hc : -t * (ρ x * (fderiv ℝ (fderiv ℝ u) x e e) +
      fderiv ℝ u x e * (ρ x * fderiv ℝ u x e)) / ρ x =
    -t * fderiv ℝ (fderiv ℝ u) x e e - t*(fderiv ℝ u x e)^2 := by
    field_simp [(hp x).ne']
    <;> ring
  change _ ≤ -t * fderiv ℝ (fderiv ℝ u) x e e
  rw [hc]
  exact sub_le_self _ (mul_nonneg ht (sq_nonneg _))

end Codimension
