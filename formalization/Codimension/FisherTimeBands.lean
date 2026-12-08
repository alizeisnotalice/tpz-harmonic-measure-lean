module
public import Codimension.FisherSpacetime
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal

namespace Codimension

theorem restrict_pos_three_bands {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (volume : Measure ℝ).restrict (Ioi 0) =
      volume.restrict (Ioc 0 a) + volume.restrict (Ioc a 1) + volume.restrict (Ioi 1) := by
  have hd₁ : Disjoint (Ioc (0:ℝ) a) (Ioc a 1) := by
    exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy.1)
  have hd₂ : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := by
    exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),
    Measure.restrict_union hd₂ measurableSet_Ioi,
    ← Ioc_union_Ioc_eq_Ioc ha ha1,Measure.restrict_union hd₁ measurableSet_Ioc]

theorem integral_le_of_lintegral_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal B) :
    (∫ x, f x ∂μ) ≤ B := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.norm (ae_of_all _ fun _ => norm_nonneg _)] at h
  have hh := (ENNReal.ofReal_le_ofReal_iff hB).mp h
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm f).trans hh)

set_option backward.isDefEq.respectTransparency false in
/-- Integration of the Newton Hessian on a separated, finite observer, with
the two heat tails absorbed into a radius-independent error. -/
theorem fisher_newton_observer_le_main_add_error {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsProbabilityMeasure μ] (hK : IsCompact μ.support)
    {E : Set (Ambient n)} (hE : MeasurableSet E) (hvol : volume E < ∞)
    {e : Ambient n → Ambient n} (he : Measurable e) (hunit : ∀ x ∈ E, ‖e x‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hsep : ∀ x ∈ E, ∀ y ∈ μ.support, r ≤ dist x y) :
    let a := r^2
    let S := fisherSignedHeat μ e
    let M := (volume.restrict (Ioc a 1)).prod (volume.restrict E)
    let N := fun x => -fderiv ℝ (fderiv ℝ (newtonPotential μ)) x (e x) (e x)
    Integrable S M ∧ IntegrableOn N E ∧
      2 * (∫ x in E, N x) ≤ (∫ p, S p ∂M) +
        (10 * (n:ℝ) * (2:ℝ)^((n:ℝ)/2) +
          ((6/(n:ℝ))*(2*Real.pi)^(-((n:ℝ)/2))) * (volume E).toReal) := by
  dsimp only
  let a := r^2
  let S := fisherSignedHeat μ e
  let X := volume.restrict E
  let νS := (volume.restrict (Ioc 0 a)).prod X
  let νM := (volume.restrict (Ioc a 1)).prod X
  let νL := (volume.restrict (Ioi (1:ℝ))).prod X
  let ν := (volume.restrict (Ioi (0:ℝ))).prod X
  let N (x : Ambient n) := -fderiv ℝ (fderiv ℝ (newtonPotential μ)) x (e x) (e x)
  let Cₛ := 10 * (n:ℝ) * (2:ℝ)^((n:ℝ)/2)
  let Cₗ := ((6/(n:ℝ))*(2*Real.pi)^(-((n:ℝ)/2))) * (volume E).toReal
  have ha : 0 < a := sq_pos_of_pos hr
  have ha1 : a ≤ 1 := by dsimp [a]; nlinarith
  have hS : (∫⁻ t in Ioc 0 a, ∫⁻ x in E, ENNReal.ofReal
      ‖fisherConvolutionHessian μ (t,x)‖) ≤ ENNReal.ofReal Cₛ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact lintegral_short_fisherHeat_convolution (by omega) μ hr hsep
  have hL : (∫⁻ t in Ioi (1:ℝ), ∫⁻ x in E, ENNReal.ofReal
      ‖fisherConvolutionHessian μ (t,x)‖) ≤ ENNReal.ofReal Cₗ := by
    refine (lintegral_long_fisherHeat_convolution (by omega) μ E).trans_eq ?_
    change _ = ENNReal.ofReal (((6/(n:ℝ))*(2*Real.pi)^(-((n:ℝ)/2))) * (volume E).toReal)
    rw [mul_comm _ (volume E).toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hvol.ne]
  obtain ⟨hSi,hSb⟩ := fisherSignedHeat_integrable_of_bound μ he hE hunit _ ENNReal.ofReal_lt_top hS
  obtain ⟨hMi,_⟩ := fisherSignedHeat_integrable_of_bound μ he hE hunit _
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol) ENNReal.ofReal_lt_top)
    (lintegral_middle_fisherHeat_convolution μ ha E)
  obtain ⟨hLi,hLb⟩ := fisherSignedHeat_integrable_of_bound μ he hE hunit _ ENNReal.ofReal_lt_top hL
  have hV : ν = νS+νM+νL := by
    change (volume.restrict (Ioi (0:ℝ))).prod X = _
    rw [restrict_pos_three_bands ha.le ha1,Measure.add_prod,Measure.add_prod]
  have hI : Integrable S ν := by rw [hV]; exact (hSi.add_measure hMi).add_measure hLi
  have hFub : (∫ p, S p ∂ν) = ∫ x, (∫ t in Ioi (0:ℝ), S (t,x)) ∂X :=
    integral_prod_symm _ hI
  have hpt : ∀ᵐ x ∂X, (∫ t in Ioi (0:ℝ), S (t,x)) = 2 * N x := by
    filter_upwards [ae_restrict_mem hE] with x hx
    have hxs : x ∉ μ.support := by
      intro h
      have hrx := hsep x hx x h
      simp [hr.not_ge] at hrx
    have hEq : (∫ t in Ioi (0:ℝ), S (t,x)) =
        -(∫ t in Ioi (0:ℝ), fderiv ℝ (fderiv ℝ (gaussianConvolution μ t)) x (e x) (e x)) := by
      rw [← integral_neg]
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        fisherSignedHeat_eq μ e ht x)
    rw [hEq,integral_gaussianConvolutionHessian_apply_apply_eq_two_newtonPotentialHessian
      hn μ hK Measure.measure_compl_support hxs (e x)]
    dsimp [N]
    ring
  have hNi₀ := hI.integral_prod_right
  have hNi : IntegrableOn N E := by
    change Integrable N X
    have hNN := hNi₀.congr hpt
    have h := hNN.const_mul ((2:ℝ)⁻¹)
    simpa only [← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul] using h
  have hh : (∫ p, S p ∂νS) + (∫ p, S p ∂νM) + (∫ p, S p ∂νL) =
      2 * (∫ x in E, N x) := by
    rw [← integral_add_measure hSi hMi,← integral_add_measure (hSi.add_measure hMi) hLi,
      ← hV,hFub,integral_congr_ae hpt,integral_const_mul]
  have hs' := integral_le_of_lintegral_norm_le hSi (by dsimp [Cₛ]; positivity) hSb
  have hl' := integral_le_of_lintegral_norm_le hLi (by dsimp [Cₗ]; positivity) hLb
  exact ⟨hMi,hNi,by linarith⟩

end Codimension
