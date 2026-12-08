module
public import Codimension.NewtonIntegrability
public import Codimension.ClockNewtonSource
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Filter ContinuousLinearMap Set
open scoped Topology ENNReal

namespace Codimension

theorem newtonKernel_three_pos_smul {a : ℝ} (ha : 0 < a) (x : Ambient 3) :
    newtonKernel 3 (a • x) = a⁻¹ * newtonKernel 3 x := by
  unfold newtonKernel
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,Real.mul_rpow ha.le (norm_nonneg _)]
  norm_num [Real.rpow_neg_one]
  ring

theorem newtonPotential_scaled_three (μ : Measure (Ambient 3)) {a : ℝ} (ha : 0 < a)
    (x : Ambient 3) :
    newtonPotential (μ.map (fun y => a • y)) (a • x) = a⁻¹ * newtonPotential μ x := by
  have hm : Measurable (fun y : Ambient 3 => a • y) := (continuous_id.const_smul a).measurable
  have hp : Measurable (fun y : Ambient 3 => newtonKernel 3 (a • x-y)) := by
    unfold newtonKernel
    fun_prop
  unfold newtonPotential
  rw [integral_map hm.aemeasurable hp.aestronglyMeasurable,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [← smul_sub,newtonKernel_three_pos_smul ha]

/-- The exact Frostman property survives contraction; radii beyond the
original unit scale use the total finite mass. -/
theorem isFrostman_map_scale {n : ℕ} {μ : Measure (Ambient n)} [IsFiniteMeasure μ]
    {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hμ : IsFrostman s μ) :
    IsFrostman s (μ.map (fun y => a • y)) := by
  obtain ⟨K,hK,hbound⟩ := hμ
  let M := (μ univ).toReal
  let T := max K M
  refine ⟨T/a^s,div_nonneg (hK.trans (le_max_left ..)) (Real.rpow_nonneg ha.le _),?_⟩
  intro x r hr _
  have hm : Measurable (fun y : Ambient n => a • y) := (continuous_id.const_smul a).measurable
  have hb : (fun y : Ambient n => a • y) ⁻¹' Metric.ball x r = Metric.ball (a⁻¹ • x) (r/a) := by
    ext y
    have he : x = a • (a⁻¹ • x) := by rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    simp only [mem_preimage,Metric.mem_ball,dist_eq_norm]
    conv_lhs => rw [he]
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,lt_div_iff₀ ha,mul_comm]
  rw [Measure.map_apply hm measurableSet_ball,hb]
  have hq : 0 < r/a := div_pos hr ha
  have heq : T/a^s*r^s = T*(r/a)^s := by
    rw [Real.div_rpow hr.le ha.le]
    ring
  rw [heq]
  by_cases hsmall : r/a ≤ 1
  · exact (hbound _ _ hq hsmall).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hq.le _)))
  · have hbig : 1 ≤ (r/a)^s := Real.one_le_rpow (le_of_not_ge hsmall) hs
    calc
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hT : 0 ≤ T := hK.trans (le_max_left ..)
        calc
          M ≤ T := le_max_right .. 
          _ = T * 1 := (mul_one T).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hbig hT

theorem fderiv_twice_comp_smul {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : E → Y) (a : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun z => F (a • z))) x =
      (a*a) • fderiv ℝ (fderiv ℝ F) (a • x) := by
  have h : fderiv ℝ (fun z => F (a • z)) = a • (fun z => fderiv ℝ F (a • z)) :=
    funext fun z => fderiv_comp_smul (f := F) (x := z) a
  rw [h,fderiv_const_smul_field (𝕜 := ℝ) (f := fun z => fderiv ℝ F (a • z)) a]
  change a • fderiv ℝ (fun z => fderiv ℝ F (a • z)) x = _
  rw [fderiv_comp_smul,smul_smul]

theorem newtonPotential_scaled_three_twice (μ : Measure (Ambient 3)) {a : ℝ}
    (ha : 0 < a) (x : Ambient 3) :
    fderiv ℝ (fderiv ℝ (newtonPotential (μ.map (fun y => a • y)))) (a • x) =
      (a⁻¹)^3 • fderiv ℝ (fderiv ℝ (newtonPotential μ)) x := by
  let F := newtonPotential (μ.map (fun y => a • y))
  let G := newtonPotential μ
  have he : (fun z => F (a • z)) = a⁻¹ • G :=
    funext (newtonPotential_scaled_three μ ha)
  have he' := congrArg (fun f : Ambient 3 → ℝ => fderiv ℝ (fderiv ℝ f) x) he
  change fderiv ℝ (fderiv ℝ (fun z => F (a • z))) x = _ at he'
  rw [fderiv_twice_comp_smul,fderiv_const_smul_field (𝕜 := ℝ) (f := G) a⁻¹,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ G) a⁻¹] at he' 
  have hh := congrArg (fun v : Ambient 3 →L[ℝ] Ambient 3 →L[ℝ] ℝ => (a⁻¹*a⁻¹) • v) he'
  simp only [smul_smul] at hh
  have hOne : a⁻¹*a⁻¹*(a*a) = 1 := by field_simp
  rw [hOne,one_smul] at hh
  change fderiv ℝ (fderiv ℝ F) (a • x) = (a⁻¹)^3 • fderiv ℝ (fderiv ℝ G) x
  change _ = (a⁻¹*a⁻¹) • (a⁻¹ • fderiv ℝ (fderiv ℝ G) x) at hh
  simpa only [smul_smul,pow_succ,pow_zero,one_mul] using hh

theorem positiveDirectionalCurvature_map_scale_three (μ : Measure (Ambient 3))
    {a : ℝ} (ha : 0 < a) (x u : Ambient 3) :
    positiveDirectionalCurvature (μ.map (fun y => a • y)) (a • x) u =
      ENNReal.ofReal ((a⁻¹)^3) * positiveDirectionalCurvature μ x u := by
  unfold positiveDirectionalCurvature
  rw [newtonPotential_scaled_three_twice μ ha]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul, ← mul_neg]
  rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _)]

/-- The Hessian factor and the three-dimensional volume Jacobian
cancel before dividing by a logarithm. -/
theorem lintegral_positiveDirectionalCurvature_map_scale_three (μ : Measure (Ambient 3))
    {a : ℝ} (ha : 0 < a) (E : Set (Ambient 3)) (hE : MeasurableSet E)
    (e : Ambient 3 → Ambient 3)
    (hMeas : Measurable (((fun y : Ambient 3 => a⁻¹ • y) ⁻¹' E).indicator
      (fun y => positiveDirectionalCurvature (μ.map (fun z => a • z)) y (e (a⁻¹ • y))))) :
    (∫⁻ y in (fun y : Ambient 3 => a⁻¹ • y) ⁻¹' E,
      positiveDirectionalCurvature (μ.map (fun z => a • z)) y (e (a⁻¹ • y))) =
    ∫⁻ x in E, positiveDirectionalCurvature μ x (e x) := by
  let D := (fun y : Ambient 3 => a⁻¹ • y) ⁻¹' E
  let B : ℝ≥0∞ := ENNReal.ofReal ((a⁻¹)^3)
  let g := D.indicator (fun y => positiveDirectionalCurvature (μ.map (fun z => a • z)) y (e (a⁻¹ • y)))
  have ha' : Measurable (fun y : Ambient 3 => a • y) := (continuous_id.const_smul a).measurable
  have hai : Measurable (fun y : Ambient 3 => a⁻¹ • y) := (continuous_id.const_smul a⁻¹).measurable
  have hD : MeasurableSet D := hai hE
  have hVol : (volume : Measure (Ambient 3)).map (fun x => a • x) = B • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure (Ambient 3)) ha.ne'
    have hd : Module.finrank ℝ (Ambient 3) = 3 := by simp [Ambient]
    rw [hd, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _)), ← inv_pow] at h
    exact h
  have hscale : ∀ x, g (a • x) = B * E.indicator (fun y => positiveDirectionalCurvature μ y (e y)) x := by
    intro x
    have hac : a⁻¹ • (a • x) = x := by rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    by_cases hx : x ∈ E
    · have hx' : a • x ∈ D := by change a⁻¹ • (a • x) ∈ E; rwa [hac]
      simp only [g,indicator_of_mem hx',indicator_of_mem hx,hac,positiveDirectionalCurvature_map_scale_three μ ha,B]
    · have hx' : a • x ∉ D := by change a⁻¹ • (a • x) ∉ E; rwa [hac]
      rw [show g (a • x) = 0 from indicator_of_notMem hx' _,indicator_of_notMem hx,mul_zero]
  have h₁ : (∫⁻ x : Ambient 3, g (a • x)) = B * (∫⁻ y : Ambient 3, g y) := by
    rw [← lintegral_map hMeas ha',hVol,lintegral_smul_measure,smul_eq_mul]
  have h₂ : (∫⁻ x : Ambient 3, g (a • x)) =
      B * (∫⁻ y, E.indicator (fun x => positiveDirectionalCurvature μ x (e x)) y) := by
    simp_rw [hscale]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [← lintegral_indicator hD, ← lintegral_indicator hE]
  have hBpos : B ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr ha) 3)).ne'
  exact (ENNReal.mul_left_inj hBpos ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm B] using h₁.symm.trans h₂)

end Codimension
