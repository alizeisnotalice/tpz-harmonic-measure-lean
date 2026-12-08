module
public import Codimension.SpectralLocalFixedSource
public import Codimension.SpectralScaleNewton
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Codimension

theorem support_map_scale_subset_three (μ : Measure (Ambient 3)) (hμ : IsCompact μ.support)
    (a : ℝ) :
    (μ.map (fun y => a • y)).support ⊆ (fun y => a • y) '' μ.support := by
  let f (y : Ambient 3) := a • y
  have hc : Continuous f := continuous_id.const_smul a
  have hK := hμ.image hc
  apply Measure.support_subset_of_isClosed hK.isClosed
  apply ae_iff.mpr
  have h := Measure.measure_compl_support (μ:=μ)
  change (μ.map f) (f '' μ.support)ᶜ = 0
  rw [Measure.map_apply hc.measurable hK.isClosed.measurableSet.compl]
  refine measure_mono_null ?_ h
  intro y hy hs
  exact hy (mem_image_of_mem f hs)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem spectralFixedSourceBound_proved : SpectralFixedSourceBound := by
  intro δ hδ
  apply fixedSourceBound_of_probability (mul_nonneg (by norm_num : (0:ℝ) ≤ 40/41) hδ.1.le)
  intro μ _ hK hμ W hWo hW E e hE
  obtain ⟨R₁,hR₁⟩ := (Metric.isBounded_iff_subset_closedBall (0:Ambient 3)).mp hK.isBounded
  obtain ⟨R₂,hR₂⟩ := (Metric.isBounded_iff_subset_closedBall (0:Ambient 3)).mp hW
  let R := max 0 (max R₁ R₂)
  have hR : 0 ≤ R := le_max_left _ _
  have hRK (z : Ambient 3) (hz : z ∈ μ.support) : ‖z‖ ≤ R := by
    have h := hR₁ hz
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact h.trans ((le_max_left ..).trans (le_max_right ..))
  have hRW (z : Ambient 3) (hz : z ∈ W) : ‖z‖ ≤ R := by
    have h := hR₂ hz
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact h.trans ((le_max_right ..).trans (le_max_right ..))
  let a : ℝ := 1/(16*(1+R))
  have ha : 0 < a := by dsimp [a]; positivity
  have haR : a*R < 1/8 := by
    unfold a
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 16*(1+R))).2
    nlinarith
  have ha1 : a ≤ 1 := by
    unfold a
    apply (div_le_iff₀ (by positivity : 0 < 16*(1+R))).2
    nlinarith
  let F (z : Ambient 3) := a • z
  let I (z : Ambient 3) := a⁻¹ • z
  let ν := μ.map F
  have hF : Continuous F := continuous_id.const_smul a
  have hI : Measurable I := (continuous_id.const_smul a⁻¹).measurable
  have hIF (z : Ambient 3) : I (F z) = z := by dsimp [I,F]; rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  have hFI (z : Ambient 3) : F (I z) = z := by dsimp [I,F]; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have hFn (z : Ambient 3) (hz : ‖z‖ ≤ R) : ‖F z‖ < 1/8 := by
    change ‖a • z‖ < _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hz ha.le).trans_lt haR
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).mpr inferInstance
  have hνM : IsFrostman (3-δ) ν := isFrostman_map_scale ha (by linarith [hδ.2]) hμ
  have hνAbout : ν.support ⊆ F '' μ.support := support_map_scale_subset_three μ hK a
  have hνK : IsCompact ν.support := (hK.image hF).of_isClosed_subset ν.isClosed_support hνAbout
  have hνS : ∀ᵐ z ∂ν, ‖z‖ ≤ 1/8 := by
    filter_upwards [ν.support_mem_ae] with z hz
    obtain ⟨y,hy,rfl⟩ := hνAbout hz
    exact (hFn y (hRK y hy)).le
  apply spectral_limsup_transfer_from_eventual_bound
  intro α hα
  obtain ⟨C,hC⟩ := spectralLocalFixedSource_radiuswise ν hνK hνS hδ hνM hα.1 hα.2
  refine ⟨C+(δ/α)*Real.log (1/a),?_⟩
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),hSmall] with r hr hr₄
  have hr₁ : r < 1 := hr₄.trans (by norm_num)
  have hR' : a*r ∈ Ioo (0:ℝ) (1/4) := by
    have h := mul_le_mul_of_nonneg_right ha1 (show 0 ≤ r from hr.le)
    rw [one_mul] at h
    exact ⟨mul_pos ha hr,h.trans_lt hr₄⟩
  obtain ⟨hEm,hEW,hSep,hem,hU⟩ := hE r ⟨hr,hr₁⟩
  let Q := I ⁻¹' (E r)
  have hQ : MeasurableSet Q := hI hEm
  have hQW : Q ⊆ Metric.ball 0 (1/8:ℝ) := by
    intro z hz
    have h := hFn (I z) (hRW _ (hEW hz))
    rw [hFI] at h
    simpa only [Metric.mem_ball,dist_zero_right] using h
  obtain ⟨u,hu,huEq⟩ := (MeasurableEmbedding.subtype_coe hEm).exists_measurable_extend hem
    (fun _ => ⟨0⟩)
  have hue (z : Ambient 3) (hz : z ∈ E r) : u z = e r z :=
    congrFun huEq (⟨z,hz⟩ : E r)
  let q (z : Ambient 3) := u (I z)
  have hq : Measurable q := hu.comp hI
  have hqu (z : Ambient 3) (hz : z ∈ Q) : ‖q z‖ = 1 := by
    change ‖u (I z)‖ = 1
    rw [hue _ hz]
    exact hU _ hz
  have hqs (z : Ambient 3) (hz : z ∈ Q) (w : Ambient 3) (hw : w ∈ ν.support) :
      a*r ≤ dist z w := by
    obtain ⟨y,hy,rfl⟩ := hνAbout hw
    have h := mul_le_mul_of_nonneg_left (hSep (I z) hz y hy) ha.le
    have he : dist z (F y) = a*dist (I z) y := by
      calc
        _ = dist (F (I z)) (F y) := by rw [hFI]
        _ = _ := by
          dsimp [F]
          rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,dist_eq_norm]
    rwa [he]
  have hB := hC (a*r) hR' Q hQ hQW q (hq.comp measurable_subtype_coe) hqu hqs
  have hM : Measurable (Q.indicator (fun z => positiveDirectionalCurvature ν z (q z))) :=
    ((measurable_negative_newton_direction ν hq).ennreal_ofReal).indicator hQ
  have hScale := lintegral_positiveDirectionalCurvature_map_scale_three μ ha (E r) hEm u hM
  change (∫⁻ z in Q, positiveDirectionalCurvature ν z (q z)) =
    ∫⁻ z in E r, positiveDirectionalCurvature μ z (u z) at hScale
  have hChange : (∫⁻ z in E r, positiveDirectionalCurvature μ z (u z)) =
    ∫⁻ z in E r, positiveDirectionalCurvature μ z (e r z) :=
    setLIntegral_congr_fun hEm (fun z hz => congrArg (positiveDirectionalCurvature μ z) (hue z hz))
  rw [hScale,hChange] at hB
  have hLog : Real.log (1/(a*r)) = Real.log (1/r)+Real.log (1/a) := by
    rw [show 1/(a*r) = (1/r)*(1/a) by ring,
      Real.log_mul (one_div_ne_zero hr.ne') (one_div_ne_zero ha.ne')]
  rw [hLog,mul_add,add_assoc,add_comm ((δ/α)*Real.log (1/a)) C] at hB
  have hLog₀ : 0 < Real.log (1/r) := Real.log_pos (one_lt_one_div hr hr₁)
  have hh := ENNReal.div_le_div_right hB (c := ENNReal.ofReal (Real.log (1/r)))
  unfold normalizedCurvature
  refine hh.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hLog₀]
  congr 1
  rw [add_div,mul_div_cancel_right₀ _ hLog₀.ne']

end Codimension
