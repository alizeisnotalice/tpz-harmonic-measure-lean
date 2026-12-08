module

public import Codimension.FrostmanGreenEnergy
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Codimension

theorem bounded_continuous_newtonPotential_of_frostman {n : ℕ}
    (hn : 3 ≤ n) (ν : Measure (Ambient n)) [IsFiniteMeasure ν] {s : ℝ}
    (hs : (n : ℝ)-2 < s) (hν : IsFrostman s ν) :
    (∀ x, Integrable (fun y => newtonKernel n (x-y)) ν) ∧
      Continuous (newtonPotential ν) ∧ ∃ M : ℝ, ∀ x, ‖newtonPotential ν x‖ ≤ M := by
  obtain ⟨K,hK,hc⟩ := hν
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let α := (n : ℝ)-2
  have hα : 0 < α := by dsimp [α]; linarith
  have hαs : α < s := hs
  have hs₀ : 0 < s := hα.trans hαs
  let den := ((n : ℝ)-2) * unitSphereArea n
  have hd : 0 < den := by
    unfold den unitSphereArea
    have hΓ := Real.Gamma_pos_of_pos (show 0 < (n : ℝ)/2 by linarith)
    exact mul_pos (by linarith) (by positivity)
  have hpow : 2 - (n : ℝ) = -α := by dsimp [α]; ring
  have hi (x : Ambient n) : Integrable (fun y => newtonKernel n (x-y)) ν := by
    have h := integrable_centered_radial_power_of_frostman ν x hα hαs hK
      zero_lt_one (hc x)
    simpa only [newtonKernel, norm_sub_rev x _, hpow] using h.div_const den
  refine ⟨hi, ?_⟩
  let R (j : ℕ) : ℝ := coreMesh 1 j
  have hR (j : ℕ) : 0 < R j := NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (coreMesh_ne_zero one_ne_zero j))
  have hR1 (j : ℕ) : R j ≤ 1 := by
    change (1 : ℝ) / ((j : ℝ)+1) ≤ 1
    have h0 : 0 ≤ (j : ℝ) := by positivity
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hRt : Tendsto R atTop (𝓝 0) :=
    NNReal.tendsto_coe.mpr (coreMesh_tendsto_zero 1)
  let k (j : ℕ) (x y : Ambient n) := (max (R j) ‖x-y‖)^(-α)/den
  let U (j : ℕ) (x : Ambient n) := ∫ y, k j x y ∂ν
  let B (j : ℕ) := (R j)^(-α)/den
  have hB (j : ℕ) : 0 ≤ B j := div_nonneg (Real.rpow_nonneg (hR j).le _) hd.le
  have hkb (j : ℕ) (x y : Ambient n) : 0 ≤ k j x y ∧ k j x y ≤ B j := by
    refine ⟨div_nonneg (Real.rpow_nonneg ((hR j).le.trans (le_max_left _ _)) _) hd.le, ?_⟩
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (hR j) (le_max_left _ _) (neg_nonpos.mpr hα.le)) hd.le
  have hkc_x (j : ℕ) (y : Ambient n) : Continuous (fun x => k j x y) := by
    have hcont : Continuous (fun x : Ambient n => max (R j) ‖x-y‖) :=
      continuous_const.sup ((continuous_id.sub continuous_const).norm)
    exact (hcont.rpow_const (fun _ => Or.inl ((hR j).trans_le (le_max_left _ _)).ne')).div_const _
  have hkc_y (j : ℕ) (x : Ambient n) : Continuous (k j x) := by
    have hcont : Continuous (fun y : Ambient n => max (R j) ‖x-y‖) :=
      continuous_const.sup ((continuous_const.sub continuous_id).norm)
    exact (hcont.rpow_const (fun _ => Or.inl ((hR j).trans_le (le_max_left _ _)).ne')).div_const _
  have hki (j : ℕ) (x : Ambient n) : Integrable (k j x) ν :=
    (integrable_const (B j)).mono' (hkc_y j x).measurable.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hkb j x y).1]; exact (hkb j x y).2)
  have hUc (j : ℕ) : Continuous (U j) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply continuousAt_of_dominated (bound := fun _ => B j)
    · exact Eventually.of_forall fun z => (hkc_y j z).measurable.aestronglyMeasurable
    · exact Eventually.of_forall fun z => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hkb j z y).1]; exact (hkb j z y).2
    · exact integrable_const _
    · exact Eventually.of_forall fun y => (hkc_x j y).continuousAt
  let c : ℝ≥0∞ := (1 - ENNReal.ofReal ((2 : ℝ)^(α-s)))⁻¹
  have hcfin : c ≠ ∞ := by
    unfold c
    exact (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (ennreal_two_rpow_sub_lt_one hαs))).ne
  let err (j : ℕ) := (K * (R j)^(s-α) * (2 : ℝ)^α) * (den⁻¹ * c.toReal)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hp : Tendsto (fun j => (R j)^(s-α)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hαs).ne'] using
        (Real.continuous_rpow_const (sub_nonneg.mpr hαs.le)).continuousAt.tendsto.comp hRt
    simpa [err] using (((hp.const_mul K).mul_const ((2 : ℝ)^α)).mul_const (den⁻¹ * c.toReal))
  have herr (j : ℕ) (x : Ambient n) : dist (newtonPotential ν x) (U j x) ≤ err j := by
    let F := fun y => newtonKernel n (x-y)
    have hne : ∀ᵐ y ∂ν, y ≠ x := by
      rw [ae_iff, show {y : Ambient n | ¬ y ≠ x} = {x} by ext y; simp]
      exact measure_singleton_eq_zero_of_centered_frostman ν x hs₀ zero_lt_one (hc x)
    have hdom : ∀ᵐ y ∂ν,
        0 ≤ F y - k j x y ∧ F y - k j x y ≤ (Metric.ball x (R j)).indicator F y := by
      filter_upwards [hne] with y hy
      have hxy : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      have hle : k j x y ≤ F y := by
        unfold k F newtonKernel
        rw [hpow]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hxy (le_max_right _ _) (neg_nonpos.mpr hα.le)) hd.le
      refine ⟨sub_nonneg.mpr hle, ?_⟩
      by_cases hb : y ∈ Metric.ball x (R j)
      · rw [indicator_of_mem hb]
        exact sub_le_self _ (hkb j x y).1
      · have ht : R j ≤ ‖x-y‖ := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact le_of_not_gt hb
        rw [indicator_of_notMem hb]
        unfold F k newtonKernel
        rw [hpow, max_eq_right ht, sub_self]
    change dist (∫ y, F y ∂ν) (∫ y, k j x y ∂ν) ≤ _
    rw [Real.dist_eq, ← integral_sub (hi x) (hki j x), abs_of_nonneg
      (integral_nonneg_of_ae (hdom.mono fun _ hy => hy.1))]
    refine (integral_mono_ae ((hi x).sub (hki j x))
      ((hi x).indicator Metric.isOpen_ball.measurableSet) (hdom.mono fun _ hy => hy.2)).trans ?_
    rw [integral_indicator Metric.isOpen_ball.measurableSet]
    have hnear := centered_lintegral_ball_rpow_le ν x (hR j) hK
      (fun r hr hrj => hc x r hr (hrj.trans (hR1 j))) hα
    have hF : (fun y => ENNReal.ofReal (F y)) =
        fun y => ENNReal.ofReal (den⁻¹) * ENNReal.ofReal (‖y-x‖^(-α)) := by
      funext y
      unfold F newtonKernel
      rw [hpow, norm_sub_rev x y, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
      congr 1
      ring
    have hpowM : Measurable (fun y : Ambient n => ENNReal.ofReal (‖y-x‖^(-α))) := by fun_prop
    have hh : ENNReal.ofReal (∫ y in Metric.ball x (R j), F y ∂ν) ≤ ENNReal.ofReal (err j) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((hi x).restrict (s := Metric.ball x (R j)))
        (Eventually.of_forall fun y => newtonKernel_nonneg hn _)]
      change (∫⁻ y in Metric.ball x (R j), ENNReal.ofReal (F y) ∂ν) ≤ _
      rw [hF]
      rw [lintegral_const_mul _ hpowM]
      refine (mul_le_mul' (le_refl (ENNReal.ofReal den⁻¹)) hnear).trans_eq ?_
      change ENNReal.ofReal den⁻¹ * (ENNReal.ofReal (K * (R j)^(s-α) * (2 : ℝ)^α) * c) = _
      have he : ENNReal.ofReal (err j) =
          ENNReal.ofReal (K * (R j)^(s-α) * (2 : ℝ)^α) * ENNReal.ofReal (den⁻¹ * c.toReal) :=
        ENNReal.ofReal_mul (by positivity)
      have hd' : ENNReal.ofReal (den⁻¹ * c.toReal) = ENNReal.ofReal den⁻¹ * c := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), ENNReal.ofReal_toReal hcfin]
      rw [he,hd']
      ac_rfl
    apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hh
    exact mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hd.le) ENNReal.toReal_nonneg)
  have hUnif : TendstoUniformly U (newtonPotential ν) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [herr_lim.eventually (gt_mem_nhds hε)] with j hj x
    exact (herr j x).trans_lt hj
  refine ⟨hUnif.continuous ((Eventually.of_forall hUc).frequently), ?_⟩
  obtain ⟨j, hj⟩ := (herr_lim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨1 + B j * ν.real univ, fun x => ?_⟩
  have hu : ‖U j x‖ ≤ B j * ν.real univ :=
    norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hkb j x y).1]; exact (hkb j x y).2)
  have hh := herr j x
  rw [dist_eq_norm] at hh
  calc
    _ = ‖(newtonPotential ν x - U j x) + U j x‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hh.trans hj.le) hu)

end Codimension
