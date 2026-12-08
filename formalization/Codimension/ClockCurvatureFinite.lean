module
public import Codimension.ClockCurvatureIntegral
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Function InnerProductSpace ContinuousLinearMap
open scoped Laplacian Gradient Topology RealInnerProductSpace

namespace Codimension

set_option maxHeartbeats 1200000 in
theorem integral_clock_curvature_finite {n : ℕ} {V ψ : Ambient n → ℝ}
    {a b t T C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) (htT : 2*t < T)
    (hC₀ : 0 ≤ C) (hC : ∀ y, |deriv Real.smoothTransition y| ≤ C)
    (hV : ContDiff ℝ 2 V) (hVc : HasCompactSupport V) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ01 : ∀ x, ψ x ∈ Icc 0 1)
    (hΔ : ∀ x ∈ tsupport ψ, 0 ≤ Δ V x) (e₀ : Ambient n) (he₀ : ‖e₀‖ ≤ 1) :
    let g := gradient V
    let H := fderiv ℝ (fderiv ℝ V)
    let e := fun x => if g x = 0 then e₀ else ‖g x‖⁻¹ • g x
    let S := {y | t < V y ∧ V y < 2*T} ∩ Function.support ψ
    let G := {x | V x ∈ Ioo (2*t) T ∧ ‖fderiv ℝ V x‖^2+V x < b^2*(V x)^(2*a)}
    a * (∫ x in G, ψ x * ‖fderiv ℝ V x‖^2 / V x) ≤
      (∫ x in S, max 0 (H x (e x) (e x))) +
      b*(2*T)^a * (∫ x, ‖fderiv ℝ ψ x‖) +
      ((1/2:ℝ) + (C/(3*T/4))*(b^2*(2*T)^(2*a)/2)) * volume.real (tsupport ψ) := by
  classical
  let g := gradient V
  let H := fderiv ℝ (fderiv ℝ V)
  let e := fun x => if g x = 0 then e₀ else ‖g x‖⁻¹ • g x
  let W := fun x => ψ x * clockCurvatureWindow t T (V x)
  let L := clockCurvatureLog V a b
  let Z := fun x => max 0 (L x)
  let q := fun x => clockHeightFloor t (V x)
  let Z₀ := fun x => max 0 (clockPatchedCurvatureLog V a b t x)
  let I := fun x => if 0 < L x then (1:ℝ) else 0
  let M := {x | V x ∈ Ioo (2*t) T ∧ 0 < L x}
  let E := fun x => if x ∈ M then a*(ψ x*‖g x‖^2/(V x)) else 0
  let A := fun x => I x * (W x * (a*‖g x‖^2/(V x) -
      (H x (g x) (g x) + ‖g x‖^2/2)/(‖g x‖^2+V x)))
  let B := fun x => Z x * fderiv ℝ W x (g x)
  let D := fun x => Z x * (W x * Δ V x)
  let S := {y | t < V y ∧ V y < 2*T} ∩ Function.support ψ
  let R := S.indicator (fun x => max 0 (H x (e x) (e x)))
  let F := fun x => b*(2*T)^a * ‖fderiv ℝ ψ x‖
  let k := (1/2:ℝ)+(C/(3*T/4))*(b^2*(2*T)^(2*a)/2)
  let J := (tsupport ψ).indicator (fun _ => k)
  have hT : 0 < T := (by positivity : 0 < 2*t).trans htT
  have h₂ : ContDiff ℝ 1 (fderiv ℝ V) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hV).2.2
  have hg : Continuous g :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm.continuous.comp h₂.continuous
  have hH : Continuous H := h₂.continuous_fderiv (by norm_num)
  have hqc : Continuous q := (contDiff_clockHeightFloor t).continuous.comp hV.continuous
  have hq₀ (x : Ambient n) : 0 < q x := clockHeightFloor_pos ht (V x)
  have hVq (x : Ambient n) (hx : t ≤ V x) : q x = V x := clockHeightFloor_eq ht hx
  have hZ₀ : Continuous Z₀ :=
    continuous_const.max (contDiff_clockPatchedCurvatureLog ht hV).continuous
  have hmL : Measurable L := by
    unfold L clockCurvatureLog
    exact ((hV.continuous.measurable.log.const_mul a).sub
      (((hg.norm.pow 2).add hV.continuous).measurable.log.const_mul _)).add_const _
  have hMm : MeasurableSet M :=
    (hV.continuous.measurable measurableSet_Ioo).inter (measurableSet_lt measurable_const hmL)
  have hIm : Measurable I := measurable_const.ite (measurableSet_lt measurable_const hmL) measurable_const
  have hZm : Measurable Z := measurable_const.max hmL
  have hW : ContDiff ℝ 1 W := hψ.mul
    (((contDiff_clockCurvatureWindow t T).of_le (by simp)).comp (hV.of_le (by norm_num)))
  have hWc : HasCompactSupport W := hψc.mul_right
  have hheight (x : Ambient n) (hx : x ∈ tsupport W) : t < V x := by
    have hh : 5*t/4 ≤ V x :=
      (tsupport_clockCurvatureWindow_comp_mul (ψ := ψ) ht hT hV.continuous hx).2.1
    linarith
  have hZeq (x : Ambient n) (hx : x ∈ tsupport W) : Z₀ x = Z x := by
    unfold Z₀ Z L
    rw [(clockPatchedCurvatureLog_eventuallyEq ht hV.continuous (hheight x hx)).eq_of_nhds]
  have hDw : Continuous (fderiv ℝ W) := hW.continuous_fderiv (by norm_num)
  have hAD : Continuous (fun x => a*‖g x‖^2/q x -
      (H x (g x) (g x) + ‖g x‖^2/2)/(‖g x‖^2+q x)) := by
    exact ((hg.norm.pow 2).const_mul a |>.div hqc (fun x => (hq₀ x).ne')).sub
      ((((hH.clm_apply hg).clm_apply hg).add ((hg.norm.pow 2).div_const 2)).div
        ((hg.norm.pow 2).add hqc) (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (hq₀ x)).ne'))
  have hAi : Integrable A := by
    apply integrable_of_continuous_bound_on_compact hWc
      (B := fun x => ‖W x * (a*‖g x‖^2/q x -
        (H x (g x) (g x)+‖g x‖^2/2)/(‖g x‖^2+q x))‖)
    · exact hIm.mul (hW.continuous.measurable.mul
        (((hg.norm.pow 2).measurable.const_mul a |>.div hV.continuous.measurable).sub
          ((((hH.clm_apply hg).clm_apply hg).measurable.add ((hg.norm.pow 2).measurable.div_const 2)).div
            (((hg.norm.pow 2).add hV.continuous).measurable))))
    · exact (hW.continuous.mul hAD).norm
    · intro x hx
      simp [A,image_eq_zero_of_notMem_tsupport hx]
    · intro x hx
      simp only [hVq x (le_of_lt (hheight x hx)),A,I,norm_mul]
      exact mul_le_of_le_one_left (by positivity) (by by_cases h : 0 < L x <;> simp [h])
  have hBi : Integrable B := by
    apply integrable_of_continuous_bound_on_compact hWc
      (B := fun x => ‖Z₀ x * fderiv ℝ W x (g x)‖)
      (hZm.mul (hDw.clm_apply hg).measurable) (hZ₀.mul (hDw.clm_apply hg)).norm
    · intro x hx
      have hz : fderiv ℝ W x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (tsupport_fderiv_subset ℝ h))
      simp [B,hz]
    · intro x hx
      simp [B,hZeq x hx]
  have hΔc := continuous_laplacian_of_contDiff_two hV
  have hDi : Integrable D := by
    apply integrable_of_continuous_bound_on_compact hWc
      (B := fun x => ‖Z₀ x * (W x * Δ V x)‖)
      (hZm.mul (hW.continuous.mul hΔc).measurable) (hZ₀.mul (hW.continuous.mul hΔc)).norm
    · intro x hx
      simp [D,image_eq_zero_of_notMem_tsupport hx]
    · intro x hx
      simp [D,hZeq x hx]
  have hEi : Integrable E := by
    apply integrable_of_continuous_bound_on_compact hψc
      (B := fun x => ‖a*(ψ x*‖g x‖^2/q x)‖)
    · exact (measurable_const.mul
        ((hψ.continuous.measurable.mul (hg.norm.pow 2).measurable).div hV.continuous.measurable)
        ).ite hMm measurable_const
    · exact (continuous_const.mul ((hψ.continuous.mul (hg.norm.pow 2)).div hqc
        (fun x => (hq₀ x).ne'))).norm
    · intro x hx
      simp [E,image_eq_zero_of_notMem_tsupport hx]
    · intro x _
      by_cases hx : x ∈ M
      · have hh : t ≤ V x := by have hh' := hx.1.1; linarith
        simp [E,hx,hVq x hh]
      · exact (show ‖E x‖ = 0 by simp only [E,ite_eq_right hx,norm_zero]).le.trans (by positivity)
  have hSm : MeasurableSet S :=
    ((measurableSet_lt measurable_const hV.continuous.measurable).inter
      (measurableSet_lt hV.continuous.measurable measurable_const)).inter
      (measurableSet_support hψ.continuous.measurable)
  have hem : Measurable e :=
    measurable_const.ite (measurableSet_eq_fun hg.measurable measurable_const)
      (hg.norm.measurable.inv.smul hg.measurable)
  have he₁ (x : Ambient n) : ‖e x‖ ≤ 1 := by
    by_cases hx : g x = 0
    · simpa [e,hx] using he₀
    · have hpos := norm_pos_iff.mpr hx
      dsimp only [e]
      rw [ite_eq_right hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
  have ev : Continuous (fun z : ((Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) × Ambient n) =>
      z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have ev' : Continuous (fun z : ((Ambient n →L[ℝ] ℝ) × Ambient n) =>
      z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hemH : Measurable (fun x => H x (e x) (e x)) :=
    ev'.measurable.comp ((ev.measurable.comp (hH.measurable.prodMk hem)).prodMk hem)
  let P := (tsupport ψ) ×ˢ (Metric.closedBall (0:Ambient n) 1 ×ˢ Metric.closedBall (0:Ambient n) 1)
  let fP := fun z : Ambient n × (Ambient n × Ambient n) => max 0 (H z.1 z.2.1 z.2.2)
  have hP : IsCompact P := hψc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hfP : Continuous fP := continuous_const.max
    ((((hH.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd)))
  obtain ⟨N,hN⟩ := hP.bddAbove_image hfP.continuousOn
  have hRi : Integrable R := by
    apply integrable_of_continuous_bound_on_compact hψc
      (B := fun _ => max 0 N)
      ((measurable_const.max hemH).indicator hSm) continuous_const
    · exact fun x hx => indicator_of_notMem (fun hs : x ∈ S => hx (subset_closure hs.2)) _
    · intro x hxK
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
        have hh : e x ∈ Metric.closedBall (0:Ambient n) 1 := by simpa using he₁ x
        exact (hN ⟨(x,e x,e x),⟨hxK,hh,hh⟩,rfl⟩).trans (le_max_right _ _)
      · rw [indicator_of_notMem hx,norm_zero]
        exact le_max_left _ _
  have hFi : Integrable F := by
    apply (continuous_const.mul (hψ.continuous_fderiv (by norm_num)).norm
      ).integrable_of_hasCompactSupport
    exact ((hψc.fderiv (𝕜 := ℝ)).comp_left (g := norm) (by simp)).mul_left
  have hJi : Integrable J :=
    (integrable_indicator_iff (isClosed_tsupport ψ).measurableSet).2
      ((continuous_const : Continuous (fun _ : Ambient n => k)).continuousOn.integrableOn_compact hψc)
  have hI := integral_clock_curvature_transfer_assemble hEi hAi hBi hDi hRi hFi hJi
    (integral_clock_curvature_identity ht hV hW hVc hWc hheight) (fun x =>
      clock_curvature_transfer_pointwise ha hb ht htT hC₀ hC hV hψ hψ01 hΔ e₀ x)
  let G := {x | V x ∈ Ioo (2*t) T ∧ ‖fderiv ℝ V x‖^2+V x < b^2*(V x)^(2*a)}
  have hMg : M = G := by
    ext x
    constructor
    · intro ⟨hh,hL⟩
      refine ⟨hh,?_⟩
      have hp : 0 < V x := (by positivity : 0 < 2*t).trans hh.1
      rw [←toDual_gradient (𝕜 := ℝ),(InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
      exact (clockCurvatureLog_pos_iff hp hb).mp hL
    · intro ⟨hh,hL⟩
      refine ⟨hh,(clockCurvatureLog_pos_iff ((by positivity : 0 < 2*t).trans hh.1) hb).mpr ?_⟩
      rwa [←toDual_gradient (𝕜 := ℝ),(InnerProductSpace.toDual ℝ (Ambient n)).norm_map] at hL
  have hEE : E = M.indicator (fun x => a*(ψ x*‖fderiv ℝ V x‖^2/V x)) := by
    funext x
    have hnorm : ‖fderiv ℝ V x‖ = ‖g x‖ := by
      rw [←toDual_gradient (𝕜 := ℝ),(InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
    by_cases hx : x ∈ M
    · simp only [E,ite_eq_left hx,indicator_of_mem hx,hnorm]
    · simp only [E,ite_eq_right hx,indicator_of_notMem hx]
  change a * (∫ x in G, ψ x*‖fderiv ℝ V x‖^2/V x) ≤ (∫ x in S,max 0 (H x (e x) (e x))) +
    b*(2*T)^a*(∫ x, ‖fderiv ℝ ψ x‖) + k * volume.real (tsupport ψ)
  rw [← hMg]
  rw [hEE,integral_indicator hMm] at hI
  simp only [R,F,J,integral_indicator hSm,integral_indicator (isClosed_tsupport ψ).measurableSet,
    integral_const_mul,setIntegral_const] at hI
  simpa [mul_comm] using hI

end Codimension
