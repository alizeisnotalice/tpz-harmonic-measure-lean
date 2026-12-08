module
public import Codimension.ClockMainAsymptotic
public import Codimension.ClockConcreteCurvature
import Codimension.ClockHeightSeparation
public import Codimension.ClockNewtonSpectators
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter Harmonic Function InnerProductSpace
open scoped ENNReal Topology Gradient

namespace Codimension

set_option maxHeartbeats 1600000 in
theorem exists_clock_comparison_at_fixed_outer_scale {n : ℕ} (hn : 3 ≤ n) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {D B K F : Set (Ambient n)} {p : Ambient n}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hp : p ∈ D) (hDc : Dᶜ.Nonempty)
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hK : IsCompact K)
    (hDU : D ⊆ connectedComponentIn (B \ K) p)
    (hF : IsCompact F) (hFn : F.Nonempty)
    {h s β β' C C' ρ ρ' b T Q : ℝ}
    (hh : 0 < h) (hhp : 2*h < Metric.infDist p F)
    (hhB : ∀ z ∈ F, Metric.closedBall z (2*h) ⊆ B)
    (hβ : 1 < β) (hβ' : β < β') (hβ₂ : β < 2)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hhρ' : h < ρ') (hb : 0 < b) (hT : 0 < T)
    (hdec : ∀ x ∈ D, Metric.infDist x K < ρ →
      greenNewton D p x ≤ C*(Metric.infDist x K)^β')
    (hbig : ∀ x ∈ connectedComponentIn (B \ K) p, Metric.infDist x F < ρ' →
      greenNewton (connectedComponentIn (B \ K) p) p x ≤ C'*(Metric.infDist x F)^β')
    (hSource : FixedSourceBound n s Q)
    (hFrost : IsFrostman s ((harmonicMeasure (connectedComponentIn (B \ K) p) p).restrict F)),
    let μ := harmonicMeasure (connectedComponentIn (B \ K) p) p
    (1-1/β)*(harmonicMeasure D p).real F ≤ μ.real F*Q/β' +
      J*μ.real (Metric.thickening (2*h) F \ F) := by
  obtain ⟨J,hJ,hnear⟩ := exists_clockMollifiedNewtonSource_spectator_eventually_bound hn
  refine ⟨J,hJ,?_⟩
  intro D B K F p hD hDb hp hDc hB hBb hK hDU hF hFn h s β β' C C' ρ ρ' b T Q
    hh hhp hhB hβ hβ' hβ₂ hC hρ hhρ' hb hT hdec hbig hSource hFrost
  let U := connectedComponentIn (B \ K) p
  let μ := harmonicMeasure U p
  let σ := μ.restrict F
  let N := Metric.thickening (2*h) F
  let ν := μ.restrict (N \ F)
  let τ := μ.restrict Nᶜ
  let W := Metric.thickening h F
  let V (t : ℝ) := clockMollifiedGreen U p (t^2)
  let e₀ : Ambient n := EuclideanSpace.basisFun (Fin n) ℝ ⟨0,by omega⟩
  let e (t : ℝ) := clockDirection (V t) e₀
  let A (t : ℝ) := {x | t < V t x ∧ V t x < 2*T} ∩ W
  let H (f : Ambient n → ℝ) := fderiv ℝ (fderiv ℝ f)
  let lc (t : ℝ) := Real.log (1/t)
  have hU : IsOpen U := (hB.sdiff hK.isClosed).connectedComponentIn
  have hUb : Bornology.IsBounded U :=
    hBb.subset ((connectedComponentIn_subset (B \ K) p).trans sdiff_subset)
  letI : IsFiniteMeasure μ := ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt (by simp)⟩
  have hpU : p ∈ U := hDU hp
  have hμ : μ (closure U)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr frontier_subset_closure)
      (harmonicMeasure_frontier_compl hU hpU)
  have hσF : σ Fᶜ = 0 := by
    rw [show σ = μ.restrict F from rfl,Measure.restrict_apply hF.isClosed.measurableSet.compl,
      compl_inter_self,measure_empty]
  have hσsub : σ.support ⊆ F := Measure.support_subset_of_isClosed hF.isClosed (ae_iff.mpr hσF)
  have hσc : IsCompact σ.support := hF.of_isClosed_subset Measure.isClosed_support hσsub
  have hV (t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (V t) :=
    contDiff_clockMollifiedGreen (by omega) hU hUb p (t^2)
  have hW : IsOpen W := Metric.isOpen_thickening
  have hWb : Bornology.IsBounded W := hF.isBounded.thickening
  have hAm (t : ℝ) : MeasurableSet (A t) :=
    ((measurableSet_lt measurable_const (hV t).continuous.measurable).inter
      (measurableSet_lt (hV t).continuous.measurable measurable_const)).inter hW.measurableSet
  have hAW (t : ℝ) : A t ⊆ W := inter_subset_right
  have hAb (t : ℝ) : Bornology.IsBounded (A t) := hWb.subset (hAW t)
  have hem (t : ℝ) : Measurable (e t) := measurable_clockDirection ((hV t).of_le (by simp)) _
  have he₁ (t : ℝ) (x : Ambient n) : ‖e t x‖ = 1 :=
    norm_clockDirection ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one _) x
  obtain ⟨ψ,hψ,hψ01,hpla,hsupp,hcurv⟩ :=
    exists_clock_directional_curvature_lower hn hD hDb hp hDc hB hBb hK hDU hF hFn
      hh hhp hhB hβ hβ' hβ₂ hC hρ (hh.trans hhρ') hb hT hdec hbig
  have hcurv' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1-1/β)*(harmonicMeasure D p).real F-ε ≤
        (∫ x in A t,max 0 (H (V t) x (e t x) (e t x)))/lc t := by
    simpa only [hsupp,A,V,U,H,e,clockDirection,e₀,lc,measureReal_def,W] using hcurv ε hε
  have hβ'₀ : 1 < β' := hβ.trans hβ'
  let C₁ := max 1 C'
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c,hc,hsep⟩ := eventually_clock_height_separation hn hU hUb (p := p) (F := F) (ρ := ρ') hC₁ hβ'₀
    (fun x hx hr => (hbig x hx hr).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 C') (Real.rpow_nonneg Metric.infDist_nonneg _)))
  let R (t : ℝ) := c*t^(1/β')
  have htρ : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 < ρ'-h := by
    apply mem_nhdsWithin_of_mem_nhds
    have hh' : 0 < ρ'-h := sub_pos.mpr hhρ'
    exact (continuous_id.pow 2).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hh'))
  have hsep' : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 < R t ∧ ∀ x ∈ A t, R t < Metric.infDist x F := by
    filter_upwards [hsep,htρ] with t ht ht'
    refine ⟨ht.1,fun x hx => ht.2 x ?_ hx.1.1⟩
    have hd := (Metric.mem_thickening_iff_infDist_lt hFn).mp hx.2
    linarith
  have hAsep : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 < R t ∧ ∀ x ∈ A t, Metric.closedBall x (R t) ⊆ Fᶜ := by
    filter_upwards [hsep'] with t ht
    refine ⟨ht.1,fun x hx y hy hyF => ?_⟩
    have hd := Metric.infDist_le_dist_of_mem (x := x) hyF
    rw [dist_comm] at hd
    exact (ht.2 x hx).not_ge (hd.trans (Metric.mem_closedBall.mp hy))
  have hsepσ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ A t, ∀ y ∈ σ.support, R t ≤ dist x y := by
    filter_upwards [hsep'] with t ht x hx y hy
    exact (ht.2 x hx).le.trans (Metric.infDist_le_dist_of_mem (hσsub hy))
  have hMi : ∀ᶠ t : ℝ in 𝓝[>] 0,
      IntegrableOn (fun x => max 0 (-(H (newtonPotential σ) x (e t x) (e t x)))) (A t) := by
    filter_upwards [hAsep,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht hp'
    have htp : 0 < t := hp'
    exact integrableOn_clock_separated_main_curvature hn σ hF hσF
      (hAm t) (hAb t) (e t) (hem t) (fun x _ => (he₁ t x).le)
      (by positivity) ht.1 ht.2
  have hMb (ε : ℝ) (hε : 0 < ε) := eventually_clock_main_curvature_bound hSource σ hσc hFrost hW hWb A e
    (fun t => ⟨hAm t,hAW t⟩) hem he₁ hc (by positivity : 0 < 1/β') hsepσ hMi hε
  let Y := closure U ∪ W
  have hY : Bornology.IsBounded Y := hUb.closure.union hWb
  obtain ⟨L₀,hL₀⟩ := Metric.isBounded_iff.mp hY
  let L := max 1 L₀
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hNbound := hnear ν hUb.isCompact_closure (clock_restrict_carried_mono μ _ hμ)
    A L hL hAb (fun t z hz x hx => Metric.mem_closedBall.mpr
      ((hL₀ (Or.inr hx.2) (Or.inl hz)).trans (le_max_right _ _)))
  let Kfar := closure U ∩ Nᶜ
  have hNC : IsClosed Nᶜ := Metric.isOpen_thickening.isClosed_compl
  have hKfar : IsCompact Kfar := hUb.isCompact_closure.inter_right hNC
  have hτ : τ Kfarᶜ = 0 := clock_restrict_carried_inter μ hNC.measurableSet isClosed_closure.measurableSet hμ
  have hpdirac : (Measure.dirac p) ({p}:Set (Ambient n))ᶜ = 0 := by simp
  let D₀ := ‖(((n:ℝ)-2)*unitSphereArea n)⁻¹‖*(|2-(n:ℝ)|+|(2-(n:ℝ))*(-(n:ℝ))|) * h^(-(n:ℝ))
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2<h := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (continuous_id.pow 2).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hh))
  have hlog : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < lc t := by
    have ht : Tendsto lc (𝓝[>] 0) atTop := by
      simpa only [lc,one_div,Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact (tendsto_atTop.mp ht 1).mono fun _ ht => zero_lt_one.trans_le ht
  let budget (σ : Measure (Ambient n)) (t : ℝ) :=
    (∫ x in A t,‖H (clockMollifiedNewtonSource σ (t^2)) x‖)/lc t
  have hbudget (mfar : Measure (Ambient n)) [IsFiniteMeasure mfar] {L' : Set (Ambient n)}
      (hLc : IsCompact L') (hmfar : mfar L'ᶜ = 0)
      (hsepL : ∀ t x, x ∈ A t → ∀ y ∈ L', h ≤ ‖x-y‖) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, budget mfar t ≤ ε := by
    intro ε hε
    have hconst := eventually_clock_constant_over_log_lt
      (D₀*mfar.real univ*volume.real W) hε
    filter_upwards [hSmall,hlog,hconst,self_mem_nhdsWithin (s := Ioi (0:ℝ))]
      with t ht hl hε' ht'
    have htp : 0 < t := ht'
    have hr : 0 < t^2 := by positivity
    have hAfinite : volume (A t) ≠ ∞ := ne_of_lt
      ((measure_mono subset_closure).trans_lt (hAb t).isCompact_closure.measure_lt_top)
    have hi : IntegrableOn (fun x => ‖H (clockMollifiedNewtonSource mfar (t^2)) x‖) (A t) :=
      ((continuous_clock_hessian_norm ((contDiff_clockMollifiedNewtonSource hn mfar hr).of_le
        (by simp))).continuousOn.integrableOn_compact (hAb t).isCompact_closure).mono_set subset_closure
    letI : IsFiniteMeasure (volume.restrict (A t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hAfinite.lt_top⟩
    have hbound := integral_mono_ae hi (integrable_const (D₀*mfar.real univ))
      ((ae_restrict_mem (hAm t)).mono (fun x hx =>
        clockMollifiedNewtonSource_far_hessian_le mfar hLc hmfar hr ht (hsepL t x hx)))
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hbound
    have hWfinite : volume W ≠ ∞ := ne_of_lt
      ((measure_mono subset_closure).trans_lt hWb.isCompact_closure.measure_lt_top)
    have hm := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hWfinite (measure_mono (hAW t)))
      (mul_nonneg hD₀ (show 0 ≤ mfar.real univ from ENNReal.toReal_nonneg))
    exact (div_le_div_of_nonneg_right (hbound.trans hm) hl.le).trans hε'.le
  have hP := hbudget (Measure.dirac p) isCompact_singleton hpdirac
    (fun t x hx y hy => by
      rw [mem_singleton_iff.mp hy]
      exact clock_thickening_pole_separation hFn hx.2 hhp)
  have hQ := hbudget τ hKfar hτ
    (fun t x hx y hy => clock_thickening_far_separation hFn hx.2 hy.2)
  have hsplit : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ x in A t,max 0 (H (V t) x (e t x) (e t x)))/lc t ≤
        (∫ x in A t,max 0 (-(H (newtonPotential σ) x (e t x) (e t x))))/lc t +
          budget ν t + budget (Measure.dirac p) t + budget τ t := by
    filter_upwards [hAsep,hlog,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht hl ht'
    have htp : 0 < t := ht'
    have hu := integral_clockMollifiedGreen_split_curvature hn hU hUb hF Metric.isOpen_thickening.measurableSet
      (Metric.self_subset_thickening (by positivity : 0 < 2*h) F)
      (hAm t) (hAb t) p (by positivity) ht.1 ht.2 (e t) (hem t) (fun x _ => (he₁ t x).le)
    have hh' := div_le_div_of_nonneg_right hu hl.le
    change (∫ x in A t,max 0 (H (V t) x (e t x) (e t x)))/lc t ≤
      ((∫ x in A t,max 0 (-(H (newtonPotential σ) x (e t x) (e t x)))) +
        (∫ x in A t,‖H (clockMollifiedNewtonSource (Measure.dirac p) (t^2)) x‖) +
        (∫ x in A t,‖H (clockMollifiedNewtonSource ν (t^2)) x‖) +
        (∫ x in A t,‖H (clockMollifiedNewtonSource τ (t^2)) x‖))/lc t at hh'
    simp only [add_div] at hh'
    change _ ≤ _ + (∫ x in A t,‖H (clockMollifiedNewtonSource ν (t^2)) x‖)/lc t +
       (∫ x in A t,‖H (clockMollifiedNewtonSource (Measure.dirac p) (t^2)) x‖)/lc t +
       (∫ x in A t,‖H (clockMollifiedNewtonSource τ (t^2)) x‖)/lc t
    linarith only [hh']
  have hfinal := clock_observed_comparison_limit (C := Q*(1/β')) (m := σ.real univ)
    (δ := J*ν.real univ) hcurv' hsplit
    (fun ε hε => (hMb ε hε).mono fun t ht => ht.trans_eq (by ring))
    hNbound hP hQ
  have hsreal : σ.real univ = μ.real F := by simp [σ,measureReal_def]
  have hnreal : ν.real univ = μ.real (N \ F) := by simp [ν,measureReal_def]
  rw [hsreal,hnreal] at hfinal
  change (1-1/β)*(harmonicMeasure D p).real F ≤ μ.real F*Q/β' + J*μ.real (N \ F)
  convert hfinal using 1 <;> ring

end Codimension
