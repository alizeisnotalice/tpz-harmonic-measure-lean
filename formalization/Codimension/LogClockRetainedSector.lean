module

public import Codimension.LogClockSmallRatio
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology

namespace Codimension

/-- Discard the sector G < U^(1+γ) from a finite-height energy integral.
The unweighted bound costs at most the fixed quantity T^γ/γ. -/
theorem green_log_clock_trim_ratio {n : ℕ} (hn : 3 ≤ n)
    {U E : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) (hE : MeasurableSet E) (hEU : E ⊆ U \ {p})
    {G ψ : Ambient n → ℝ} (hGm : Measurable G) (hGc : ContinuousOn G E)
    (hψc : ContinuousOn ψ E) (hψ : ∀ x ∈ E, ψ x ∈ Icc 0 1)
    (hG : ∀ x ∈ E, G x ∈ Icc 0 (greenNewton U p x))
    {t T γ : ℝ} (ht : 0 < t) (hT : 0 < T) (hγ : 0 < γ) :
    let u := greenNewton U p
    let Mid := E ∩ u ⁻¹' Ioo (2*t) T
    let Ret := Mid ∩ {x | (u x)^(1+γ) ≤ G x}
    let energy := fun x => G x*ψ x*‖fderiv ℝ u x‖^2/(u x)^2
    (∫ x in Mid, energy x) ≤ (∫ x in Ret, energy x) + T^γ/γ := by
  let u := greenNewton U p
  let Mid := E ∩ u ⁻¹' Ioo (2*t) T
  let Ret := Mid ∩ {x | (u x)^(1+γ) ≤ G x}
  let Bad := Mid ∩ {x | G x < (u x)^(1+γ)}
  let v := fun x => ‖fderiv ℝ u x‖^2
  let energy := fun x => G x*ψ x*v x/(u x)^2
  letI : IsFiniteMeasure (harmonicMeasure U p) :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt ENNReal.one_lt_top⟩
  have hum : Measurable u := measurable_greenNewton U p
  have hMid : MeasurableSet Mid := hE.inter (hum measurableSet_Ioo)
  have hRet : MeasurableSet Ret :=
    hMid.inter (measurableSet_le (hum.pow_const _) hGm)
  have hBad : MeasurableSet Bad :=
    hMid.inter (measurableSet_lt hGm (hum.pow_const _))
  have hMidE : Mid ⊆ E := inter_subset_left
  have hMidU : Mid ⊆ U \ {p} := hMidE.trans hEU
  have hRetMid : Ret ⊆ Mid := inter_subset_left
  have hBadMid : Bad ⊆ Mid := inter_subset_left
  have ht2 : 0 < 2*t := by positivity
  have hMidpos (x : Ambient n) (hx : x ∈ Mid) : 0 < u x := ht2.trans hx.2.1
  have hH (x : Ambient n) (hx : x ∈ Mid) : u x ∈ Ioc 0 T := ⟨hMidpos x hx,hx.2.2.le⟩
  have hvi : IntegrableOn v Mid := integrableOn_greenGradient_sq_of_heightBand hn hU hUb
    hp hMid hMidU (fun x hx => ⟨(hH x hx).1.le,(hH x hx).2⟩)
  have hUp : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
  have hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (U \ {p}) := by
    apply (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb hp).mono
    rintro x ⟨hx,hxp⟩ (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) hx
    · exact hxp he
  have hvc := (((contDiffOn_infty_iff_fderiv_of_isOpen hUp).mp hu).2.continuousOn.norm.pow 2).mono hMidU
  have hEc : ContinuousOn energy Mid :=
    (((hGc.mono hMidE).mul (hψc.mono hMidE)).mul hvc).div
      ((hu.continuousOn.mono hMidU).pow 2) (fun x hx => (sq_pos_of_pos (hMidpos x hx)).ne')
  have hE0 (x : Ambient n) (hx : x ∈ Mid) : 0 ≤ energy x :=
    div_nonneg (mul_nonneg (mul_nonneg (hG x hx.1).1 (hψ x hx.1).1) (sq_nonneg _)) (sq_nonneg _)
  have hcoef (x : Ambient n) (hx : x ∈ Mid) : G x*ψ x ≤ u x :=
    (mul_le_of_le_one_right (hG x hx.1).1 (hψ x hx.1).2).trans (hG x hx.1).2
  have hEi : IntegrableOn energy Mid := by
    apply (hvi.const_mul (1/(2*t))).mono' (hEc.aestronglyMeasurable hMid)
    filter_upwards [ae_restrict_mem hMid] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hE0 x hx)]
    have hu₀ := hMidpos x hx
    have hd : (G x*ψ x)/(u x)^2 ≤ 1/u x :=
      (div_le_iff₀ (sq_pos_of_pos hu₀)).mpr (by
        rw [show (1/u x)*(u x)^2 = u x by field_simp]
        exact hcoef x hx)
    calc
      _ = ((G x*ψ x)/(u x)^2)*v x := by dsimp [energy]; ring
      _ ≤ (1/(2*t))*v x := mul_le_mul_of_nonneg_right
        (hd.trans (one_div_le_one_div_of_le ht2 hx.2.1.le)) (sq_nonneg _)
  have hdisc := green_log_clock_small_ratio_bound hn hU hUb hp hBad (hBadMid.trans hMidU)
    hT hγ (fun x hx => hψ x hx.1.1) (fun x hx => hH x hx.1) (fun _ hx => hx.2.le)
  have hdisc' : (∫ x in Bad, energy x) ≤ T^γ/γ := by
    have hnon : 0 ≤ T^γ/γ := by positivity
    change (∫⁻ x in Bad, ENNReal.ofReal (energy x)) ≤ ENNReal.ofReal (T^γ/γ) at hdisc
    rw [← ofReal_integral_eq_lintegral_ofReal (hEi.mono_set hBadMid)
      ((ae_restrict_mem hBad).mono fun x hx => hE0 x hx.1)] at hdisc
    exact (ENNReal.ofReal_le_ofReal_iff hnon).mp hdisc
  have hun : Mid = Ret ∪ Bad := by
    ext x
    constructor
    · intro hx
      by_cases hr : (u x)^(1+γ) ≤ G x
      · exact Or.inl ⟨hx,hr⟩
      · exact Or.inr ⟨hx,lt_of_not_ge hr⟩
    · rintro (hr | hb)
      · exact hr.1
      · exact hb.1
  have hdis : Disjoint Ret Bad := disjoint_left.mpr fun x hr hb =>
    (not_lt_of_ge (show (u x)^(1+γ) ≤ G x from hr.2)) (show G x < (u x)^(1+γ) from hb.2)
  change (∫ x in Mid, energy x) ≤ (∫ x in Ret, energy x) + T^γ/γ
  rw [hun,setIntegral_union hdis hBad (hEi.mono_set hRetMid) (hEi.mono_set hBadMid)]
  exact add_le_add_right hdisc' _

end Codimension
