module

public import Codimension.LogRegularizedEnergy
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology

namespace Codimension

/-- Restrict the regularized energy to its middle heights at a uniformly
bounded cost, then remove the regularizer on the middle-height term. -/
theorem greenLog_regularized_to_middle {n : ℕ} (hn : 3 ≤ n)
    {U E : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) (hE : MeasurableSet E)
    (hEU : E ⊆ U \ {p}) {G ψ : Ambient n → ℝ}
    (hGc : ContinuousOn G E) (hψc : ContinuousOn ψ E)
    (hG : ∀ x ∈ E, G x ∈ Icc 0 (greenNewton U p x))
    (hψ : ∀ x ∈ E, ψ x ∈ Icc 0 1)
    {t T A : ℝ} (ht : 0 < t) (hT : 2*t < T) (hA : 0 ≤ A)
    (hheight : ∀ x ∈ E, greenNewton U p x ∈ Icc 0 A) :
    let u := greenNewton U p
    (∫ x in E, G x*ψ x*‖fderiv ℝ u x‖^2/(u x+t)^2) ≤
      (∫ x in E ∩ u ⁻¹' Ioo (2*t) T, G x*ψ x*‖fderiv ℝ u x‖^2/(u x)^2) + 2 + A/T := by
  let u := greenNewton U p
  let v := fun x => ‖fderiv ℝ u x‖^2
  let e := fun x => G x*ψ x*v x/(u x+t)^2
  let e' := fun x => G x*ψ x*v x/(u x)^2
  let Lo := E ∩ u ⁻¹' Iic (2*t)
  let Mid := E ∩ u ⁻¹' Ioo (2*t) T
  let Hi := E ∩ u ⁻¹' Ici T
  have hT₀ : 0 < T := by linarith
  have hLoE : Lo ⊆ E := inter_subset_left
  have hMidE : Mid ⊆ E := inter_subset_left
  have hHiE : Hi ⊆ E := inter_subset_left
  letI : IsFiniteMeasure (harmonicMeasure U p) :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt ENNReal.one_lt_top⟩
  have hum : Measurable u := measurable_greenNewton U p
  have hLo : MeasurableSet Lo := hE.inter (hum measurableSet_Iic)
  have hMid : MeasurableSet Mid := hE.inter (hum measurableSet_Ioo)
  have hHi : MeasurableSet Hi := hE.inter (hum measurableSet_Ici)
  have hUp : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
  have hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (U \ {p}) := by
    apply (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb hp).mono
    rintro x ⟨hx,hxp⟩ (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) hx
    · exact hxp he
  have huc := hu.continuousOn.mono hEU
  have hvc := (((contDiffOn_infty_iff_fderiv_of_isOpen hUp).mp hu).2.continuousOn.norm.pow 2).mono hEU
  have hnum : ContinuousOn (fun x => G x*ψ x*v x) E := (hGc.mul hψc).mul hvc
  have hpos (x : Ambient n) (hx : x ∈ E) : 0 < u x+t :=
    add_pos_of_nonneg_of_pos (hheight x hx).1 ht
  have hec : ContinuousOn e E := hnum.div ((huc.add continuousOn_const).pow 2)
    (fun x hx => (sq_pos_of_pos (hpos x hx)).ne')
  have hmidpos (x : Ambient n) (hx : x ∈ Mid) : 0 < u x := by
    have hx' := hx.2.1
    linarith
  have he'c : ContinuousOn e' Mid := (hnum.mono hMidE).div ((huc.mono hMidE).pow 2)
    (fun x hx => (sq_pos_of_pos (hmidpos x hx)).ne')
  have hvi : IntegrableOn v E :=
    integrableOn_greenGradient_sq_of_heightBand hn hU hUb hp hE hEU hheight
  have hener (x : Ambient n) (hx : x ∈ E) : 0 ≤ e x :=
    div_nonneg (mul_nonneg (mul_nonneg (hG x hx).1 (hψ x hx).1) (sq_nonneg _)) (sq_nonneg _)
  have hener_le (x : Ambient n) (hx : x ∈ E) : e x ≤ (1/t)*v x :=
    weighted_log_energy_le (hG x hx).1 (hG x hx).2 (hψ x hx) ht
  have hei : IntegrableOn e E := by
    apply (hvi.const_mul (1/t)).mono' (hec.aestronglyMeasurable hE)
    filter_upwards [ae_restrict_mem hE] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hener x hx)] using hener_le x hx
  have hnume (x : Ambient n) (hx : x ∈ E) : 0 ≤ G x*ψ x*v x :=
    mul_nonneg (mul_nonneg (hG x hx).1 (hψ x hx).1) (sq_nonneg _)
  have hcoeff (x : Ambient n) (hx : x ∈ E) : G x*ψ x ≤ u x :=
    (mul_le_of_le_one_right (hG x hx).1 (hψ x hx).2).trans (hG x hx).2
  have hmidcoeff (x : Ambient n) (hx : x ∈ Mid) :
      e' x ≤ (1/(2*t))*v x := by
    have hux := hmidpos x hx
    have hdt : 0 < 2*t := by positivity
    have hd : (G x*ψ x)/(u x)^2 ≤ 1/u x :=
      (div_le_iff₀ (sq_pos_of_pos hux)).mpr (by
        have heq : (1/u x)*(u x)^2 = u x := by field_simp
        rw [heq]
        exact hcoeff x hx.1)
    calc
      _ = ((G x*ψ x)/(u x)^2)*v x := by dsimp [e']; ring
      _ ≤ (1/(2*t))*v x := mul_le_mul_of_nonneg_right
        (hd.trans (one_div_le_one_div_of_le hdt hx.2.1.le)) (sq_nonneg _)
  have he'i : IntegrableOn e' Mid := by
    apply ((hvi.mono_set hMidE).const_mul (1/(2*t))).mono' (he'c.aestronglyMeasurable hMid)
    filter_upwards [ae_restrict_mem hMid] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hnume x hx.1) (sq_nonneg _))]
    exact hmidcoeff x hx
  have hmid : (∫ x in Mid, e x) ≤ ∫ x in Mid, e' x := by
    apply integral_mono_ae (hei.mono_set hMidE) he'i
    filter_upwards [ae_restrict_mem hMid] with x hx
    exact div_le_div_of_nonneg_left (hnume x hx.1) (sq_pos_of_pos (hmidpos x hx)) (by
      nlinarith [hmidpos x hx])
  have hlowV : (∫ x in Lo, v x) ≤ 2*t := by
    have h := greenGradient_lintegral_le_of_heightBand hn hU hUb hp hLo (hLoE.trans hEU)
      (a := 0) le_rfl (fun x hx => ⟨(hheight x hx.1).1,hx.2⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal (hvi.mono_set hLoE)
      (ae_of_all _ fun x => sq_nonneg _), sub_zero] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hlow : (∫ x in Lo, e x) ≤ 2 := by
    have hh : (∫ x in Lo, e x) ≤ ∫ x in Lo, (1/t)*v x := by
      apply integral_mono_ae (hei.mono_set hLoE) ((hvi.mono_set hLoE).const_mul (1/t))
      filter_upwards [ae_restrict_mem hLo] with x hx
      exact hener_le x hx.1
    rw [integral_const_mul] at hh
    apply hh.trans
    calc
      _ ≤ (1/t)*(2*t) := mul_le_mul_of_nonneg_left hlowV (by positivity)
      _ = 2 := by field_simp
  have hhighV : (∫ x in Hi, v x) ≤ A := by
    have h := greenGradient_lintegral_le_of_heightBand hn hU hUb hp hHi (hHiE.trans hEU)
      (a := 0) le_rfl (fun x hx => hheight x hx.1)
    rw [← ofReal_integral_eq_lintegral_ofReal (hvi.mono_set hHiE)
      (ae_of_all _ fun x => sq_nonneg _), sub_zero] at h
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp h
  have hhigh : (∫ x in Hi, e x) ≤ A/T := by
    have hh : (∫ x in Hi, e x) ≤ ∫ x in Hi, (1/T)*v x := by
      apply integral_mono_ae (hei.mono_set hHiE) ((hvi.mono_set hHiE).const_mul (1/T))
      filter_upwards [ae_restrict_mem hHi] with x hx
      have hux : 0 < u x := hT₀.trans_le hx.2
      have hq := weighted_log_energy_le (v := ‖fderiv ℝ u x‖) (hG x hx.1).1
        (hG x hx.1).2 (hψ x hx.1) ht
      have hd : (G x*ψ x)/(u x+t)^2 ≤ 1/(u x+t) :=
        (div_le_iff₀ (sq_pos_of_pos (hpos x hx.1))).mpr (by
          have heq : (1/(u x+t))*(u x+t)^2 = u x+t := by field_simp
          rw [heq]
          exact (hcoeff x hx.1).trans (by linarith))
      calc
        _ = ((G x*ψ x)/(u x+t)^2)*v x := by dsimp [e]; ring
        _ ≤ (1/T)*v x := mul_le_mul_of_nonneg_right
          (hd.trans (one_div_le_one_div_of_le hT₀ (by have h : T ≤ u x := hx.2; linarith))) (sq_nonneg _)
    rw [integral_const_mul] at hh
    calc
      _ ≤ (1/T)*(∫ x in Hi, v x) := hh
      _ ≤ (1/T)*A := mul_le_mul_of_nonneg_left hhighV (by positivity)
      _ = A/T := by ring
  have hdisLM : Disjoint Lo Mid := disjoint_left.mpr fun _ hlo hmid =>
    (not_lt_of_ge hlo.2) hmid.2.1
  have hdisLH : Disjoint (Lo ∪ Mid) Hi := disjoint_left.mpr fun x hx hh => by
    rcases hx with hl | hm
    · exact (not_le_of_gt hT) (hh.2.trans hl.2)
    · exact (not_lt_of_ge hh.2) hm.2.2
  have hun : E = Lo ∪ Mid ∪ Hi := by
    ext x
    constructor
    · intro hx
      by_cases hlow : u x ≤ 2*t
      · exact Or.inl (Or.inl ⟨hx,hlow⟩)
      · by_cases hhigh : T ≤ u x
        · exact Or.inr ⟨hx,hhigh⟩
        · exact Or.inl (Or.inr ⟨hx,lt_of_not_ge hlow,lt_of_not_ge hhigh⟩)
    · rintro ((hl | hm) | hh)
      · exact hl.1
      · exact hm.1
      · exact hh.1
  change (∫ x in E, e x) ≤ (∫ x in Mid, e' x) + 2 + A/T
  rw [hun, setIntegral_union hdisLH hHi (hei.mono_set (union_subset hLoE hMidE)) (hei.mono_set hHiE),
    setIntegral_union hdisLM hMid (hei.mono_set hLoE) (hei.mono_set hMidE)]
  linarith

end Codimension
