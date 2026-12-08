module

public import Codimension.ClockRetainedJet
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- Integrability of the smoothed height-energy ratio above any fixed
positive height on the support of a smooth bounded cutoff. -/
theorem integrableOn_clockMollified_energy {n : ℕ} (hn : 0 < n)
    {U A : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (p : Ambient n) (r : ℝ) {ψ : Ambient n → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hA : MeasurableSet A) {a : ℝ} (ha : 0 < a)
    (hAa : ∀ x ∈ A, a < clockMollifiedGreen U p r x) :
    let V := clockMollifiedGreen U p r
    IntegrableOn (fun x => ψ x * ‖fderiv ℝ V x‖^2 / V x) A := by
  let V := clockMollifiedGreen U p r
  let num := fun x => ψ x * ‖fderiv ℝ V x‖^2
  have hv := contDiff_clockMollifiedGreen hn hU hUb p r
  have hv1 : ContDiff ℝ 1 V := hv.of_le (by simp)
  have hnum : Continuous num := hψ.mul ((hv1.continuous_fderiv (by norm_num)).norm.pow 2)
  have hnumi : Integrable num := hnum.integrable_of_hasCompactSupport hψc.mul_right
  have hdiv : ContinuousOn (fun x => num x/V x) A :=
    hnum.continuousOn.div hv.continuous.continuousOn (fun x hx => (ha.trans (hAa x hx)).ne')
  apply ((hnumi.norm.const_mul a⁻¹).integrableOn).mono' (hdiv.aestronglyMeasurable hA)
  filter_upwards [ae_restrict_mem hA] with x hx
  rw [norm_div,Real.norm_eq_abs (V x),abs_of_pos (ha.trans (hAa x hx)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (hAa x hx).le) (norm_nonneg _)

/-- The deterministic retained-sector argument delivers the lower
limit in (2.12) for the explicit normalized radial kernel. The stated
separation and decay assumptions are purely spatial inputs of the
nested-pair argument, not assumptions on gradients or mollification. -/
theorem clock_slope_sublevel_lower {n : ℕ} (hn : 3 ≤ n)
    {D B K F : Set (Ambient n)} {p : Ambient n}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hp : p ∈ D)
    (hDc : Dᶜ.Nonempty) (hFm : MeasurableSet F)
    (hU : IsOpen (connectedComponentIn (B \ K) p))
    (hUb : Bornology.IsBounded (connectedComponentIn (B \ K) p))
    (hDU : D ⊆ connectedComponentIn (B \ K) p)
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ01 : ∀ x, ψ x ∈ Icc 0 1)
    (hψp : ψ =ᶠ[𝓝 p] fun _ => 0) (hψF : EqOn ψ (fun _ => 1) F)
    {A P Q β β' C C' ρ ρ' δ b T : ℝ}
    (hA : 0 ≤ A) (hβ : 1 < β) (hβ' : β < β') (hβ₂ : β < 2)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hδ : 0 < δ)
    (hb : 0 < b) (hT : 0 < T)
    (hP : ∀ x, ‖fderiv ℝ ψ x‖ ≤ P) (hQ : ∀ x, |Δ ψ x| ≤ Q)
    (hsep : ∀ x ∈ tsupport ψ, Metric.closedBall x δ ⊆ B ∧ δ ≤ dist x p)
    (hdec : ∀ x ∈ D, Metric.infDist x K < ρ →
      greenNewton D p x ≤ C*(Metric.infDist x K)^β')
    (hbig : ∀ x ∈ connectedComponentIn (B \ K) p, Metric.infDist x F < ρ' →
      greenNewton (connectedComponentIn (B \ K) p) p x ≤ C'*(Metric.infDist x F)^β')
    (hheight : ∀ x ∈ (D \ {p}) ∩ tsupport ψ,
      greenNewton (connectedComponentIn (B \ K) p) p x ∈ Icc 0 A) :
    let U := connectedComponentIn (B \ K) p
    let a := 1-1/β
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      let V := clockMollifiedGreen U p (t^2)
      (harmonicMeasure D p F).toReal - ε ≤
        (∫ x in {x | V x ∈ Ioo (2*t) T ∧
          ‖fderiv ℝ V x‖^2 + V x < b^2*(V x)^(2*a)},
          ψ x * ‖fderiv ℝ V x‖^2 / V x) / Real.log (1/t) := by
  let U := connectedComponentIn (B \ K) p
  let a := 1-1/β
  let u := greenNewton U p
  let G := greenNewton D p
  let E := (D \ {p}) ∩ tsupport ψ
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hβ'₀ : 0 < β' := hβ₀.trans hβ'
  have ha : 0 < a := by
    dsimp [a]
    linarith [(div_lt_one hβ₀).mpr hβ]
  have ha₂ : a < 1/2 := by
    have h : (1:ℝ)/2 < 1/β := (div_lt_div_iff₀ (by norm_num) hβ₀).mpr (by simpa using hβ₂)
    dsimp [a]
    linarith
  obtain ⟨γ,hγ,hα,hαβ,hα₁⟩ := exists_retained_exponent_gap hβ hβ'
  let α := (1+γ)/β'
  have hgap : α < 1-a := by dsimp [α,a]; linarith
  obtain ⟨c,hc,hRad⟩ := exists_retained_interior_radius hDU u G hC hρ hβ'₀ hγ hδ hdec
  obtain ⟨T₀,hT₀,hjet⟩ := exists_clock_retained_low_height_jet hn hU hUb (hDU hp)
    hc hα hα₁ ha ha₂ hgap hb
  let S := min 1 (min T T₀)
  have hS : 0 < S := lt_min zero_lt_one (lt_min hT hT₀)
  have hS1 : S ≤ 1 := min_le_left _ _
  have hST : S ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hST₀ : S ≤ T₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L,hL⟩ := green_log_clock_finite_error hn hD hU hDU hDb hUb hDc hFm hp
    hψ hψ01 hψp hψF hA hβ'₀ hρ' hS hheight hP hQ hbig
  have hE : MeasurableSet E :=
    (hD.measurableSet.diff (measurableSet_singleton _)).inter (isClosed_tsupport ψ).measurableSet
  have hEU : E ⊆ U \ {p} := fun _ hx => ⟨hDU hx.1.1,hx.1.2⟩
  have hED : E ⊆ (frontier D ∪ {p})ᶜ := by
    rintro x ⟨⟨hx,hxp⟩,_⟩ (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf) hx
    · exact hxp he
  letI : IsFiniteMeasure (harmonicMeasure D p) :=
    ⟨(harmonicMeasure_apply_le_one D univ p hD).trans_lt ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure (harmonicMeasure U p) :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt ENNReal.one_lt_top⟩
  have hGm : Measurable G := measurable_greenNewton D p
  have hum : Measurable u := measurable_greenNewton U p
  have hGc := (continuousOn_greenNewton_off_frontier hn p hD hDb hp).mono hED
  have hG (x : Ambient n) (hx : x ∈ E) : G x ∈ Icc 0 (u x) :=
    ⟨greenNewton_nonneg_off_frontier hn p hD hDb hp x (hED hx),
      greenNewton_le_of_domain_subset hn hD hU hDb hUb hDU hp x hx.1⟩
  let Ret := fun t : ℝ => (E ∩ u ⁻¹' Ioo (2*t) S) ∩ {x | (u x)^(1+γ) ≤ G x}
  let en := fun x => G x * ψ x * ‖fderiv ℝ u x‖^2 / (u x)^2
  have hret1 (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (htS : 2*t < S) :
      (harmonicMeasure D p F).toReal * Real.log (1/t) - (L+S^γ/γ) ≤
        ∫ x in Ret t, en x := by
    have h1 := hL t ht ht₁ htS
    have h2 := green_log_clock_trim_ratio hn hU hUb (hDU hp) hE hEU hGm hGc
      hψ.continuous.continuousOn (fun x _ => hψ01 x) hG ht hS hγ
    dsimp only at h1 h2 ⊢
    linarith
  dsimp only
  intro ε hε
  have hlim := eventually_ge_of_log_finite_error hS hret1 ε hε
  have hlog : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Real.log (1/t) := by
    have htend : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
      simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact (tendsto_atTop.mp htend 1).mono fun _ h => zero_lt_one.trans_le h
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), hjet,hlim,hlog] with t ht hj hl hlog
  have ht₀ : 0 < t := ht
  let V := clockMollifiedGreen U p (t^2)
  let Good : Set (Ambient n) := {x | V x ∈ Ioo (2*t) T ∧
    ‖fderiv ℝ V x‖^2 + V x < b^2*(V x)^(2*a)}
  let E' := fun x => ψ x * ‖fderiv ℝ V x‖^2 / V x
  have hGood (x : Ambient n) (hx : x ∈ Ret t) :
      x ∈ Good ∧ V x = u x ∧ fderiv ℝ V x = fderiv ℝ u x := by
    have hxE : x ∈ E := hx.1.1
    have hxlo : 2*t < u x := hx.1.2.1
    have hxhi : u x < S := hx.1.2.2
    have hxpos : 0 < u x := (by positivity : 0 < 2*t).trans hxlo
    obtain ⟨d,_,hd,hdb⟩ := hRad x hxE.1.1 hxpos (hxhi.le.trans hS1) hx.2
      (hsep x hxE.2).1 (hsep x hxE.2).2
    obtain ⟨hV,hV',hs⟩ := hj x d hxlo (hxhi.trans_le hST₀) hd hdb
    change V x = u x at hV
    change fderiv ℝ V x = fderiv ℝ u x at hV'
    refine ⟨⟨⟨?_,?_⟩,hs⟩,hV,hV'⟩
    · change 2*t < V x
      rwa [hV]
    · change V x < T
      rw [hV]
      exact hxhi.trans_le hST
  have hRet : MeasurableSet (Ret t) :=
    (hE.inter (hum measurableSet_Ioo)).inter (measurableSet_le (hum.pow_const _) hGm)
  have hV := contDiff_clockMollifiedGreen (by omega : 0 < n) hU hUb p (t^2)
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by simp)
  have hGm' : MeasurableSet Good := by
    have hh : Measurable (fun x => ‖fderiv ℝ V x‖^2) :=
      ((hV1.continuous_fderiv (by norm_num)).norm.pow 2).measurable
    exact (hV.continuous.measurable measurableSet_Ioo).inter
      (measurableSet_lt (hh.add hV.continuous.measurable)
        (measurable_const.mul (hV.continuous.measurable.pow_const _)))
  have hInt := integrableOn_clockMollified_energy (by omega : 0 < n) hU hUb p (t^2)
    hψ.continuous hψc hGm' (by positivity : 0 < 2*t) (fun x hx => hx.1.1)
  have hcmp (x : Ambient n) (hx : x ∈ Ret t) : en x ≤ E' x := by
    obtain ⟨_,hV,hV'⟩ := hGood x hx
    change G x*ψ x*‖fderiv ℝ u x‖^2/(u x)^2 ≤ ψ x*‖fderiv ℝ V x‖^2/(V x)
    rw [hV,hV']
    have hpos : 0 < u x := (by positivity : 0 < 2*t).trans hx.1.2.1
    have hcoeff := (hG x hx.1.1).2
    calc
      _ ≤ u x * ψ x * ‖fderiv ℝ u x‖^2 / (u x)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (hψ01 x).1) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by field_simp
  have hsub : Ret t ⊆ Good := fun x hx => (hGood x hx).1
  have hen0 (x : Ambient n) (hx : x ∈ Ret t) : 0 ≤ en x :=
    div_nonneg (mul_nonneg (mul_nonneg (hG x hx.1.1).1 (hψ01 x).1) (sq_nonneg _)) (sq_nonneg _)
  have henI : IntegrableOn en (Ret t) := by
    have hUp : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
    have hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (U \ {p}) := by
      apply (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb (hDU hp)).mono
      rintro x ⟨hx,hxp⟩ (hf | he)
      · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) hx
      · exact hxp he
    have hRU : Ret t ⊆ U \ {p} := fun x hx => hEU hx.1.1
    have hR_E : Ret t ⊆ E := fun x hx => hx.1.1
    have hvc := (((contDiffOn_infty_iff_fderiv_of_isOpen hUp).mp hu).2.continuousOn.norm.pow 2).mono hRU
    have henc : ContinuousOn en (Ret t) :=
      (((hGc.mono hR_E).mul hψ.continuous.continuousOn).mul hvc).div
        ((hu.continuousOn.mono hRU).pow 2) (fun x hx => (sq_pos_of_pos
          ((by positivity : 0 < 2*t).trans hx.1.2.1)).ne')
    apply (hInt.mono_set hsub).mono' (henc.aestronglyMeasurable hRet)
    filter_upwards [ae_restrict_mem hRet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hen0 x hx)]
    exact hcmp x hx
  have hintegral : (∫ x in Ret t, en x) ≤ ∫ x in Good, E' x := by
    calc
      _ ≤ ∫ x in Ret t, E' x :=
        integral_mono_ae henI (hInt.mono_set hsub)
          ((ae_restrict_mem hRet).mono hcmp)
      _ ≤ _ := setIntegral_mono_set hInt ((ae_restrict_mem hGm').mono fun x hx =>
        div_nonneg (mul_nonneg (hψ01 x).1 (sq_nonneg _))
          (le_of_lt ((by positivity : 0 < 2*t).trans hx.1.1))) (Eventually.of_forall hsub)
  exact hl.trans (div_le_div_of_nonneg_right hintegral hlog.le)

end Codimension
