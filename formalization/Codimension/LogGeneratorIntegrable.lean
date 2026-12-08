module

public import Codimension.LogGeneratorDominators
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology Laplacian

namespace Codimension

theorem integrableOn_greenGradient_sq_of_heightBand {n : ℕ} (hn : 3 ≤ n)
    {U E : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) (hE : MeasurableSet E)
    (hEU : E ⊆ U \ {p}) {A : ℝ}
    (hheight : ∀ x ∈ E, greenNewton U p x ∈ Icc 0 A) :
    IntegrableOn (fun x => ‖fderiv ℝ (greenNewton U p) x‖^2) E := by
  let u := greenNewton U p
  have hUp : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
  have hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (U \ {p}) := by
    apply (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb hp).mono
    rintro x ⟨hx,hp'⟩ (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) hx
    · exact hp' he
  have hcon := ((contDiffOn_infty_iff_fderiv_of_isOpen hUp).mp hu).2.continuousOn.norm.pow 2
  refine ⟨(hcon.mono hEU).aestronglyMeasurable hE,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [norm_pow, norm_norm]
  exact (greenGradient_lintegral_le_of_heightBand hn hU hUb hp hE hEU le_rfl hheight).trans_lt
    ENNReal.ofReal_lt_top

/-- Outside the cutoff support and at the pole the localized generator vanishes. -/
theorem greenLogGenerator_eq_zero_off {n : ℕ} {D U : Set (Ambient n)}
    {p x : Ambient n} (hp : p ∈ D)
    {ψ : Ambient n → ℝ} (hψp : ψ =ᶠ[𝓝 p] fun _ => 0) (t : ℝ)
    (hx : x ∉ (D \ {p}) ∩ tsupport ψ) :
    greenLogGenerator D U p ψ t x = 0 := by
  by_cases hxD : x ∈ D
  · by_cases hxp : x = p
    · subst x
      rw [show greenLogGenerator D U p ψ t p = D.indicator (Δ (greenLogTest D U p ψ t)) p from rfl,
        indicator_of_mem hp]
      exact laplacian_greenLogTest_eq_zero_of_eventually_zero p p hψp t
    · have hxsp : x ∉ tsupport ψ := fun h =>
        hx ⟨⟨hxD,fun he => hxp (mem_singleton_iff.mp he)⟩,h⟩
      have hev : ψ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hxsp] with y hy
        exact notMem_support.mp (fun h => hy (subset_closure h))
      rw [show greenLogGenerator D U p ψ t x = D.indicator (Δ (greenLogTest D U p ψ t)) x from rfl,
        indicator_of_mem hxD]
      exact laplacian_greenLogTest_eq_zero_of_eventually_zero p x hev t
  · exact indicator_of_notMem hxD _

/-- The true cutoff log generator is integrable against killed occupation.
The hypotheses say the cutoff and its derivatives are bounded and that its
closed support stays in a bounded height range on the punctured domain. -/
theorem greenLogGenerator_integrable {n : ℕ} (hn : 3 ≤ n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDU : D ⊆ U) {p : Ambient n} (hp : p ∈ D)
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψ01 : ∀ x, ψ x ∈ Icc 0 1) (hψp : ψ =ᶠ[𝓝 p] fun _ => 0)
    {t A P Q : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hheight : ∀ x ∈ (D \ {p}) ∩ tsupport ψ, greenNewton U p x ∈ Icc 0 A)
    (hP : ∀ x, ‖fderiv ℝ ψ x‖ ≤ P) (hQ : ∀ x, |Δ ψ x| ≤ Q) :
    Integrable (greenLogGenerator D U p ψ t) (killedOccupation D p) := by
  let g := greenLogGenerator D U p ψ t
  let u := greenNewton U p
  let E := (D \ {p}) ∩ tsupport ψ
  let v := fun x => ‖fderiv ℝ u x‖^2
  have hE : MeasurableSet E := (hD.measurableSet.diff (measurableSet_singleton _)).inter
    (isClosed_tsupport ψ).measurableSet
  have hEU : E ⊆ U \ {p} := fun _ hx => ⟨hDU hx.1.1,hx.1.2⟩
  have hEb : Bornology.IsBounded E := hDb.subset fun _ hx => hx.1.1
  have hEfin : volume E < ⊤ := hEb.measure_lt_top
  letI : IsFiniteMeasure ((volume : Measure (Ambient n)).restrict E) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hvi : IntegrableOn v E := integrableOn_greenGradient_sq_of_heightBand hn hU hUb
    (hDU hp) hE hEU hheight
  have hmeas : Measurable g :=
    measurable_local_laplacian hD (greenLogTest_contDiffOn hn hD hU hUb hDU hp hψ hψp ht)
  letI : IsFiniteMeasure (harmonicMeasure D p) :=
    ⟨(harmonicMeasure_apply_le_one D univ p hD).trans_lt ENNReal.one_lt_top⟩
  have hGmeas := measurable_greenNewton D p
  have hi : IntegrableOn (fun x => greenNewton D p x * g x) E := by
    have hdom : IntegrableOn (fun x => (1/t)*v x + (2*n*P)*(1+v x) +
        Q*max 1 (A*Real.log (A+1))) E :=
      ((hvi.const_mul (1/t)).add (((integrable_const 1).add hvi).const_mul (2*n*P))).add
        (integrable_const _)
    apply hdom.mono' (hGmeas.mul hmeas).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hE] with x hx
    rw [Real.norm_eq_abs]
    exact greenLogGenerator_weighted_abs_le hn hD hU hDb hUb hDU hp hx.1 hψ
      (hψ01 x) ht ht₁ (hheight x hx).2 (hP x) (hQ x)
  have hzero (x : Ambient n) (hx : x ∉ E) : g x = 0 :=
    greenLogGenerator_eq_zero_off hp hψp t hx
  have hi' : Integrable (fun x => greenNewton D p x * g x) := by
    apply (hi.integrable_indicator hE).congr
    apply ae_of_all
    intro x
    by_cases hx : x ∈ E
    · exact indicator_of_mem hx _
    · change E.indicator (fun y => greenNewton D p y * g y) x = greenNewton D p x * g x
      rw [indicator_of_notMem hx,hzero x hx,mul_zero]
  let κ := killedOccupation D p
  letI : IsFiniteMeasure κ :=
    killedOccupation_isFiniteMeasure (by omega : 0 < n) p hD hDb
  apply (integrable_toReal_rnDeriv_mul_iff (killedOccupation_absolutelyContinuous p hD)).mp
  apply (hi'.const_mul 2).congr
  filter_upwards [occupationGreenDensity_eq_newton_ae hn p hD hDb] with x hx
  have heq : occupationGreenDensity D p x = greenNewton D p x := by rw [hx,greenNewton]
  change 2 * (greenNewton D p x * g x) = (κ.rnDeriv volume x).toReal * g x
  rw [← heq]
  unfold occupationGreenDensity
  ring

end Codimension
