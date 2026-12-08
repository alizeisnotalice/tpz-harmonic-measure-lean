module

public import Codimension.LogMiddleHeight
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- Deterministic replacement for the unweighted logarithmic energy
estimate used in Proposition 2.4. The finite-error estimate is stated
before taking the normalized lower limit. -/
theorem green_log_clock_finite_error {n : ℕ} (hn : 3 ≤ n)
    {D U F : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDc : Dᶜ.Nonempty) (hF : MeasurableSet F) {p : Ambient n} (hp : p ∈ D)
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψ01 : ∀ x, ψ x ∈ Icc 0 1) (hψp : ψ =ᶠ[𝓝 p] fun _ => 0)
    (hψF : EqOn ψ (fun _ => 1) F)
    {A β C r P Q T : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hr : 0 < r)
    (hT : 0 < T)
    (hheight : ∀ x ∈ (D \ {p}) ∩ tsupport ψ, greenNewton U p x ∈ Icc 0 A)
    (hP : ∀ x, ‖fderiv ℝ ψ x‖ ≤ P) (hQ : ∀ x, |Δ ψ x| ≤ Q)
    (hdec : ∀ x ∈ U, Metric.infDist x F < r →
      greenNewton U p x ≤ C * (Metric.infDist x F)^β) :
    let E := (D \ {p}) ∩ tsupport ψ
    let u := greenNewton U p
    ∃ K : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → 2*t < T →
      (harmonicMeasure D p F).toReal * Real.log (1/t) - K ≤
        ∫ x in E ∩ u ⁻¹' Ioo (2*t) T,
          greenNewton D p x * ψ x * ‖fderiv ℝ u x‖^2 / (u x)^2 := by
  let E := (D \ {p}) ∩ tsupport ψ
  let m := (volume E).toReal
  let K := max 0 (Real.log (A+1)) + (2*n*P)*(m+A) + Q*max 1 (A*Real.log (A+1))*m
  have hE : MeasurableSet E := (hD.measurableSet.diff (measurableSet_singleton _)).inter
    (isClosed_tsupport ψ).measurableSet
  have hEU : E ⊆ U \ {p} := fun _ hx => ⟨hDU hx.1.1,hx.1.2⟩
  have hsub : E ⊆ (frontier D ∪ {p})ᶜ := by
    rintro x ⟨⟨hx,hxp⟩,_⟩ (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf) hx
    · exact hxp he
  have hGc := (continuousOn_greenNewton_off_frontier hn p hD hDb hp).mono hsub
  have hG (x : Ambient n) (hx : x ∈ E) : greenNewton D p x ∈ Icc 0 (greenNewton U p x) :=
    ⟨greenNewton_nonneg_off_frontier hn p hD hDb hp x (hsub hx),
      greenNewton_le_of_domain_subset hn hD hU hDb hUb hDU hp x hx.1⟩
  refine ⟨K+2+A/T,?_⟩
  intro t ht ht₁ htT
  have h1 := green_regularized_energy_lower hn hD hU hDU hDb hUb hDc hF hp hψ hψ01
    hψp hψF hA hβ hr ht ht₁ hheight hP hQ hdec
  have h2 := greenLog_regularized_to_middle hn hU hUb (hDU hp) hE hEU hGc
    hψ.continuous.continuousOn hG (fun x _ => hψ01 x) ht htT hA hheight
  dsimp only at *
  linarith

/-- An explicit finite-error bound with log(1/t) yields the lower-limit
inequality in its epsilon/eventually form. -/
theorem eventually_ge_of_log_finite_error {a K T : ℝ} (hT : 0 < T)
    {energy : ℝ → ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 2*t < T →
      a * Real.log (1/t) - K ≤ energy t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, a-ε ≤ energy t / Real.log (1/t) := by
  intro ε hε
  have hlog : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min 1 (T/2) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min zero_lt_one (by positivity)))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall,
    (tendsto_atTop.mp hlog) (max 1 (K/ε))] with t ht hs hL
  have ht1 := hs.le.trans (min_le_left _ _)
  have htT : 2*t < T := by linarith [hs.trans_le (min_le_right _ _)]
  have hLp : 0 < Real.log (1/t) := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hK : K ≤ ε * Real.log (1/t) := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)
    simpa only [mul_comm] using hh
  rw [le_div_iff₀ hLp]
  have hh := h t ht ht1 htT
  linarith

end Codimension
