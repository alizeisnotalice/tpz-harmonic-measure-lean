module
public import Codimension.ClockMainBridge
public import Codimension.ClockObservedLimit
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal

namespace Codimension

theorem eventually_clock_main_curvature_bound {n : ℕ} {s C c α : ℝ}
    (h : FixedSourceBound n s C) (σ : Measure (Ambient n)) [IsFiniteMeasure σ]
    (hσ : IsCompact σ.support) (hF : IsFrostman s σ)
    {W : Set (Ambient n)} (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (A : ℝ → Set (Ambient n)) (e : ℝ → Ambient n → Ambient n)
    (hA : ∀ t, MeasurableSet (A t) ∧ A t ⊆ W)
    (he : ∀ t, Measurable (e t)) (he₁ : ∀ t x, ‖e t x‖ = 1)
    (hc : 0 < c) (hα : 0 < α)
    (hSep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ A t, ∀ y ∈ σ.support, c*t^α ≤ dist x y)
    (hi : ∀ᶠ t : ℝ in 𝓝[>] 0, IntegrableOn (fun x => max 0 (-(fderiv ℝ
      (fderiv ℝ (newtonPotential σ)) x (e t x) (e t x)))) (A t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ x in A t,max 0 (-(fderiv ℝ (fderiv ℝ (newtonPotential σ)) x (e t x) (e t x)))) /
        Real.log (1/t) ≤ σ.real univ*C*α+ε := by
  classical
  let tOf := fun r : ℝ => (r/c)^(1/α)
  let u := fun t : ℝ => c*t^α
  let good := fun r : ℝ => ∀ x ∈ A (tOf r), ∀ y ∈ σ.support, r ≤ dist x y
  let E := fun r => if good r then A (tOf r) else ∅
  let e' := fun r => e (tOf r)
  have hE (r : ℝ) (_ : r ∈ Ioo (0:ℝ) 1) :
      MeasurableSet (E r) ∧ E r ⊆ W ∧ (∀ x ∈ E r, ∀ y ∈ σ.support, r ≤ dist x y) ∧
      Measurable (fun x : E r => e' r x) ∧ ∀ x ∈ E r, ‖e' r x‖ = 1 := by
    have hm : Measurable (fun x : E r => e' r x) := (he (tOf r)).comp measurable_subtype_coe
    refine ⟨?_,?_,?_,hm,fun x _ => he₁ _ x⟩
    · by_cases hr : good r
      · simpa only [E,ite_eq_left hr] using (hA (tOf r)).1
      · simp [E,hr]
    · by_cases hr : good r
      · simpa only [E,ite_eq_left hr] using (hA (tOf r)).2
      · simp [E,hr]
    · by_cases hr : good r
      · simpa only [E,ite_eq_left hr] using hr
      · simp [E,hr]
  let η := ε/(2*(1+α))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηα : η*α < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(1+α))).mpr (by nlinarith)
  have hu := tendsto_clock_separation_power hc hα
  have hFixed := hu.eventually (eventually_fixedSource_curvature_le h σ hσ hF hW hWb E e' hE hη)
  let b := σ.real univ*C+η
  have hb : 0 ≤ b := add_nonneg (mul_nonneg ENNReal.toReal_nonneg h.1) hη.le
  have htR := (tendsto_const_nhds (x := b)).mul (tendsto_clock_log_separation_ratio hc (α := α))
  have hR := htR.eventually (Iio_mem_nhds (show b*α < σ.real univ*C*α+ε by dsimp [b]; linarith))
  have hu₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, u t < 1 :=
    (hu.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
  have htlog : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/t) := by
    have ht : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
      simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    exact tendsto_atTop.mp ht 1
  filter_upwards [hFixed,hR,hu₁,htlog,hSep,hi,self_mem_nhdsWithin (s := Ioi (0:ℝ))]
    with t hfix hrat hu' hl hs hint ht
  have ht₀ : 0 < t := ht
  have htOf : tOf (u t) = t := clock_separation_power_leftInverse ht₀ hc hα
  have hg : good (u t) := by simpa only [good,htOf] using hs
  have hEt : E (u t) = A t := by simp only [E,ite_eq_left hg,htOf]
  have heT : e' (u t) = e t := congrArg e htOf
  change normalizedCurvature σ (E (u t)) (e' (u t)) (u t) < ENNReal.ofReal b at hfix
  rw [hEt,heT] at hfix
  have hu0 : 0 < u t := mul_pos hc (Real.rpow_pos_of_pos ht₀ _)
  have hi' := clock_main_integral_le_of_normalized σ (A t) (e t) hu0 hu' hb hint hfix.le
  have hh := div_le_div_of_nonneg_right hi' (zero_lt_one.trans_le hl).le
  rw [mul_div_assoc] at hh
  exact hh.trans hrat.le

end Codimension
