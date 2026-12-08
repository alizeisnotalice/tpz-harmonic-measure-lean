module
public import Codimension.ClockConcreteSourceComparison
public import Codimension.ClockSpectatorMass
import Mathlib.Tactic

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Codimension

/-- The two-scale mollified Green comparison (2.9) under its
fixed-source hypothesis. The sharper separation exponent β' is weakened
to β in the last scalar step. -/
theorem clock_mollified_green_comparison_two_scale {n : ℕ} (hn : 3 ≤ n)
    {D B K F : Set (Ambient n)} {p : Ambient n}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hp : p ∈ D) (hDc : Dᶜ.Nonempty)
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hK : IsCompact K)
    (hDU : D ⊆ connectedComponentIn (B \ K) p)
    (hF : IsCompact F) (hFn : F.Nonempty) (hFB : F ⊆ B) (hpF : p ∉ F)
    {s β β' C C' ρ ρ' b T Q : ℝ}
    (hβ : 1 < β) (hβ' : β < β') (hβ₂ : β < 2)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hb : 0 < b) (hT : 0 < T)
    (hdec : ∀ x ∈ D, Metric.infDist x K < ρ →
      greenNewton D p x ≤ C*(Metric.infDist x K)^β')
    (hbig : ∀ x ∈ connectedComponentIn (B \ K) p, Metric.infDist x F < ρ' →
      greenNewton (connectedComponentIn (B \ K) p) p x ≤ C'*(Metric.infDist x F)^β')
    (hSource : FixedSourceBound n s Q)
    (hFrost : IsFrostman s ((harmonicMeasure (connectedComponentIn (B \ K) p) p).restrict F)) :
    (β-1)*(harmonicMeasure D p).real F ≤
      Q*(harmonicMeasure (connectedComponentIn (B \ K) p) p).real F := by
  let U := connectedComponentIn (B \ K) p
  let μ := harmonicMeasure U p
  have hU : IsOpen U := (hB.sdiff hK.isClosed).connectedComponentIn
  letI : IsFiniteMeasure μ := ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt (by simp)⟩
  obtain ⟨J,hJ,houter⟩ := exists_clock_comparison_at_fixed_outer_scale hn
  have hlim := (tendsto_const_nhds (x := J)).mul (tendsto_clockSpectator_mass_zero μ hF.isClosed)
  have hz : Tendsto (fun h => J*μ.real (Metric.thickening h F \ F)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hlim
  obtain ⟨d,hd,hdsub⟩ := hF.exists_cthickening_subset_open hB hFB
  have hpdist := (hF.isClosed.notMem_iff_infDist_pos hFn).mp hpF
  let d₀ := min (min d (Metric.infDist p F)) (2*ρ')
  have hd₀ : 0 < d₀ := lt_min (lt_min hd hpdist) (by positivity)
  have hfirst : (1-1/β)*(harmonicMeasure D p).real F ≤ μ.real F*Q/β' := by
    apply le_of_le_add_every_pos
    intro ε hε
    have hdr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < d₀ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd₀)
    have huv := (hdr.and (hz.eventually (Iio_mem_nhds hε))).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))
    obtain ⟨r,⟨hrd,hεr⟩,hr⟩ := huv.exists
    have hr₀ : 0 < r := hr
    have hrB : r ≤ d := hrd.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hrp : r < Metric.infDist p F :=
      hrd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hrρ : r < 2*ρ' := hrd.trans_le (min_le_right _ _)
    let h := r/2
    have hh : 0 < h := by dsimp [h]; positivity
    have hrh : 2*h = r := by dsimp [h]; ring
    have hBall (z : Ambient n) (hzF : z ∈ F) : Metric.closedBall z (2*h) ⊆ B := by
      rw [hrh]
      exact ((hF.cthickening_eq_biUnion_closedBall hr₀.le).symm ▸
         (Set.subset_iUnion₂ (s := fun z _ => Metric.closedBall z r) z hzF)).trans
        ((Metric.cthickening_mono hrB F).trans hdsub)
    have he := houter hD hDb hp hDc hB hBb hK hDU hF hFn
      hh (by rwa [hrh]) hBall hβ hβ' hβ₂ hC hρ (by dsimp [h]; linarith)
      hb hT hdec hbig hSource hFrost
    dsimp only at he
    rw [hrh] at he
    exact he.trans (add_le_add_right hεr.le _)
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hQ : 0 ≤ μ.real F*Q := mul_nonneg ENNReal.toReal_nonneg hSource.1
  have hh : μ.real F*Q/β' ≤ (Q*μ.real F)/β := by
    rw [mul_comm Q]
    exact div_le_div_of_nonneg_left hQ hβ₀ hβ'.le
  exact beta_prefactor_comparison hβ₀ (by simpa only [one_div] using hfirst.trans hh)

end Codimension
