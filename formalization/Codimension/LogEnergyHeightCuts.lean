module

public import Codimension.GreenMollifiedEquation
public import Codimension.ConcreteLogGenerator
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped ENNReal Topology

namespace Codimension

/-- Square-gradient integral on any measurable subset of a bounded height
band of the actual Green function. The band includes height zero, so no
positivity or zero-level argument is needed. -/
theorem greenGradient_lintegral_le_of_heightBand {n : ℕ} (hn : 3 ≤ n)
    {U E : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) (hE : MeasurableSet E)
    (hEU : E ⊆ U \ {p}) {a b : ℝ} (ha : 0 ≤ a)
    (hheight : ∀ x ∈ E, greenNewton U p x ∈ Icc a b) :
    (∫⁻ x in E, ENNReal.ofReal (‖fderiv ℝ (greenNewton U p) x‖^2)) ≤
      ENNReal.ofReal (b-a) := by
  let w : ℝ → ℝ≥0∞ := (Icc a b).indicator 1
  have hw : Measurable w := measurable_const.indicator measurableSet_Icc
  have hflux := green_integrated_flux_borel hn hU hUb hp w hw
  dsimp only at hflux
  calc
    _ = ∫⁻ x in E, w (greenNewton U p x) *
        ENNReal.ofReal (‖fderiv ℝ (greenNewton U p) x‖^2) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hE] with x hx
      rw [show w (greenNewton U p x) = 1 from indicator_of_mem (hheight x hx) _,
        one_mul]
    _ ≤ ∫⁻ x in U \ {p}, w (greenNewton U p x) *
        ENNReal.ofReal (‖fderiv ℝ (greenNewton U p) x‖^2) := lintegral_mono_set hEU
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), w t := hflux
    _ ≤ ENNReal.ofReal (b-a) := by
      rw [show w = (Icc a b).indicator (fun _ => 1) from rfl,
        lintegral_indicator measurableSet_Icc, setLIntegral_one]
      calc
        volume.restrict (Ioi (0 : ℝ)) (Icc a b) ≤ volume (Icc a b) :=
          Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal (b-a) := Real.volume_Icc

/-- A general bounded multiple estimate on a height band. In particular,
the cutoff regularized energy at height at most 2t is uniformly bounded
by four when the multiplying Green function is dominated by the height. -/
theorem greenRegularizedEnergy_lowHeight_le_four {n : ℕ} (hn : 3 ≤ n)
    {U E : Set (Ambient n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : Ambient n} (hp : p ∈ U) (hE : MeasurableSet E)
    (hEU : E ⊆ U \ {p}) {t : ℝ} (ht : 0 < t)
    {G ψ : Ambient n → ℝ}
    (hG : ∀ x ∈ E, G x ≤ greenNewton U p x)
    (hψ : ∀ x ∈ E, ψ x ∈ Icc 0 1)
    (hheight : ∀ x ∈ E, greenNewton U p x ∈ Icc 0 (2*t)) :
    (∫⁻ x in E, ENNReal.ofReal
      (G x * ψ x * ‖fderiv ℝ (greenNewton U p) x‖^2 /
        (greenNewton U p x+t)^2)) ≤ 4 := by
  let u := greenNewton U p
  let k : ℝ≥0∞ := ENNReal.ofReal (2/t)
  have hpt (x : Ambient n) (hx : x ∈ E) :
      ENNReal.ofReal (G x * ψ x * ‖fderiv ℝ u x‖^2 / (u x+t)^2) ≤
        k * ENNReal.ofReal (‖fderiv ℝ u x‖^2) := by
    have hx0 : 0 ≤ u x := (hheight x hx).1
    have hx2 : u x ≤ 2*t := (hheight x hx).2
    have hpos : 0 < u x+t := by positivity
    have hprod : G x * ψ x ≤ 2*t := calc
      _ ≤ u x * ψ x := mul_le_mul_of_nonneg_right (hG x hx) (hψ x hx).1
      _ ≤ u x := mul_le_of_le_one_right hx0 (hψ x hx).2
      _ ≤ 2*t := hx2
    have hdiv : (G x * ψ x) / (u x+t)^2 ≤ 2/t := by
      apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
      apply hprod.trans
      have hsq : t^2 ≤ (u x+t)^2 := by nlinarith
      calc
        2*t = (2/t)*t^2 := by field_simp
        _ ≤ (2/t)*(u x+t)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [show k = ENNReal.ofReal (2/t) from rfl, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ((G x * ψ x) / (u x+t)^2) * ‖fderiv ℝ u x‖^2 := by ring
      _ ≤ (2/t) * ‖fderiv ℝ u x‖^2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have hgrad := greenGradient_lintegral_le_of_heightBand hn hU hUb hp hE hEU (a := 0)
    le_rfl hheight
  rw [sub_zero] at hgrad
  have hm : AEMeasurable (fun x => ENNReal.ofReal (‖fderiv ℝ u x‖^2)) (volume.restrict E) := by
    have hUp : IsOpen (U \ {p}) := hU.sdiff isClosed_singleton
    have hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (U \ {p}) := by
      apply (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb hp).mono
      rintro x ⟨hx,hp'⟩ (hf | he)
      · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) hx
      · exact hp' he
    have hc := ENNReal.continuous_ofReal.comp_continuousOn
      (((contDiffOn_infty_iff_fderiv_of_isOpen hUp).mp hu).2.continuousOn.norm.pow 2)
    exact (hc.mono hEU).aemeasurable hE
  calc
    _ ≤ ∫⁻ x in E, k * ENNReal.ofReal (‖fderiv ℝ u x‖^2) :=
      lintegral_mono_ae ((ae_restrict_mem hE).mono hpt)
    _ = k * ∫⁻ x in E, ENNReal.ofReal (‖fderiv ℝ u x‖^2) :=
      lintegral_const_mul'' _ hm
    _ ≤ k * ENNReal.ofReal (2*t) := mul_le_mul_right hgrad k
    _ = 4 := by
      dsimp only [k]
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : (2/t)*(2*t) = 4 := by field_simp; norm_num
      rw [this]
      norm_num

end Codimension
