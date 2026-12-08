module

public import Codimension.CoreBoundaryUpper
public import Codimension.GreenDomainMonotone
public import Codimension.LogHeightLaplacian
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped ENNReal Topology Laplacian

namespace Codimension

noncomputable def greenLogTest {n : ℕ} (D U : Set (Ambient n))
    (p : Ambient n) (ψ : Ambient n → ℝ) (t : ℝ) : Ambient n → ℝ :=
  D.indicator (fun x => ψ x * Real.log (greenNewton U p x + t))

theorem greenLogTest_has_exit_trace {n : ℕ} (hn : 3 ≤ n)
    {D U F : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hDU : D ⊆ U)
    (hDc : Dᶜ.Nonempty) {p : Ambient n} (hp : p ∈ D)
    {ψ : Ambient n → ℝ} (hψ : Continuous ψ) (hψF : EqOn ψ (fun _ => 1) F)
    {β C r t : ℝ} (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t)
    (hdec : ∀ x ∈ U, Metric.infDist x F < r →
      greenNewton U p x ≤ C * (Metric.infDist x F)^β) :
    ∀ᵐ path : Path (Ambient n) ∂euclideanWiener n p,
      exitTime D path ≠ ⊤ → exitPoint D path ∈ F →
      Tendsto (fun j : ℕ => greenLogTest D U p ψ t (exitPoint (innerCore D j) path))
        atTop (𝓝 (Real.log t)) := by
  filter_upwards [euclideanWiener_ae_start p] with path hstart
  intro hfin hF
  let y := fun j : ℕ => exitPoint (innerCore D j) path
  let z := exitPoint D path
  have hy : Tendsto y atTop (𝓝 z) := tendsto_innerCore_exitPoint D path hD hfin hDc
  have hnear : ∀ᶠ j : ℕ in atTop, y j ∈ D \ {p} := by
    filter_upwards [eventually_mem_innerCore hD hDc hp] with j hj
    have hVfin : exitTime (innerCore D j) path ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (exitTime_mono_domain (innerCore_subset D j) path)
    have hf : y j ∈ frontier (innerCore D j) :=
      exitPoint_mem_frontier (innerCore_isOpen D j) (by rwa [hstart]) hVfin
    exact ⟨innerCore_closure_subset D j (frontier_subset_closure hf),
      fun he => (disjoint_frontier_iff_isOpen.mpr (innerCore_isOpen D j)).le_bot
        ⟨hf, mem_singleton_iff.mp he |>.symm ▸ hj⟩⟩
  have hdist : Tendsto (fun j => Metric.infDist (y j) F) atTop (𝓝 0) := by
    have h := (Metric.continuous_infDist_pt (s := F)).continuousAt.tendsto.comp hy
    have hzF : z ∈ F := hF
    simpa only [Function.comp_def, Metric.infDist_zero_of_mem hzF] using h
  have hpow : Tendsto (fun j => C * (Metric.infDist (y j) F)^β) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 β (.inr hβ.le)).tendsto.comp hdist).const_mul C
    simpa only [Function.comp_def, Real.zero_rpow hβ.ne',mul_zero] using h
  have hUlim : Tendsto (fun j => greenNewton U p (y j)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hpow
    · filter_upwards [hnear] with j hj
      apply greenNewton_nonneg_off_frontier hn p hU hUb (hDU hp)
      rintro (hf | he)
      · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) (hDU hj.1)
      · exact hj.2 he
    · filter_upwards [hnear, hdist.eventually (Iio_mem_nhds hr)] with j hj hjr
      exact hdec (y j) (hDU hj.1) hjr
  have hψlim := hψ.continuousAt.tendsto.comp hy
  change Tendsto (fun j => ψ (y j)) atTop (𝓝 (ψ z)) at hψlim
  rw [hψF hF] at hψlim
  have hshift := hUlim.add (tendsto_const_nhds (x := t))
  rw [zero_add] at hshift
  have hlog := (Real.continuousAt_log ht.ne').tendsto.comp hshift
  have hmul := hψlim.mul hlog
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hnear] with j hj
  change ψ (y j) * Real.log (greenNewton U p (y j) + t) = greenLogTest D U p ψ t (y j)
  rw [greenLogTest,indicator_of_mem hj.1]

/-- Uniform bound needed for the cross term involving the cutoff Laplacian. -/
theorem height_mul_abs_log_shift_le {u A t : ℝ} (hu : 0 ≤ u) (huA : u ≤ A)
    (ht : 0 < t) (ht₁ : t ≤ 1) :
    u * |Real.log (u+t)| ≤ max 1 (A * Real.log (A+1)) := by
  have huv : 0 < u+t := by positivity
  by_cases h : u+t ≤ 1
  · rw [abs_of_nonpos (Real.log_nonpos huv.le h)]
    apply (le_max_left _ _).trans' _
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr huv)
    rw [Real.log_inv] at hi
    calc
      u * -Real.log (u+t) ≤ u * ((u+t)⁻¹ - 1) := mul_le_mul_of_nonneg_left hi hu
      _ ≤ u / (u+t) := by
        rw [div_eq_mul_inv]
        nlinarith
      _ ≤ 1 := (div_le_one huv).mpr (by linarith)
  · have hlog : 0 ≤ Real.log (u+t) := Real.log_nonneg (le_of_not_ge h)
    rw [abs_of_nonneg hlog]
    exact (mul_le_mul huA (Real.log_le_log huv (by linarith)) hlog (hu.trans huA)).trans
      (le_max_right _ _)

theorem greenLogTest_measurable {n : ℕ} {D U : Set (Ambient n)}
    (hD : IsOpen D) (hU : IsOpen U) (p : Ambient n)
    {ψ : Ambient n → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    Measurable (greenLogTest D U p ψ t) := by
  letI : IsFiniteMeasure (harmonicMeasure U p) :=
    ⟨(harmonicMeasure_apply_le_one U univ p hU).trans_lt ENNReal.one_lt_top⟩
  exact (hψ.measurable.mul (Real.measurable_log.comp ((measurable_greenNewton U p).add
    measurable_const))).indicator hD.measurableSet

/-- The cutoff isolates the singularity: the truncated log is smooth
through the pole after multiplication by a cutoff vanishing nearby. -/
theorem greenLogTest_contDiffOn {n : ℕ} (hn : 3 ≤ n) {D U : Set (Ambient n)}
    (hD : IsOpen D) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hDU : D ⊆ U) {p : Ambient n} (hp : p ∈ D)
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψp : ψ =ᶠ[𝓝 p] fun _ => 0) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (greenLogTest D U p ψ t) D := by
  intro x hx
  have heq : greenLogTest D U p ψ t =ᶠ[𝓝 x]
      fun z => ψ z * Real.log (greenNewton U p z + t) := by
    filter_upwards [hD.mem_nhds hx] with z hz
    exact indicator_of_mem hz _
  apply ContDiffAt.contDiffWithinAt
  by_cases hx' : x = p
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [heq,hψp] with z hz hzψ
    rw [hz,hzψ,zero_mul]
  · have hO : IsOpen ((frontier U ∪ {p})ᶜ) :=
      (isClosed_frontier.union isClosed_singleton).isOpen_compl
    have hmem : x ∈ (frontier U ∪ {p})ᶜ := by
      rintro (hf | he)
      · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hf) (hDU hx)
      · exact hx' he
    have hu := ((contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb (hDU hp))
      x hmem).contDiffAt (hO.mem_nhds hmem)
    have hpos := add_pos_of_nonneg_of_pos
      (greenNewton_nonneg_off_frontier hn p hU hUb (hDU hp) x hmem) ht
    exact (hψ.contDiffAt.mul ((hu.add contDiffAt_const).log hpos.ne')).congr_of_eventuallyEq heq

theorem greenLogTest_uniform_bounds {n : ℕ} {D U : Set (Ambient n)} {p : Ambient n}
    {ψ : Ambient n → ℝ} (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∀ x, ψ x ≤ 1)
    {A t : ℝ} (hA : 0 ≤ A) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hheight : ∀ x ∈ D, ψ x ≠ 0 → greenNewton U p x ∈ Icc 0 A) :
    let M := max 0 (Real.log (A+1))
    (∀ x, greenLogTest D U p ψ t x ≤ M) ∧
    (∀ x, ‖greenLogTest D U p ψ t x‖ ≤ M + |Real.log t|) := by
  let M := max 0 (Real.log (A+1))
  have hM : 0 ≤ M := le_max_left _ _
  have hb (x : Ambient n) : -|Real.log t| ≤ greenLogTest D U p ψ t x ∧
      greenLogTest D U p ψ t x ≤ M := by
    by_cases hx : x ∈ D
    · rw [greenLogTest,indicator_of_mem hx]
      by_cases hz : ψ x = 0
      · rw [hz,zero_mul]
        exact ⟨neg_nonpos.mpr (abs_nonneg _),hM⟩
      · obtain ⟨hu, huA⟩ := hheight x hx hz
        have hln_lo : -|Real.log t| ≤ Real.log (greenNewton U p x+t) :=
          (neg_abs_le _).trans (Real.log_le_log ht (by linarith))
        have hln_hi : Real.log (greenNewton U p x+t) ≤ M :=
          (Real.log_le_log (by positivity : 0 < greenNewton U p x+t)
            (by linarith : greenNewton U p x+t ≤ A+1)).trans (le_max_right _ _)
        constructor
        · calc
            -|Real.log t| ≤ ψ x * (-|Real.log t|) := by
              simpa using mul_le_mul_of_nonpos_right (hψ₁ x) (neg_nonpos.mpr (abs_nonneg (Real.log t)))
            _ ≤ ψ x * Real.log (greenNewton U p x+t) :=
              mul_le_mul_of_nonneg_left hln_lo (hψ₀ x)
        · calc
            ψ x * Real.log (greenNewton U p x+t) ≤ ψ x * M :=
              mul_le_mul_of_nonneg_left hln_hi (hψ₀ x)
            _ ≤ M := mul_le_of_le_one_left hM (hψ₁ x)
    · rw [greenLogTest,indicator_of_notMem hx]
      exact ⟨neg_nonpos.mpr (abs_nonneg _),hM⟩
  refine ⟨fun x => (hb x).2,fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hb x).1],by linarith [(hb x).2,abs_nonneg (Real.log t)]⟩

end Codimension
