module

public import Codimension.BallHarmonicPositivity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public section

/-! A Poisson test gives positive mass to each open spherical cap. -/

open MeasureTheory Set Harmonic InnerProductSpace
open scoped ENNReal Topology

namespace Codimension

/-- A Poisson numerator with its singularity outside the observation ball. -/
noncomputable def ballPoissonTest {n : ℕ} (x y z : Ambient n) : ℝ :=
  (‖y - x‖ ^ 2 - ‖z - x‖ ^ 2) * ‖z - y‖ ^ (-(n : ℝ))

theorem contDiffOn_ballPoissonTest {n : ℕ} (x y : Ambient n) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ballPoissonTest x y) ({y}ᶜ) := by
  apply contDiffOn_infty.mpr
  intro k z hz
  have hsub : z - y ≠ 0 := sub_ne_zero.mpr hz
  have hnorm : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
  have hbase : ContDiffAt ℝ (k : ℕ∞)
      (fun u : Ambient n => ‖u - y‖) z :=
    (contDiffAt_norm ℝ hsub).comp z (by fun_prop)
  have hpow : ContDiffAt ℝ (k : ℕ∞)
      (fun u : Ambient n => ‖u - y‖ ^ (-(n : ℝ))) z := by
    have hp : ContDiffAt ℝ (k : ℕ∞) (fun a : ℝ => a ^ (-(n : ℝ))) ‖z - y‖ :=
      Real.contDiffAt_rpow_const (n := k) (p := (-(n : ℝ))) (Or.inl hnorm)
    simpa only [Function.comp_def] using hp.comp z hbase
  have hs : ContDiff ℝ (k : ℕ∞) (fun u : Ambient n => ‖u - x‖ ^ 2) := by
    have hsub : ContDiff ℝ (k : ℕ∞) (fun u : Ambient n => u - x) := by fun_prop
    simpa only [Function.comp_def] using (contDiff_norm_sq ℝ (n := (k : ℕ∞))).comp hsub
  exact (contDiffAt_const.sub hs.contDiffAt |>.mul hpow).contDiffWithinAt

/-- Positive spherical caps from the Poisson family. Only the harmonicity
of the explicit test remains an input. -/
theorem harmonicMeasure_ball_cap_pos_of_poisson {n : ℕ} (hn : 3 ≤ n)
    (hP : ∀ x y : Ambient n, HarmonicOnNhd (ballPoissonTest x y) ({y}ᶜ))
    {x y : Ambient n} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hy : y ∈ Metric.sphere x r) :
    0 < harmonicMeasure (Metric.ball x r) x (Metric.ball y ε) := by
  let C := (2 * r) ^ (2 - (n : ℝ))
  let A := (ε / 2) ^ (-(n : ℝ))
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hA : 0 < A := Real.rpow_pos_of_pos (half_pos hε) _
  let t := min (r / 2) (min (ε / 2) (C / (6 * r * A)))
  have ht : 0 < t := lt_min (half_pos hr)
    (lt_min (half_pos hε) (div_pos hC (by positivity)))
  have htr : t ≤ r / 2 := min_le_left _ _
  have htε : t ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htC : t ≤ C / (6 * r * A) := (min_le_right _ _).trans (min_le_right _ _)
  let b : Ambient n := x + (1 + t / r) • (y - x)
  have hyR : ‖y - x‖ = r := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hy
  have hbsub : b - x = (1 + t / r) • (y - x) := by simp [b]
  have hby : b - y = (t / r) • (y - x) := by
    dsimp [b]
    rw [add_smul, one_smul]
    abel
  have hq : ‖b - x‖ = r + t := by
    rw [hbsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hyR]
    field_simp [hr.ne']
  have hdist : dist b y = t := by
    rw [dist_eq_norm, hby, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hyR]
    field_simp [hr.ne']
  let R := r + t / 2
  have hrR : r < R := lt_add_of_pos_right _ (half_pos ht)
  have hRb : R < r + t := by dsimp [R]; linarith
  have hball : Metric.closedBall x R ⊆ ({b} : Set (Ambient n))ᶜ := by
    intro z hz hz'
    have hzb : z = b := hz'
    subst z
    have hle : ‖b - x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    exact (not_le_of_gt hRb) (hq ▸ hle)
  have hball' : Metric.ball x r ⊆ ({b} : Set (Ambient n))ᶜ :=
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hrR.le).trans hball)
  have hsep (z : Ambient n) (hz : z ∈ Metric.sphere x r) (hz' : z ∉ Metric.ball y ε) :
      ballPoissonTest x b z ≤ C / 2 := by
    have hzx : ‖z - x‖ = r := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hz
    have hzy : ε ≤ dist z y := le_of_not_gt hz'
    have htri := dist_triangle z b y
    have hzb : ε / 2 ≤ ‖z - b‖ := by
      rw [← dist_eq_norm]
      linarith
    have hpow : ‖z - b‖ ^ (-(n : ℝ)) ≤ A :=
      Real.rpow_le_rpow_of_nonpos (half_pos hε) hzb (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hnum₀ : 0 ≤ (r + t) ^ 2 - r ^ 2 := by nlinarith
    have hnum : (r + t) ^ 2 - r ^ 2 ≤ 3 * r * t := by nlinarith [mul_le_mul_of_nonneg_right htr ht.le]
    have hCt : t * (6 * r * A) ≤ C := (le_div_iff₀ (by positivity)).mp htC
    rw [ballPoissonTest, hq, hzx]
    calc
      _ ≤ ((r + t) ^ 2 - r ^ 2) * A := mul_le_mul_of_nonneg_left hpow hnum₀
      _ ≤ (3 * r * t) * A := mul_le_mul_of_nonneg_right hnum hA.le
      _ ≤ C / 2 := by nlinarith
  have hpos : C / 2 < ballPoissonTest x b x := by
    have hnorm : ‖x - b‖ = r + t := by rw [norm_sub_rev, hq]
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have htR : r + t ≤ 2 * r := by linarith
    have hle : C ≤ (r + t) ^ (2 - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (add_pos hr ht) htR (by linarith)
    apply (half_lt_self hC).trans_le
    rw [ballPoissonTest, hq, hnorm, sub_self, norm_zero, zero_pow (by decide), sub_zero,
      ← Real.rpow_two, ← Real.rpow_add (add_pos hr ht)]
    simpa only [sub_eq_add_neg] using hle
  exact harmonicMeasure_ball_pos_of_harmonic_test (show 0 < n by omega) hr hrR
    isOpen_compl_singleton hball (contDiffOn_ballPoissonTest x b) ((hP x b).mono hball')
    hsep hpos

theorem sphere_subset_ball_exit_support_of_poisson {n : ℕ} (hn : 3 ≤ n)
    (hP : ∀ x y : Ambient n, HarmonicOnNhd (ballPoissonTest x y) ({y}ᶜ))
    (x : Ambient n) {r : ℝ} (hr : 0 < r) :
    Metric.sphere x r ⊆ (harmonicMeasure (Metric.ball x r) x).support := by
  intro y hy
  apply (Metric.nhds_basis_ball.mem_measureSupport).mpr
  intro ε hε
  exact harmonicMeasure_ball_cap_pos_of_poisson hn hP hr hε hy

end Codimension
