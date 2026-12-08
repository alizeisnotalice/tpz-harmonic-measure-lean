module

public import Codimension.GreenStrictPositivity
public import Codimension.LaplacianProduct
public import Codimension.LaplacianTranslateReflect
public import Codimension.SmoothLocalization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

@[expose] public section

/-! The displaced Poisson test is harmonic away from its pole. -/

open Set Filter InnerProductSpace Harmonic MeasureTheory
open scoped Laplacian Topology

namespace Codimension

private theorem laplacian_normSq_all {n : ℕ} (z : Ambient n) :
    Δ (fun u : Ambient n => ‖u‖ ^ 2) z = 2 * (n : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let L : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := 2 • innerSL ℝ
  have heq : fderiv ℝ (fun u : Ambient n => ‖u‖ ^ 2) = L := by
    simpa [L] using (fderiv_norm_sq (F := Ambient n))
  have hsecond : fderiv ℝ (fderiv ℝ (fun u : Ambient n => ‖u‖ ^ 2)) z = L := by
    rw [heq, L.fderiv]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, hsecond, L, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, two_nsmul]
  change (∑ i, (inner ℝ (b i) (b i) + inner ℝ (b i) (b i))) = 2 * (n : ℝ)
  simp_rw [OrthonormalBasis.inner_eq_one]
  simp
  ring

private theorem contDiffOn_poissonRadial {n : ℕ} (y : Ambient n) (p : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : Ambient n => (‖u-y‖ ^ 2) ^ p) {y}ᶜ := by
  apply contDiffOn_infty.mpr
  intro k z hz
  have hsub : z - y ≠ 0 := sub_ne_zero.mpr hz
  have hrad : ContDiffAt ℝ (k : ℕ∞) (fun u : Ambient n => ‖u-y‖ ^ 2) z := by
    simpa only [Function.comp_def] using
      (contDiff_norm_sq ℝ (n := (k : ℕ∞))).contDiffAt.comp z
        (show ContDiffAt ℝ (k : ℕ∞) (fun u : Ambient n => u-y) z by fun_prop)
  have hpow : ContDiffAt ℝ (k : ℕ∞) (fun t : ℝ => t ^ p) (‖z-y‖ ^ 2) :=
    Real.contDiffAt_rpow_const (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hsub)))
  exact (hpow.comp z hrad).contDiffWithinAt

set_option maxHeartbeats 500000 in
private theorem laplacian_ballPoissonTest_eq_zero {n : ℕ} (x y z : Ambient n) (hz : z ≠ y) :
    Δ (ballPoissonTest x y) z = 0 := by
  let p : ℝ := -((n : ℝ) / 2)
  let A (u : Ambient n) : ℝ := ‖y-x‖ ^ 2 - ‖u-x‖ ^ 2
  let R (u : Ambient n) : ℝ := (‖u-y‖ ^ 2) ^ p
  let T : ℝ := (‖z-y‖ ^ 2) ^ (p-1)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hAz : ContDiff ℝ 2 A := by
    exact contDiff_const.sub ((contDiff_norm_sq ℝ).comp (by fun_prop))
  have hR := contDiffOn_poissonRadial y p
  let d := dist z y
  have hd : 0 < d := dist_pos.mpr hz
  have hball : Metric.closedBall z (d/2) ⊆ ({y} : Set (Ambient n))ᶜ := by
    intro u hu he
    have he' : u = y := he
    subst u
    have hle := Metric.mem_closedBall.mp hu
    rw [dist_comm] at hle
    change d ≤ d/2 at hle
    linarith
  obtain ⟨S, hS, _, hSR⟩ := exists_smooth_compact_eqOn_closedBall
    (show 0 < d/4 by positivity) (show d/4 < d/2 by linarith)
    isOpen_compl_singleton hball hR
  have hloc : S =ᶠ[𝓝 z] R := by
    filter_upwards [Metric.closedBall_mem_nhds z (show 0 < d/4 by positivity)] with u hu
    exact hSR hu
  have hRz := hloc.eq_of_nhds
  have hRΔ := (laplacian_congr_nhds hloc).eq_of_nhds
  have hRD : fderiv ℝ S z = fderiv ℝ R z := hloc.fderiv_eq
  have hAt (i : Fin n) : fderiv ℝ A z (b i) = -2 * inner ℝ (z-x) (b i) := by
    have hq (u : Ambient n) :
        DifferentiableAt ℝ (fun v : Ambient n => ‖v-x‖ ^ 2) u :=
      ((contDiff_norm_sq ℝ (n := 1)).comp (by fun_prop)).differentiable_one u
    change fderiv ℝ ((fun _ : Ambient n => ‖y-x‖ ^ 2) - fun u => ‖u-x‖ ^ 2) z (b i) = _
    rw [fderiv_sub (differentiableAt_const _) (hq z), fderiv_fun_const, Pi.zero_apply,
      zero_sub, fderiv_comp_sub (f := fun u : Ambient n => ‖u‖ ^ 2) x, fderiv_norm_sq_apply]
    simp [inner_sub_left, two_nsmul]
    ring
  have hAD : Δ A z = -2 * (n : ℝ) := by
    have hq : ContDiffAt ℝ 2 (fun u : Ambient n => ‖u-x‖ ^ 2) z :=
      ((contDiff_norm_sq ℝ (n := 2)).comp (by fun_prop)).contDiffAt
    change Δ ((fun _ : Ambient n => ‖y-x‖ ^ 2) - fun u => ‖u-x‖ ^ 2) z = _
    rw [contDiffAt_const.laplacian_sub hq, laplacian_const, Pi.zero_apply,
      laplacian_sub_const (fun u : Ambient n => ‖u‖ ^ 2) x z, laplacian_normSq_all]
    ring
  have hRt (i : Fin n) : fderiv ℝ R z (b i) = -(n : ℝ) * T * inner ℝ (b i) (z-y) := by
    change fderiv ℝ (fun u : Ambient n => (‖u-y‖ ^ 2) ^ p) z (b i) = _
    rw [fderiv_comp_sub (f := fun u : Ambient n => (‖u‖ ^ 2) ^ p) y,
      (hasFDerivAt_normSq_rpow (z-y) p (sub_ne_zero.mpr hz)).fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm (z-y) (b i)]
    dsimp only [p, T]
    ring
  have hRL : Δ R z = 2 * (n : ℝ) * T := by
    change Δ (fun u : Ambient n => (‖u-y‖ ^ 2) ^ p) z = _
    rw [laplacian_sub_const (fun u : Ambient n => (‖u‖ ^ 2) ^ p) y z,
      laplacian_normSq_rpow _ p (sub_ne_zero.mpr hz)]
    dsimp only [p, T]
    ring
  have hval : R z = ‖z-y‖ ^ 2 * T := by
    dsimp only [R, T]
    calc
      _ = (‖z-y‖ ^ 2) ^ ((1 : ℝ) + (p-1)) := by congr 1; ring
      _ = _ := by
        rw [Real.rpow_add (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) 2), Real.rpow_one]
  have hsum :
      (∑ i, fderiv ℝ A z (b i) * fderiv ℝ R z (b i)) =
        (2 * (n : ℝ) * T) * inner ℝ (z-x) (z-y) := by
    simp_rw [hAt, hRt]
    rw [← b.sum_inner_mul_inner (z-x) (z-y), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have he : ballPoissonTest x y = fun u => A u * R u := by
    funext u
    change A u * ‖u-y‖ ^ (-(n : ℝ)) = A u * (‖u-y‖ ^ 2) ^ p
    congr 1
    rw [← Real.rpow_natCast ‖u-y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [p]
    ring
  have hlocal : (fun u => A u * S u) =ᶠ[𝓝 z] ballPoissonTest x y := by
    rw [he]
    exact hloc.mono fun u hu => congrArg (A u * ·) hu
  rw [← (laplacian_congr_nhds hlocal).eq_of_nhds, laplacian_mul_l2 A S hAz
    (hS.of_le (by norm_num))]
  change A z * Δ S z + S z * Δ A z +
    2 * (∑ i, fderiv ℝ A z (b i) * fderiv ℝ S z (b i)) = 0
  rw [hRz, hRΔ, hRD, hAD, hRL, hsum, hval]
  have hid : A z - ‖z-y‖ ^ 2 + 2 * inner ℝ (z-x) (z-y) = 0 := by
    have hv : (z-x) - (z-y) = y-x := by abel
    have h := norm_sub_sq_real (z-x) (z-y)
    rw [hv] at h
    dsimp [A]
    linarith only [h]
  linear_combination (2 * (n : ℝ) * T) * hid

theorem harmonicOnNhd_ballPoissonTest {n : ℕ} (x y : Ambient n) :
    HarmonicOnNhd (ballPoissonTest x y) {y}ᶜ := by
  intro z hz
  have hU : IsOpen ({y} : Set (Ambient n))ᶜ := isOpen_compl_singleton
  refine ⟨((contDiffOn_infty.mp (contDiffOn_ballPoissonTest x y)) 2 z hz).contDiffAt
    (hU.mem_nhds hz), ?_⟩
  filter_upwards [hU.mem_nhds hz] with u hu
  exact laplacian_ballPoissonTest_eq_zero x y u hu

theorem sphere_subset_ball_exit_support {n : ℕ} (hn : 3 ≤ n)
    (x : Ambient n) {r : ℝ} (hr : 0 < r) :
    Metric.sphere x r ⊆ (harmonicMeasure (Metric.ball x r) x).support :=
  sphere_subset_ball_exit_support_of_poisson hn harmonicOnNhd_ballPoissonTest x hr

/-- Strict positivity of the paper's Green representative throughout the
punctured connected domain. -/
theorem greenNewton_pos_interior {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hconn : IsPreconnected D) {p x : Ambient n} (hp : p ∈ D) (hx : x ∈ D) (hxne : x ≠ p) :
    0 < greenNewton D p x :=
  greenNewton_pos_interior_of_sphere_support hn
    (fun z _ hr => sphere_subset_ball_exit_support hn z hr) hD hb hconn hp hx hxne

end Codimension
