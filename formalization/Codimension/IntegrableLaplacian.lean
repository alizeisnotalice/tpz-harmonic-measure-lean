module

public import Codimension.CutoffLaplacian
public import Codimension.CompactDivergence
import Mathlib.Topology.Hom.ContinuousEvalConst
import Mathlib.Tactic

@[expose] public section

/-! Vanishing integral of the Laplacian under integrability at infinity. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Laplacian Topology

namespace Codimension

theorem continuous_laplacian_of_contDiff_two {n : ℕ} {f : Ambient n → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  exact continuous_finsetSum _ fun i _ =>
    hf.continuous_iteratedFDeriv'.eval_const (![b i, b i])

theorem norm_laplacian_le_dim_mul_norm_iteratedFDeriv {n : ℕ}
    (f : Ambient n → ℝ) (x : Ambient n) :
    ‖Δ f x‖ ≤ (n : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let D := iteratedFDeriv ℝ 2 f x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine (norm_sum_le _ _).trans ?_
  have hbound (i : Fin n) : ‖D ![b i, b i]‖ ≤ ‖D‖ := by
    simpa [Fin.prod_univ_two, b.orthonormal.norm_eq_one i] using
      D.le_opNorm (![b i, b i])
  exact (Finset.sum_le_sum (fun i _ => hbound i)).trans_eq (by simp [D, nsmul_eq_mul])

private theorem eventually_scaledCutoff_eq_one_nhds {n : ℕ} (x : Ambient n) :
    let φ : ContDiffBump (0 : Ambient n) := ⟨1, 2, by norm_num, by norm_num⟩
    ∀ᶠ k in atTop, scaledCutoff φ k =ᶠ[𝓝 x] fun _ => 1 := by
  intro φ
  obtain ⟨K, hK⟩ := exists_nat_gt (‖x‖ + 1)
  filter_upwards [eventually_ge_atTop K] with k hk
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (1 : ℝ) by norm_num)] with y hy
  have hyx : ‖y-x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hnorm : ‖y‖ ≤ ((k+1 : ℕ) : ℝ) := by
    have hyadd := norm_le_insert' y x
    have hcast : (K : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  apply φ.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  change (((k+1 : ℕ) : ℝ)⁻¹) * ‖y‖ ≤ 1
  rwa [inv_mul_le_iff₀ (by positivity), mul_one]

set_option maxHeartbeats 800000 in
/-- A C² scalar field whose value, gradient and Laplacian are integrable
has zero integrated Laplacian on Euclidean space. -/
theorem integral_laplacian_eq_zero_of_integrable {n : ℕ} {H : Ambient n → ℝ}
    (hH : ContDiff ℝ 2 H) (hval : Integrable H)
    (hgrad : Integrable (fun x => ‖fderiv ℝ H x‖)) (hLap : Integrable (Δ H)) :
    (∫ x, Δ H x) = 0 := by
  let φ : ContDiffBump (0 : Ambient n) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ := scaledCutoff φ
  let F (k : ℕ) (x : Ambient n) := Δ (fun y => χ k y * H y) x
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨C, hC, hcut⟩ := exists_bound_iteratedFDeriv_scaledCutoff (m := 2) φ
  have hcut' (i : ℕ) (hi : i ≤ 2) (k : ℕ) (x : Ambient n) :
      ‖iteratedFDeriv ℝ i (χ k) x‖ ≤ C := by
    have hk : 0 < ((k+1 : ℕ) : ℝ) := by positivity
    have hInv : abs (((k+1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      rw [abs_of_nonneg (by positivity), inv_le_one₀ hk]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    exact (hcut i hi k x).trans (mul_le_of_le_one_left hC
      (pow_le_one₀ (abs_nonneg _) hInv))
  have hD (k : ℕ) (x : Ambient n) : ‖fderiv ℝ (χ k) x‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one]
    exact hcut' 1 (by decide) k x
  have hΔ (k : ℕ) (x : Ambient n) : ‖Δ (χ k) x‖ ≤ (n : ℝ) * C :=
    (norm_laplacian_le_dim_mul_norm_iteratedFDeriv (χ k) x).trans
      (mul_le_mul_of_nonneg_left (hcut' 2 le_rfl k x) (Nat.cast_nonneg n))
  have hχ (k : ℕ) (x : Ambient n) : ‖χ k x‖ ≤ 1 := by
    change ‖φ ((((k + 1 : ℕ) : ℝ)⁻¹) • x)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
    exact φ.le_one
  have hC₂ (k : ℕ) : ContDiff ℝ 2 (fun y => χ k y * H y) :=
    (scaledCutoff_contDiff φ k).mul hH
  have hzero (k : ℕ) : (∫ x, F k x) = 0 :=
    integral_laplacian_eq_zero_of_hasCompactSupport _ (hC₂ k)
      (scaledCutoff_mul_hasCompactSupport φ k H)
  let M (x : Ambient n) : ℝ :=
    ‖Δ H x‖ + (n : ℝ) * C * ‖H x‖ + (2 * (n : ℝ) * C) * ‖fderiv ℝ H x‖
  have hM : Integrable M := (hLap.norm.add (hval.norm.const_mul _)).add (hgrad.const_mul _)
  have hdom (k : ℕ) (x : Ambient n) : ‖F k x‖ ≤ M x := by
    have hcross (i : Fin n) :
        ‖fderiv ℝ (χ k) x (b i) * fderiv ℝ H x (b i)‖ ≤
          C * ‖fderiv ℝ H x‖ := by
      have hb := b.orthonormal.norm_eq_one i
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) hC
      · exact ((fderiv ℝ (χ k) x).le_opNorm (b i)).trans (by rw [hb, mul_one]; exact hD k x)
      · simpa only [hb, mul_one] using (fderiv ℝ H x).le_opNorm (b i)
    have hs : ‖∑ i, fderiv ℝ (χ k) x (b i) * fderiv ℝ H x (b i)‖ ≤
        (n : ℝ) * (C * ‖fderiv ℝ H x‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hcross i).trans_eq
        (by simp [nsmul_eq_mul]))
    have hrule := laplacian_mul_l2 (χ k) H (x := x) (scaledCutoff_contDiff φ k) hH
    change F k x = χ k x * Δ H x + H x * Δ (χ k) x +
      2 * (∑ i, fderiv ℝ (χ k) x (b i) * fderiv ℝ H x (b i)) at hrule
    rw [hrule]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul, norm_mul]
      dsimp [M]
      calc
        _ ≤ (1 : ℝ) * ‖Δ H x‖ + ‖H x‖ * ((n : ℝ) * C) :=
          add_le_add (mul_le_mul_of_nonneg_right (hχ k x) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hΔ k x) (norm_nonneg _))
        _ = _ := by simp only [Real.norm_eq_abs]; ring
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans_eq (by ring)
  have hpoint (x : Ambient n) : Tendsto (fun k => F k x) atTop (𝓝 (Δ H x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_scaledCutoff_eq_one_nhds x] with k hk
    have hloc : (fun y => χ k y * H y) =ᶠ[𝓝 x] H := hk.mono fun y hy => by
      change χ k y = 1 at hy
      change χ k y * H y = H y
      rw [hy, one_mul]
    exact (laplacian_congr_nhds hloc).eq_of_nhds.symm
  have hlimit := tendsto_integral_of_dominated_convergence M
    (fun k => (continuous_laplacian_of_contDiff_two (hC₂ k)).aestronglyMeasurable)
    hM (fun k => ae_of_all _ (hdom k)) (ae_of_all _ hpoint)
  have hlimit₀ : Tendsto (fun k => ∫ x, F k x) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hlimit hlimit₀

end Codimension
