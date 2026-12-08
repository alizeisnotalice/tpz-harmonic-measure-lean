module

public import Codimension.FixedSource
public import Codimension.CompactEntropyDerivative
public import Codimension.GaussianNormalization
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section

/-! Uniform Gaussian smoothing bounds from finite Frostman mass. -/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

theorem exists_global_frostman_constant {n : ℕ} {μ : Measure (Ambient n)}
    [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s) (hμ : IsFrostman s μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Ambient n, ∀ r > 0,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (K * r ^ s) := by
  obtain ⟨K₀, hK₀, hF⟩ := hμ
  let K := max K₀ (μ.real univ)
  have hK : 0 ≤ K := hK₀.trans (le_max_left _ _)
  refine ⟨K, hK, fun x r hr => ?_⟩
  by_cases hsmall : r ≤ 1
  · exact (hF x r hr hsmall).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le s)))
  · have hr₁ : 1 ≤ r ^ s := Real.one_le_rpow (le_of_not_ge hsmall) hs
    calc
      μ (Metric.ball x r) ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (μ.real univ) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans
        (le_mul_of_one_le_right hK hr₁))

private theorem summable_gaussian_shell_weights (s : ℝ) :
    Summable (fun k : ℕ => Real.exp (-(k : ℝ)^2 / 2) * ((k : ℝ)+1)^s) := by
  obtain ⟨N, hN⟩ := exists_nat_ge s
  have hbase := Real.summable_pow_mul_exp_neg_nat_mul N (r := 1/2) (by norm_num)
  have hshift := ((summable_nat_add_iff 1).2 hbase).mul_left (Real.exp (1/2))
  have hdom : Summable (fun k : ℕ => ((k : ℝ)+1)^N * Real.exp (-(k : ℝ)/2)) := by
    refine hshift.congr fun k => ?_
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ = ((k : ℝ)+1)^N * (Real.exp (1/2) * Real.exp (-(1/2) * ((k : ℝ)+1))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  refine hdom.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  rw [mul_comm (Real.exp (-(k : ℝ)^2 / 2))]
  have hpow : ((k : ℝ)+1)^s ≤ ((k : ℝ)+1)^N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hN
  have hpowk : (k : ℝ) ≤ (k : ℝ)^2 := by
    cases k with
    | zero => norm_num
    | succ k =>
      have hk : (1 : ℝ) ≤ (k.succ : ℕ) := by exact_mod_cast Nat.succ_pos k
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hk).trans_eq (by rw [pow_two])
  exact mul_le_mul hpow (Real.exp_monotone (by linarith only [hpowk]))
    (Real.exp_nonneg _) (by positivity)

set_option maxHeartbeats 700000 in
/-- A finite s-Frostman measure has a Gaussian density bounded by
a fixed constant times `v^((s-n)/2)` at every positive time. -/
theorem exists_gaussianConvolution_le_frostman_power {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {s : ℝ}
    (hs : 0 ≤ s) (hμ : IsFrostman s μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v > 0, ∀ x : Ambient n,
      gaussianConvolution μ v x ≤ C * v ^ ((s - (n : ℝ))/2) := by
  obtain ⟨K, hK, hball⟩ := exists_global_frostman_constant hs hμ
  let weight (k : ℕ) := Real.exp (-(k : ℝ)^2 / 2) * ((k : ℝ)+1)^s
  let A := ∑' k, weight k
  have hweight (k : ℕ) : 0 ≤ weight k := by dsimp [weight]; positivity
  have hsum : Summable weight := summable_gaussian_shell_weights s
  have hA : 0 ≤ A := tsum_nonneg hweight
  let C := (2 * Real.pi) ^ (-((n : ℝ) / 2)) * K * A
  refine ⟨C, by dsimp [C]; positivity, fun v hv x => ?_⟩
  let r := Real.sqrt v
  let P := (2 * Real.pi * v) ^ (-((n : ℝ)/2))
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hr2 : r^2 = v := Real.sq_sqrt hv.le
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let B (k : ℕ) := Metric.ball x (((k : ℝ)+1)*r)
  let W (k : ℕ) := ENNReal.ofReal (P * Real.exp (-(k : ℝ)^2 / 2))
  let L (k : ℕ) := (B k).indicator (fun _ : Ambient n => W k)
  have hB (k : ℕ) : MeasurableSet (B k) := Metric.isOpen_ball.measurableSet
  have hL (k : ℕ) : Measurable (L k) := measurable_const.indicator (hB k)
  have hcover (y : Ambient n) : ENNReal.ofReal (gaussianHeatKernel n v (x-y)) ≤
      ∑' k, L k y := by
    let a := ‖x-y‖ / r
    let k := ⌊a⌋₊
    have hka : (k : ℝ) ≤ a := Nat.floor_le (div_nonneg (norm_nonneg _) hr.le)
    have hak : a < (k : ℝ)+1 := Nat.lt_floor_add_one a
    have hy : y ∈ B k := by
      change dist y x < ((k : ℝ)+1)*r
      rw [dist_comm, dist_eq_norm]
      exact (div_lt_iff₀ hr).mp hak
    have ha2 : (k : ℝ)^2 ≤ ‖x-y‖^2 / v := by
      have H := (sq_le_sq₀ (Nat.cast_nonneg k) (div_nonneg (norm_nonneg _) hr.le)).mpr hka
      simpa only [a, div_pow, hr2] using H
    have hxEq : -(‖x-y‖ ^ 2 / 2) / v = -(‖x-y‖ ^ 2 / v) / 2 := by ring
    have hExp := Real.exp_monotone
      (show -(‖x-y‖ ^ 2 / 2) / v ≤ -(k : ℝ)^2 / 2 by rw [hxEq]; linarith only [ha2])
    have hKern : gaussianHeatKernel n v (x-y) ≤ P * Real.exp (-(k : ℝ)^2 / 2) :=
      mul_le_mul_of_nonneg_left hExp hP
    calc
      _ ≤ W k := ENNReal.ofReal_le_ofReal hKern
      _ = L k y := (Set.indicator_of_mem hy (fun _ : Ambient n => W k)).symm
      _ ≤ _ := le_tsum (fun j => L j y) k
  have hweightBound (k : ℕ) : (∫⁻ y, L k y ∂μ) ≤
      ENNReal.ofReal ((P * K * r ^ s) * weight k) := by
    change (∫⁻ y, (B k).indicator (fun _ : Ambient n => W k) y ∂μ) ≤ _
    rw [lintegral_indicator_const (hB k)]
    have hm := hball x (((k : ℝ)+1)*r) (by positivity)
    calc
      _ ≤ W k * ENNReal.ofReal (K * (((k : ℝ)+1)*r)^s) :=
        by gcongr
      _ = _ := by
        dsimp only [W, weight]
        rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hr.le]
        congr 1
        ring
  have hmass : ENNReal.ofReal (gaussianConvolution μ v x) ≤
      ENNReal.ofReal ((P * K * r ^ s) * A) := by
    have hnonneg : 0 ≤ᵐ[μ] fun y => gaussianHeatKernel n v (x-y) :=
      ae_of_all _ fun y => (gaussianHeatKernel_pos hv _).le
    rw [gaussianConvolution, ofReal_integral_eq_lintegral_ofReal
      (gaussianHeatKernel_translate_integrable μ hv x) hnonneg]
    calc
      _ ≤ ∫⁻ y, ∑' k, L k y ∂μ := lintegral_mono hcover
      _ = ∑' k, ∫⁻ y, L k y ∂μ := lintegral_tsum fun k => (hL k).aemeasurable
      _ ≤ ∑' k, ENNReal.ofReal ((P * K * r ^ s) * weight k) := tsum_le_tsum hweightBound
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left _),
          tsum_mul_left]
  have hfinal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (P * K * r ^ s) * A)).mp hmass
  apply hfinal.trans_eq
  have hrs : r ^ s = v ^ (s/2) := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le]
    congr 1
    ring
  rw [hrs]
  dsimp only [P, C]
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hv.le]
  calc
    _ = (2 * Real.pi) ^ (-((n : ℝ)/2)) * K * A *
        (v ^ (-((n : ℝ)/2)) * v ^ (s/2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hv]
      congr 2
      ring

/-- The heat entropy from a compact Frostman source obeys the
logarithmic upper bound used in the centered Fisher estimate. -/
theorem exists_integral_gaussianEntropy_le_frostman_log {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {s R : ℝ} (hs : 0 ≤ s) (hFrost : IsFrostman s μ) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ∃ M : ℝ, ∀ v > 0,
      (∫ x : Ambient n, gaussianConvolution μ v x *
        Real.log (gaussianConvolution μ v x)) ≤
        μ.real univ * (M + ((s - (n : ℝ))/2) * Real.log v) := by
  obtain ⟨C, hC, hbound⟩ := exists_gaussianConvolution_le_frostman_power μ hs hFrost
  have hC' : 0 < C := (gaussianConvolution_pos μ hμ one_pos (0 : Ambient n)).trans_le
    (by simpa only [Real.one_rpow, mul_one] using hbound 1 one_pos (0 : Ambient n))
  refine ⟨Real.log C, fun v hv => ?_⟩
  let ρ := gaussianConvolution μ v
  let M := Real.log C + ((s - (n : ℝ))/2) * Real.log v
  have hρpos := gaussianConvolution_pos μ hμ hv
  obtain ⟨⟨hρ, _, _⟩, hH, _⟩ :=
    gaussianEntropy_integrability_and_derivative_of_compactSource μ hμ hv hR hsupp
  have hM (x : Ambient n) : Real.log (ρ x) ≤ M := by
    have h := Real.log_le_log (hρpos x) (hbound v hv x)
    simpa only [M, Real.log_mul hC'.ne' (Real.rpow_pos_of_pos hv _).ne',
      Real.log_rpow hv] using h
  let t : NNReal := ⟨v, hv.le⟩
  have ht : t ≠ 0 := by
    intro h
    exact hv.ne' (congrArg NNReal.toReal h)
  have hmass : (∫ x, ρ x) = μ.real univ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x => (hρpos x).le))
      hρ.aestronglyMeasurable]
    change (∫⁻ x : Ambient n, ENNReal.ofReal (gaussianConvolution μ (t : ℝ) x)).toReal = _
    rw [lintegral_gaussianConvolution μ ht]
    rfl
  change (∫ x, ρ x * Real.log (ρ x)) ≤ μ.real univ * M
  calc
    _ ≤ ∫ x, ρ x * M :=
      integral_mono_ae hH (hρ.mul_const M)
        (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (hM x) (hρpos x).le)
    _ = _ := by rw [integral_mul_const, hmass]

end Codimension
