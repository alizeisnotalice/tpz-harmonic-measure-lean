module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

/-! The scalar thresholds in Theorems 1.1 and 1.2 of the paper. -/

namespace Codimension

/-- The smaller root of the all-dimensional threshold polynomial. -/
noncomputable def delta (n : ℕ) : ℝ :=
  (3 * (n : ℝ) + 1 - Real.sqrt (((n : ℝ) - 1) * (5 * n - 1))) /
    (2 * ((n : ℝ) + 3))

noncomputable def goldenDeficit : ℝ := (3 - Real.sqrt 5) / 2

noncomputable def threeDeficit : ℝ := 41 / 81

private def thresholdPoly (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 3) * x ^ 2 - (3 * (n : ℝ) + 1) * x + n

private theorem thresholdPoly_delta {n : ℕ} (hn : 3 ≤ n) : thresholdPoly n (delta n) = 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set disc : ℝ := ((n : ℝ) - 1) * (5 * n - 1) with hdisc
  have hs : Real.sqrt disc ^ 2 = disc :=
    Real.sq_sqrt (mul_nonneg (by linarith [hn']) (by linarith [hn']))
  have hd : (2 * ((n : ℝ) + 3)) ≠ 0 := by positivity
  unfold thresholdPoly delta
  rw [← hdisc]
  field_simp
  linear_combination hs

private theorem delta_le_vertex (n : ℕ) :
    2 * ((n : ℝ) + 3) * delta n ≤ 3 * (n : ℝ) + 1 := by
  have hd : (2 * ((n : ℝ) + 3)) ≠ 0 := by positivity
  unfold delta
  rw [mul_div_cancel₀ _ hd]
  linarith [Real.sqrt_nonneg (((n : ℝ) - 1) * (5 * n - 1))]

private theorem thresholdPoly_delta_sub {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    thresholdPoly n x =
      (x - delta n) * (((n : ℝ) + 3) * (x + delta n) - (3 * (n : ℝ) + 1)) := by
  calc
    thresholdPoly n x = thresholdPoly n x - thresholdPoly n (delta n) := by
      rw [thresholdPoly_delta hn, sub_zero]
    _ = _ := by unfold thresholdPoly; ring

theorem one_third_lt_goldenDeficit : 1 / 3 < goldenDeficit := by
  unfold goldenDeficit
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

theorem goldenDeficit_lt_half : goldenDeficit < 1 / 2 := by
  unfold goldenDeficit
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

theorem goldenDeficit_lt_delta {n : ℕ} (hn : 3 ≤ n) : goldenDeficit < delta n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hgold : goldenDeficit ^ 2 - 3 * goldenDeficit + 1 = 0 := by
    unfold goldenDeficit
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hpoly : 0 < thresholdPoly n goldenDeficit := by
    have hfactor : 0 < goldenDeficit * (3 * goldenDeficit - 1) :=
      mul_pos (by linarith [one_third_lt_goldenDeficit])
        (by linarith [one_third_lt_goldenDeficit])
    have heq : thresholdPoly n goldenDeficit = goldenDeficit * (3 * goldenDeficit - 1) := by
      unfold thresholdPoly
      linear_combination (n : ℝ) * hgold
    rwa [heq]
  by_contra! h
  have hg : 2 * ((n : ℝ) + 3) * goldenDeficit ≤ 3 * (n : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_left goldenDeficit_lt_half.le
      (show 0 ≤ 2 * ((n : ℝ) + 3) by positivity)
    linarith
  have hsum' : goldenDeficit + delta n ≤ 2 * goldenDeficit := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum' (show 0 ≤ (n : ℝ) + 3 by positivity)
  have hfactor : ((n : ℝ) + 3) * (goldenDeficit + delta n) - (3 * (n : ℝ) + 1) ≤ 0 := by
    nlinarith
  rw [thresholdPoly_delta_sub hn] at hpoly
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hfactor)) hpoly

theorem delta_lt_half {n : ℕ} (hn : 3 ≤ n) : delta n < 1 / 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! h
  have hsum : 1 / 2 + delta n ≤ 2 * delta n := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (n : ℝ) + 3 by positivity)
  have hfactor : ((n : ℝ) + 3) * (1 / 2 + delta n) - (3 * (n : ℝ) + 1) ≤ 0 := by
    nlinarith [delta_le_vertex n]
  have hpoly : 0 ≤ thresholdPoly n (1 / 2) := by
    rw [thresholdPoly_delta_sub hn]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) hfactor
  unfold thresholdPoly at hpoly
  nlinarith

theorem delta_lt_one {n : ℕ} (hn : 3 ≤ n) : delta n < 1 := by
  linarith [delta_lt_half hn]

theorem delta_pos {n : ℕ} (hn : 3 ≤ n) : 0 < delta n := by
  linarith [one_third_lt_goldenDeficit, goldenDeficit_lt_delta hn]

theorem delta_three : delta 3 = (5 - Real.sqrt 7) / 6 := by
  have hs : Real.sqrt 28 = 2 * Real.sqrt 7 := by
    calc
      Real.sqrt 28 = Real.sqrt (4 * 7) := by norm_num
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num]
  norm_num [delta]
  rw [hs]
  ring

theorem inv_sub_one_lt_delta {n : ℕ} (hn : 4 ≤ n) : 1 / ((n : ℝ) - 1) < delta n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : 1 / ((n : ℝ) - 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact hle.trans_lt (one_third_lt_goldenDeficit.trans (goldenDeficit_lt_delta (by omega)))

theorem threeDeficit_margin : threeDeficit - 1 / 2 = 1 / 162 := by norm_num [threeDeficit]

theorem threeDeficit_dimension : (3 : ℝ) - threeDeficit = 202 / 81 := by norm_num [threeDeficit]

/-- The fixed-source coefficient in the centered Gaussian Fisher bound (3.1). -/
noncomputable def fisherCoefficient (n : ℕ) (x : ℝ) : ℝ :=
  x / n + Real.sqrt (((n : ℝ) - 1) * (x - x ^ 2 / n) / n)

theorem fisherCoefficient_lt_one_sub {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : 0 < x) (hxd : x < delta n) : fisherCoefficient n x < 1 - x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hxhalf := hxd.trans (delta_lt_half hn)
  have hA : 0 < 1 - x - x / (n : ℝ) := by
    have hdiv : x / (n : ℝ) ≤ x := div_le_self hx.le (by linarith)
    linarith
  have hpoly : 0 < thresholdPoly n x := by
    rw [thresholdPoly_delta_sub hn]
    have hmul := mul_lt_mul_of_pos_left (show x + delta n < 2 * delta n by linarith)
      (show 0 < (n : ℝ) + 3 by positivity)
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hxd) (by nlinarith [delta_le_vertex n])
  have hdiff : (1 - x - x / (n : ℝ)) ^ 2 - ((n : ℝ) - 1) * (x - x ^ 2 / n) / n =
      thresholdPoly n x / n := by
    unfold thresholdPoly
    field_simp
    ring
  have hsquare : ((n : ℝ) - 1) * (x - x ^ 2 / n) / n < (1 - x - x / (n : ℝ)) ^ 2 := by
    linarith [div_pos hpoly hnpos]
  have hsqrt := (Real.sqrt_lt' hA).mpr hsquare
  unfold fisherCoefficient
  linarith

theorem spectralCoefficient_lt_one_sub {x : ℝ} (hx : x < threeDeficit) :
    40 / 41 * x < 1 - x := by
  unfold threeDeficit at hx
  linarith

end Codimension
