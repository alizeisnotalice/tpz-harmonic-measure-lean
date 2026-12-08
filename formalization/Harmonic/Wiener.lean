module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Wiener measure on real continuous path space

First take the projective extension of the finite-dimensional Brownian laws. The fourth moment of
the increments then controls the dyadic approximations on each bounded time interval. A continuous
modification of the coordinate process pushes the projective measure forward to continuous paths.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Set Filter
open scoped ENNReal NNReal Topology

public section

namespace Harmonic

noncomputable section

/-- The projective Brownian law, before passing to continuous paths. -/
def brownianCoordinateLaw : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure brownianCoordinateLaw :=
  isProbabilityMeasure_projectiveLimit _

theorem isPreBrownianReal_brownianCoordinate :
    IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) brownianCoordinateLaw where
  hasLaw I :=
    ⟨I.measurable_restrict.aemeasurable,
      isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

private def fourthMoment : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 1

private lemma fourthMoment_ne_top : fourthMoment ≠ ∞ := by
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (f := id) (μ := gaussianReal 0 1) (p := (4 : ℝ≥0∞))
    (by norm_num) (by simp) (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
  simpa [fourthMoment, ENNReal.rpow_natCast] using h.ne

private lemma fourthMoment_gaussian (v : ℝ≥0) :
    (∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 v) = fourthMoment * (v : ℝ≥0∞) ^ 2 := by
  have hvar : (⟨(√(v : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = v := by
    apply Subtype.ext
    simp [Real.sq_sqrt v.coe_nonneg]
  have hmap : (gaussianReal 0 1).map ((√(v : ℝ)) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    exact congrArg (gaussianReal 0) hvar
  rw [← hmap, lintegral_map (by fun_prop) (by fun_prop)]
  have hnorm : ‖√(v : ℝ)‖ₑ ^ (4 : ℕ) = (v : ℝ≥0∞) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    congr 1
    rw [← eNorm_pow, Real.sq_sqrt v.coe_nonneg]
    simp
  simp only [eNorm_mul, mul_pow, hnorm]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm]
  rfl

private lemma fourthMoment_brownian_increment (s t : ℝ≥0) :
    (∫⁻ ω, edist (ω s) (ω t) ^ (4 : ℕ) ∂brownianCoordinateLaw) =
      fourthMoment * (edist s t) ^ 2 := by
  have h := isPreBrownianReal_brownianCoordinate.hasLaw_sub s t
  rw [show edist s t = (nndist (s : ℝ) (t : ℝ) : ℝ≥0∞) from rfl,
    ← fourthMoment_gaussian (nndist (s : ℝ) (t : ℝ))]
  simpa [eDist_eq_eNorm_sub, Pi.sub_apply] using
    (h.lintegral_comp (f := fun x => ‖x‖ₑ ^ (4 : ℕ))
      (Measurable.aemeasurable (by fun_prop)))

private def gridSize (n : ℕ) : ℕ := 64 ^ n

private lemma gridSize_pos (n : ℕ) : 0 < gridSize n := by
  simp [gridSize]

private lemma gridSize_succ (n : ℕ) : gridSize (n + 1) = gridSize n * 64 :=
  pow_succ _ _

private def grid (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (gridSize n : ℝ≥0)

private def mesh (n : ℕ) : ℝ≥0 := 1 / (gridSize n : ℝ≥0)

private def cutoff (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n

private lemma cutoff_pos (n : ℕ) : 0 < cutoff n :=
  pow_pos (by norm_num [div_pos]) _

private lemma tendsto_cutoff :
    Tendsto (fun n => (cutoff n : ℝ)) atTop (𝓝 0) := by
  simpa [cutoff] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)

private lemma increment_tail (n : ℕ) {s t : ℝ≥0}
    (hst : dist s t ≤ mesh n) :
    brownianCoordinateLaw {ω | (cutoff n : ℝ) < dist (ω s) (ω t)} ≤
      fourthMoment * (1 / 256 : ℝ≥0∞) ^ n := by
  have hcut : (cutoff n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (cutoff_pos n).ne'
  apply (measure_mono (t := {ω | (cutoff n : ℝ≥0∞) ^ (4 : ℕ) ≤
    edist (ω s) (ω t) ^ (4 : ℕ)}) ?_).trans
  swap
  · intro ω hω
    change (cutoff n : ℝ) < dist (ω s) (ω t) at hω
    change (cutoff n : ℝ≥0∞) ^ (4 : ℕ) ≤ edist (ω s) (ω t) ^ (4 : ℕ)
    apply pow_le_pow_left' _ _
    rw [edist_nndist]
    exact_mod_cast hω.le
  have hB : Measurable (fun ω : ℝ≥0 → ℝ => edist (ω s) (ω t) ^ (4 : ℕ)) := by
    fun_prop
  refine (meas_ge_le_lintegral_div hB.aemeasurable (pow_ne_zero _ hcut) (by simp)).trans ?_
  rw [fourthMoment_brownian_increment]
  have hed : edist s t ≤ (mesh n : ℝ≥0∞) := by
    rw [edist_nndist]
    exact_mod_cast hst
  apply (ENNReal.div_le_div_right (show fourthMoment * edist s t ^ 2 ≤
    fourthMoment * (mesh n : ℝ≥0∞) ^ 2 by gcongr) _).trans
  have hmesh : mesh n = (1 / 64 : ℝ≥0) ^ n := by
    simp [mesh, gridSize]
  have hNN : (mesh n) ^ 2 / (cutoff n) ^ (4 : ℕ) = (1 / 256 : ℝ≥0) ^ n := by
    simp only [hmesh, cutoff, ← pow_mul, mul_comm n 2, mul_comm n 4]
    rw [pow_mul (1 / 64 : ℝ≥0) 2 n, pow_mul (1 / 2 : ℝ≥0) 4 n, ← div_pow]
    congr 1
    apply NNReal.coe_injective
    push_cast
    norm_num
  have hpow : (mesh n : ℝ≥0∞) ^ 2 / (cutoff n : ℝ≥0∞) ^ (4 : ℕ) =
      (1 / 256 : ℝ≥0∞) ^ n := by
    simpa only [ENNReal.coe_div (pow_ne_zero _ (cutoff_pos n).ne'),
      ENNReal.coe_div (by norm_num : (256 : ℝ≥0) ≠ 0), ENNReal.coe_pow,
      ENNReal.coe_one, ENNReal.coe_ofNat] using congrArg ENNReal.ofNNReal hNN
  apply le_of_eq
  rw [ENNReal.div_eq_inv_mul] at hpow ⊢
  rw [← hpow, mul_left_comm]

private lemma eventually_small_for_finite_family
    (K : ℕ) (s t : ℕ → ℕ → ℝ≥0)
    (h : ∀ n i, dist (s n i) (t n i) ≤ mesh n) :
    ∀ᵐ ω ∂brownianCoordinateLaw, ∀ᶠ n in atTop,
      ∀ i < K * gridSize (n + 1), dist (ω (s n i)) (ω (t n i)) ≤ cutoff n := by
  let bad (n : ℕ) := ⋃ i : Fin (K * gridSize (n + 1)),
    {ω : ℝ≥0 → ℝ | (cutoff n : ℝ) < dist (ω (s n i)) (ω (t n i))}
  have hbad (n : ℕ) : brownianCoordinateLaw (bad n) ≤
      (K : ℝ≥0∞) * 64 * fourthMoment * (1 / 4 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ∑' i : Fin (K * gridSize (n + 1)), brownianCoordinateLaw
          {ω | (cutoff n : ℝ) < dist (ω (s n i)) (ω (t n i))} := measure_iUnion_le _
      _ ≤ ∑' _ : Fin (K * gridSize (n + 1)), fourthMoment * (1 / 256 : ℝ≥0∞) ^ n :=
        tsum_le_tsum (fun i => increment_tail n (h n i))
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [gridSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have hnum : (64 : ℝ≥0∞) * (1 / 256 : ℝ≥0∞) = 1 / 4 := by
          have hNN : (64 : ℝ≥0) * (1 / 256 : ℝ≥0) = 1 / 4 := by
            apply NNReal.coe_injective
            push_cast
            norm_num
          simpa only [ENNReal.coe_mul, ENNReal.coe_one, ENNReal.coe_ofNat,
            ENNReal.coe_div (by norm_num : (256 : ℝ≥0) ≠ 0),
            ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)] using congrArg ENNReal.ofNNReal hNN
        rw [← hnum]
        rw [mul_pow (64 : ℝ≥0∞) (1 / 256 : ℝ≥0∞)]
        ring
  have hsum : (∑' n, brownianCoordinateLaw (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbad)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp) |>
      fun h => ENNReal.mul_ne_top h fourthMoment_ne_top)
      (tsum_geometric_lt_top.mpr (by norm_num)).ne
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn i hi
  exact le_of_not_gt (fun he => hn <| mem_iUnion.2 ⟨⟨i, hi⟩, he⟩)

private def gridIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊(t : ℝ) * (gridSize n : ℝ)⌋₊

private def floorTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  grid n (gridIndex n t)

private lemma gridSize_cast_pos (n : ℕ) : (0 : ℝ) < (gridSize n : ℝ) := by
  exact_mod_cast gridSize_pos n

private lemma mesh_pos (n : ℕ) : (0 : ℝ) < mesh n := by
  change (0 : ℝ) < ↑(1 / (gridSize n : ℝ≥0))
  push_cast
  exact div_pos zero_lt_one (gridSize_cast_pos n)

private lemma coe_grid (n i : ℕ) :
    (grid n i : ℝ) = (i : ℝ) / (gridSize n : ℝ) := by
  simp [grid]

private lemma coe_mesh (n : ℕ) :
    (mesh n : ℝ) = 1 / (gridSize n : ℝ) := by
  simp [mesh]

private lemma floorTime_le (n : ℕ) (t : ℝ≥0) : (floorTime n t : ℝ) ≤ t := by
  rw [floorTime, coe_grid, div_le_iff₀ (gridSize_cast_pos n)]
  unfold gridIndex
  exact Nat.floor_le (by positivity)

private lemma sub_floorTime_lt (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - floorTime n t < mesh n := by
  rw [floorTime, coe_grid, coe_mesh, sub_lt_iff_lt_add, ← add_div,
    lt_div_iff₀ (gridSize_cast_pos n)]
  simpa [gridIndex, add_comm] using Nat.lt_floor_add_one ((t : ℝ) * (gridSize n : ℝ))

private lemma dist_floorTime_le (n : ℕ) (t : ℝ≥0) :
    dist (floorTime n t) t ≤ mesh n := by
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (floorTime_le n t)), neg_sub]
  exact (sub_floorTime_lt n t).le

private lemma gridIndex_succ (n : ℕ) (t : ℝ≥0) :
    gridIndex (n + 1) t / 64 = gridIndex n t := by
  rw [gridIndex, ← Nat.floor_div_natCast, gridIndex]
  congr 1
  rw [gridSize_succ, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_div_cancel_right₀ _ (by norm_num)]

private lemma gridIndex_grid_succ (n i : ℕ) :
    gridIndex n (grid (n + 1) i) = i / 64 := by
  rw [gridIndex, coe_grid, gridSize_succ, Nat.cast_mul, Nat.cast_ofNat]
  have h : (i : ℝ) / ((gridSize n : ℝ) * 64) * (gridSize n : ℝ) = (i : ℝ) / 64 := by
    field_simp [(gridSize_cast_pos n).ne']
  rw [h]
  exact Nat.floor_div_eq_div i 64

private lemma dist_grid_succ_grid (n i : ℕ) :
    dist (grid (n + 1) i) (grid n (i / 64)) ≤ mesh n := by
  rw [← gridIndex_grid_succ]
  rw [dist_comm]
  exact dist_floorTime_le _ _

private lemma dist_grid_grid_succ (n i : ℕ) :
    dist (grid n i) (grid n (i + 1)) ≤ mesh n := by
  rw [NNReal.dist_eq, coe_grid, coe_grid, ← sub_div, Nat.cast_add, Nat.cast_one, coe_mesh]
  rw [show (i : ℝ) - (↑i + 1) = -1 by ring, neg_div, abs_neg, abs_of_pos (div_pos zero_lt_one (gridSize_cast_pos n))]

private lemma gridIndex_lt (n : ℕ) {t : ℝ≥0} {K : ℕ} (ht : (t : ℝ) < K) :
    gridIndex n t < K * gridSize n := by
  rw [gridIndex, Nat.floor_lt (by positivity), Nat.cast_mul]
  exact mul_lt_mul_of_pos_right ht (gridSize_cast_pos n)

private lemma gridIndex_same_or_succ {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hclose : dist s t < mesh n) :
    gridIndex n t = gridIndex n s ∨ gridIndex n t = gridIndex n s + 1 := by
  have hle : gridIndex n s ≤ gridIndex n t := by
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) (by positivity))
  have hreal : (t : ℝ) * (gridSize n : ℝ) < (s : ℝ) * (gridSize n : ℝ) + 1 := by
    rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)),
      coe_mesh, lt_div_iff₀ (gridSize_cast_pos n), sub_mul] at hclose
    linarith
  have hupper : gridIndex n t ≤ gridIndex n s + 1 := by
    unfold gridIndex
    rw [← Nat.floor_add_one (by positivity)]
    exact Nat.floor_mono hreal.le
  omega

/-- Coarse-to-fine and adjacent differences are small at all sufficiently fine grids on each
bounded time interval. -/
private def GoodPath (ω : ℝ≥0 → ℝ) : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ i < K * gridSize (n + 1),
    dist (ω (grid (n + 1) i)) (ω (grid n (i / 64))) ≤ cutoff n ∧
    dist (ω (grid n i)) (ω (grid n (i + 1))) ≤ cutoff n

private lemma ae_goodPath : ∀ᵐ ω ∂brownianCoordinateLaw, GoodPath ω := by
  apply ae_all_iff.2
  intro K
  filter_upwards [eventually_small_for_finite_family K
      (fun n i => grid (n + 1) i) (fun n i => grid n (i / 64)) dist_grid_succ_grid,
    eventually_small_for_finite_family K grid (fun n i => grid n (i + 1))
      dist_grid_grid_succ] with ω hfine hadjacent
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfine.and hadjacent)
  exact ⟨N, fun n hn i hi => ⟨(hN n hn).1 i hi, (hN n hn).2 i hi⟩⟩

private lemma measurableSet_goodPath : MeasurableSet {ω | GoodPath ω} := by
  simp only [GoodPath, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter (fun K => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_)
  change MeasurableSet ({ω : ℝ≥0 → ℝ |
    dist (ω (grid (n + 1) i)) (ω (grid n (i / 64))) ≤ (cutoff n : ℝ)} ∩
    {ω : ℝ≥0 → ℝ | dist (ω (grid n i)) (ω (grid n (i + 1))) ≤ (cutoff n : ℝ)})
  apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) measurable_const

private def approximate (ω : ℝ≥0 → ℝ) (t : ℝ≥0) (n : ℕ) : ℝ :=
  ω (floorTime n t)

private lemma approximate_succ_bound {ω : ℝ≥0 → ℝ} {K N : ℕ}
    (h : ∀ n ≥ N, ∀ i < K * gridSize (n + 1),
      dist (ω (grid (n + 1) i)) (ω (grid n (i / 64))) ≤ cutoff n ∧
      dist (ω (grid n i)) (ω (grid n (i + 1))) ≤ cutoff n)
    {t : ℝ≥0} (ht : (t : ℝ) < K) {n : ℕ} (hn : N ≤ n) :
    dist (approximate ω t n) (approximate ω t (n + 1)) ≤ cutoff n := by
  have hi := (h n hn (gridIndex (n + 1) t) (gridIndex_lt _ ht)).1
  rw [gridIndex_succ] at hi
  rw [dist_comm]
  exact hi

private lemma cauchy_approximate {ω : ℝ≥0 → ℝ} (h : GoodPath ω) (t : ℝ≥0) :
    CauchySeq (approximate ω t) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨N, hN⟩ := h K
  have hc : CauchySeq (fun n => approximate ω t (n + N)) := by
    apply cauchySeq_of_le_geometric (r := 1 / 2) (C := (cutoff N : ℝ)) (by norm_num)
    intro n
    have hn : N ≤ n + N := Nat.le_add_left N n
    simpa [cutoff, pow_add, mul_comm, Nat.add_right_comm] using approximate_succ_bound hN hK hn
  exact ((tendsto_add_atTop_iff_nat (f := approximate ω t) N).1 hc.tendsto_limUnder).cauchySeq

private def pathLimit (ω : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (approximate ω t)

private lemma tendsto_pathLimit {ω : ℝ≥0 → ℝ} (h : GoodPath ω) (t : ℝ≥0) :
    Tendsto (approximate ω t) atTop (𝓝 (pathLimit ω t)) :=
  (cauchy_approximate h t).tendsto_limUnder

private lemma approximation_error {ω : ℝ≥0 → ℝ} (h : GoodPath ω) {K N : ℕ}
    (hN : ∀ n ≥ N, ∀ i < K * gridSize (n + 1),
      dist (ω (grid (n + 1) i)) (ω (grid n (i / 64))) ≤ cutoff n ∧
      dist (ω (grid n i)) (ω (grid n (i + 1))) ≤ cutoff n)
    {t : ℝ≥0} (ht : (t : ℝ) < K) {n : ℕ} (hn : N ≤ n) :
    dist (approximate ω t n) (pathLimit ω t) ≤ 2 * cutoff n := by
  have hstep (j : ℕ) : dist (approximate ω t (j + n)) (approximate ω t (j + 1 + n)) ≤
      (cutoff n : ℝ) * (1 / 2 : ℝ) ^ j := by
    have hj : N ≤ j + n := hn.trans (Nat.le_add_left n j)
    simpa [cutoff, pow_add, mul_comm, Nat.add_right_comm] using approximate_succ_bound hN ht hj
  have hlim := (tendsto_add_atTop_iff_nat (f := approximate ω t) n).2 (tendsto_pathLimit h t)
  have herr := dist_le_of_le_geometric_of_tendsto₀ (r := 1 / 2)
    (C := (cutoff n : ℝ)) (by norm_num) hstep hlim
  simp only [zero_add] at herr
  convert herr using 1
  ring

private lemma continuous_pathLimit {ω : ℝ≥0 → ℝ} (h : GoodPath ω) :
    Continuous (pathLimit ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨N, hN⟩ := h K
  have hsmall : ∀ᶠ n in atTop, (cutoff n : ℝ) < ε / 5 :=
    tendsto_cutoff.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn, hnsmall⟩ := ((eventually_ge_atTop N).and hsmall).exists
  refine ⟨min (mesh n : ℝ) ((K : ℝ) - t), lt_min (mesh_pos n) (sub_pos.mpr hK), ?_⟩
  intro s hs
  have hclose := hs.trans_le (min_le_left _ _)
  have hsK : (s : ℝ) < K := by
    have hsk := hs.trans_le (min_le_right _ _)
    rw [NNReal.dist_eq, abs_lt] at hsk
    linarith [hsk.2]
  have hadj : dist (approximate ω s n) (approximate ω t n) ≤ cutoff n := by
    suffices aux : ∀ a b : ℝ≥0, (a : ℝ) < K → a ≤ b → dist a b < mesh n →
        dist (approximate ω a n) (approximate ω b n) ≤ cutoff n by
      rcases le_total s t with hst | hts
      · exact aux s t hsK hst hclose
      · rw [dist_comm]
        exact aux t s hK hts (dist_comm s t ▸ hclose)
    intro a b ha hab hnear
    rcases gridIndex_same_or_succ hab hnear with heq | hsucc
    · simp [approximate, floorTime, heq]
    have hai : gridIndex n a < K * gridSize (n + 1) := by
      apply (gridIndex_lt _ ha).trans_le
      rw [gridSize_succ, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by decide)
    simpa [approximate, floorTime, hsucc] using (hN n hn _ hai).2
  have herror_s := approximation_error h hN hsK hn
  have herror_t := approximation_error h hN hK hn
  have htri := dist_triangle4 (pathLimit ω s) (approximate ω s n) (approximate ω t n) (pathLimit ω t)
  rw [dist_comm (pathLimit ω s) (approximate ω s n)] at htri
  linarith

private def continuousModification (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) := by
  classical
  exact if h : GoodPath ω then ⟨pathLimit ω, continuous_pathLimit h⟩ else 0

private lemma measurable_continuousModification : Measurable continuousModification := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  classical
  apply measurable_of_tendsto_metrizable
    (f := fun n ω => if GoodPath ω then approximate ω t n else 0)
  · exact fun n => Measurable.ite measurableSet_goodPath (measurable_pi_apply _) measurable_const
  · apply tendsto_pi_nhds.2
    intro ω
    by_cases h : GoodPath ω
    · simpa [continuousModification, h] using tendsto_pathLimit h t
    · simp [continuousModification, h]

private lemma ae_tendsto_approximate (t : ℝ≥0) :
    ∀ᵐ ω ∂brownianCoordinateLaw, Tendsto (approximate ω t) atTop (𝓝 (ω t)) := by
  have h := eventually_small_for_finite_family 1 (fun n _ => floorTime n t) (fun _ _ => t)
    (fun n _ => dist_floorTime_le n t)
  filter_upwards [h] with ω hω
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hcut := tendsto_cutoff.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.and hcut)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn₁, hn₂⟩ := hN n hn
  exact (hn₁ 0 (by simp [gridSize_pos])).trans_lt hn₂

private lemma ae_continuousModification_eq_coordinate (t : ℝ≥0) :
    (fun ω => continuousModification ω t) =ᵐ[brownianCoordinateLaw] (fun ω => ω t) := by
  filter_upwards [ae_goodPath, ae_tendsto_approximate t] with ω h hω
  classical
  simpa [continuousModification, h] using tendsto_nhds_unique (tendsto_pathLimit h t) hω

/-- The scalar Wiener probability measure on continuous paths. -/
def wienerMeasure : Measure C(ℝ≥0, ℝ) :=
  brownianCoordinateLaw.map continuousModification

instance : IsProbabilityMeasure wienerMeasure :=
  (Measure.isProbabilityMeasure_map_iff measurable_continuousModification.aemeasurable).2
    inferInstance

/-- Evaluation of the coordinate under Wiener measure is a Brownian motion. -/
theorem isBrownianReal_wiener : IsBrownianReal (fun t (γ : C(ℝ≥0, ℝ)) => γ t) wienerMeasure where
  hasLaw I := by
    have h := (isPreBrownianReal_brownianCoordinate.congr
      (fun t => (ae_continuousModification_eq_coordinate t).symm)).hasLaw I
    refine ⟨(.of_eval fun i => (ContinuousMap.measurable_eval (i : ℝ≥0)).aemeasurable), ?_⟩
    rw [wienerMeasure, Measure.map_map _ measurable_continuousModification]
    · exact h.map_eq
    · exact Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : ℝ≥0)
  cont := ae_of_all _ fun γ => γ.continuous

end

end Harmonic
