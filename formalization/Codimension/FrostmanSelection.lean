module

public import Codimension.FixedSource
public import Harmonic.MeasureDimension
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

@[expose] public section

/-! Compact selection for already uniform Frostman mass. -/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Codimension

/-- At a fixed radius, the mass of a closed ball is a Borel function of its
center.  This is the measurable ingredient needed to turn the countable
dyadic uniformization of local estimates into Borel strata. -/
theorem measurable_measure_closedBall_center {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ] (r : ℝ) :
    Measurable (fun x : X => μ (Metric.closedBall x r)) := by
  let A : Set (X × X) := {p | dist p.1 p.2 ≤ r}
  have hA : MeasurableSet A := measurableSet_le measurable_dist measurable_const
  have hf : Measurable (fun p : X × X => A.indicator (fun _ => (1 : ℝ≥0∞)) p) :=
    measurable_one.indicator hA
  have hmeas : Measurable (fun x : X =>
      ∫⁻ y, A.indicator (fun _ => (1 : ℝ≥0∞)) (x, y) ∂μ) :=
    hf.lintegral_prod_right'
  convert hmeas using 1
  ext x
  simp only [A, Set.mem_ofPred_eq, Set.indicator_apply]
  rw [show (fun y : X => if dist x y ≤ r then 1 else 0) =
      (Metric.closedBall x r).indicator (fun _ => (1 : ℝ≥0∞)) by
        ext y
        by_cases hxy : dist x y ≤ r <;>
          simp [hxy, Metric.mem_closedBall, dist_comm]]
  exact (lintegral_indicator_one measurableSet_closedBall).symm

/-- The countable-radius version of a centered Frostman condition.  Closed
balls are deliberate: their mass is Borel in the centre by
`measurable_measure_closedBall_center`. -/
def closedBallFrostmanStratum {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (ρ : ℕ → ℝ) (s C : ℝ)
    (N : ℕ) : Set X :=
  {x | ∀ k ≥ N, μ (Metric.closedBall x (ρ k)) ≤ ENNReal.ofReal (C * (ρ k) ^ s)}

/-- Every fixed countable-radius Frostman stratum is Borel. -/
theorem measurableSet_closedBallFrostmanStratum {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [SFinite μ] (ρ : ℕ → ℝ) (s C : ℝ) (N : ℕ) :
    MeasurableSet (closedBallFrostmanStratum μ ρ s C N) := by
  rw [show closedBallFrostmanStratum μ ρ s C N =
      ⋂ k : {k : ℕ // N ≤ k}, {x | μ (Metric.closedBall x (ρ k.1)) ≤
        ENNReal.ofReal (C * (ρ k.1) ^ s)} by
        ext x
        simp only [closedBallFrostmanStratum, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hx k
          exact hx k.1 k.2
        · intro hx k hk
          exact hx ⟨k, hk⟩]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le (measurable_measure_closedBall_center (μ := μ) (ρ k.1)) measurable_const

/-- Positive outer mass cannot be covered by countably many null Borel
strata.  This is the purely measure-theoretic countable uniformization step;
the set being covered need not itself be measurable. -/
theorem exists_positive_closedBallFrostmanStratum_of_subset_iUnion
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SFinite μ] {B : Set X}
    (ρ : ℕ → ℝ) (s C : ℝ)
    (hB : B ⊆ ⋃ N : ℕ, closedBallFrostmanStratum μ ρ s C N) (hBpos : μ B ≠ 0) :
    ∃ N : ℕ, MeasurableSet (closedBallFrostmanStratum μ ρ s C N) ∧
      μ (closedBallFrostmanStratum μ ρ s C N) ≠ 0 := by
  by_contra h
  push Not at h
  have hnull (N : ℕ) : μ (closedBallFrostmanStratum μ ρ s C N) = 0 :=
    h N (measurableSet_closedBallFrostmanStratum μ ρ s C N)
  have hU : μ (⋃ N : ℕ, closedBallFrostmanStratum μ ρ s C N) = 0 :=
    measure_iUnion_null hnull
  exact hBpos (measure_mono_null hB hU)

/-- A fine family of lower small-ball bounds already forces the corresponding
Hausdorff-dimension upper bound.  This is the limsup version of
`Harmonic.dimH_le_of_eventually_le_ball`: at every center, it only asks for
arbitrarily small radii satisfying the lower estimate. -/
theorem dimH_le_of_fine_le_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} {d : ℝ≥0}
    (h : ∀ x ∈ S, ∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r)) :
    dimH S ≤ (d : ℝ≥0∞) := by
  classical
  let T (R : ℝ) : Set (X × ℝ) := {p | p.1 ∈ S ∧ 0 < p.2 ∧ p.2 < R ∧
    ENNReal.ofReal p.2 ^ (d : ℝ) ≤ μ (Metric.ball p.1 p.2)}
  let R (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)
  have hcover (m : ℕ) : ∃ u ⊆ T (R m),
      (u.PairwiseDisjoint fun p => Metric.ball p.1 p.2) ∧
      S ⊆ ⋃ p : u, Metric.ball p.1.1 (4 * p.1.2) := by
    obtain ⟨u, hut, hdisj, hu⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (T (R m)) Prod.fst Prod.snd
        (R m) (fun p hp => hp.2.2.1.le) 4 (by norm_num)
    refine ⟨u, hut, hdisj, fun x hx => ?_⟩
    obtain ⟨r, hr, hrR, hball⟩ := h x hx (R m) (by positivity)
    have hmem : (x, r) ∈ T (R m) := ⟨hx, hr, hrR, hball⟩
    obtain ⟨p, hp', hlarge⟩ := hu (x, r) hmem
    exact mem_iUnion.mpr ⟨⟨p, hp'⟩, hlarge (Metric.mem_ball_self hr)⟩
  choose u hut hdisj hu using hcover
  have hcount (m : ℕ) : Countable (u m) :=
    (hdisj m).countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun p hp => ⟨p.1, Metric.mem_ball_self (hut m hp).2.1⟩)
  let t (m : ℕ) (p : u m) : Set X := Metric.ball p.1.1 (4 * p.1.2)
  have hdiam (m : ℕ) (p : u m) : ediam (t m p) ≤ ENNReal.ofReal (8 * p.1.2) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    have hx' : dist x p.1.1 < 4 * p.1.2 := Metric.mem_ball.mp hx
    have hy' : dist y p.1.1 < 4 * p.1.2 := Metric.mem_ball.mp hy
    exact (dist_triangle_right x y p.1.1).trans (by linarith)
  have hlimit : Tendsto (fun m => ENNReal.ofReal (8 * R m)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 : ℝ))
  have hmass : Measure.hausdorffMeasure (d : ℝ) S ≤ ENNReal.ofReal 8 ^ (d : ℝ) * μ Set.univ := by
    refine (Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) S
      (fun m => ENNReal.ofReal (8 * R m)) hlimit t
      (Eventually.of_forall fun m p => (hdiam m p).trans (ENNReal.ofReal_le_ofReal
        (by have hp := (hut m p.2).2.2.1; linarith))) (Eventually.of_forall hu)).trans ?_
    refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
    calc
      (∑' p : u m, ediam (t m p) ^ (d : ℝ)) ≤
          ∑' p : u m, ENNReal.ofReal 8 ^ (d : ℝ) * μ (Metric.ball p.1.1 p.1.2) := by
        refine tsum_le_tsum fun p => (ENNReal.rpow_le_rpow (hdiam m p) d.2).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ d.2]
        exact mul_le_mul_right (hut m p.2).2.2.2 _
      _ ≤ ENNReal.ofReal 8 ^ (d : ℝ) * μ Set.univ := by
        rw [ENNReal.tsum_mul_left, ← measure_biUnion (hcount m) (hdisj m)
          (fun _ _ => Metric.isOpen_ball.measurableSet)]
        exact mul_le_mul_right (measure_mono (subset_univ _)) _
  exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg d.2 ENNReal.ofReal_ne_top)
      (measure_ne_top μ _)) hmass)

/-- If the lower ball estimate occurs at arbitrarily small radii almost
everywhere, then the upper Hausdorff dimension of the measure is at most the
exponent.  This is the contrapositive engine in Frostman selection. -/
theorem Harmonic.upperHausdorffDimension_le_of_ae_fine_le_ball
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ≥0}
    (h : ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r)) :
    Harmonic.upperHausdorffDimension μ ≤ (d : ℝ≥0∞) := by
  classical
  obtain ⟨N, hsub, hN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hgood (x : X) (hx : x ∈ Nᶜ) : ∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r) :=
    not_not.mp (fun hbad => hx (hsub hbad))
  exact (Harmonic.upperHausdorffDimension_le_dimH hN.compl
    (by simpa only [compl_compl])).trans
      (dimH_le_of_fine_le_ball fun x hx => hgood x hx)

/-- Above the exponent, the set of points where the lower ball estimate
occurs arbitrarily often cannot have full mass. -/
theorem measure_not_fine_le_ball_ne_zero_of_lt_upperHausdorffDimension
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ≥0}
    (hd : (d : ℝ≥0∞) < Harmonic.upperHausdorffDimension μ) :
    μ {x | ¬ (∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r))} ≠ 0 := by
  intro hzero
  have hae : ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r) := ae_iff.mpr hzero
  exact (not_le_of_gt hd) (Harmonic.upperHausdorffDimension_le_of_ae_fine_le_ball hae)

/-- Negating the limsup lower-ball condition gives a genuine small-radius
cutoff below which every ball has the strict upper estimate. -/
theorem exists_eventually_lt_ball_of_not_fine {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {d : ℝ≥0} {x : X}
    (hx : ¬ (∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r))) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      μ (Metric.ball x r) < ENNReal.ofReal r ^ (d : ℝ) := by
  classical
  by_contra h
  apply hx
  intro ε hε
  have hnot : ¬ (0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      μ (Metric.ball x r) < ENNReal.ofReal r ^ (d : ℝ)) := fun hεall =>
    h ⟨ε, hεall.1, hεall.2⟩
  have hforall : ¬ ∀ r : ℝ, 0 < r → r < ε →
      μ (Metric.ball x r) < ENNReal.ofReal r ^ (d : ℝ) :=
    fun hall => hnot ⟨hε, hall⟩
  push Not at hforall
  obtain ⟨r, hr, hrε, hle⟩ := hforall
  exact ⟨r, hr, hrε, hle⟩

/-- The reciprocal natural mesh brackets every radius at most `1 / 2` within
a factor two.  This is the numerical mesh used by the Borel strata below. -/
theorem exists_nat_reciprocal_bracket {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2) :
    ∃ m : ℕ, 1 ≤ m ∧ r ≤ 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 2 * r := by
  let m : ℕ := ⌊1 / r⌋₊
  have h1r : 1 ≤ 1 / r := by
    rw [one_le_div₀ hr]
    linarith
  have hmone : 1 ≤ m := by
    simpa only [m] using (Nat.one_le_floor_iff (1 / r)).mpr h1r
  have hmpos : (0 : ℝ) < m := by positivity
  have hmr : (m : ℝ) ≤ 1 / r := by
    simpa only [m] using Nat.floor_le (show 0 ≤ 1 / r by positivity)
  have hleft : r ≤ 1 / (m : ℝ) := by
    rw [le_div_iff₀ hmpos]
    calc
      r * (m : ℝ) ≤ r * (1 / r) := mul_le_mul_of_nonneg_left hmr hr.le
      _ = 1 := by field_simp
  have hfloor : (1 / r) / 2 < (m : ℝ) := by
    simpa only [m] using Nat.div_two_lt_floor h1r
  have hright : 1 / (m : ℝ) ≤ 2 * r := by
    rw [div_le_iff₀ hmpos]
    calc
      1 = (2 * r) * ((1 / r) / 2) := by field_simp
      _ ≤ (2 * r) * m := (mul_lt_mul_of_pos_left hfloor (by positivity)).le
      _ = 2 * r * (m : ℝ) := by norm_num
  exact ⟨m, hmone, hleft, hright⟩

/-- The reciprocal bracket can be chosen past a prescribed mesh cutoff. -/
theorem exists_nat_reciprocal_bracket_ge (N : ℕ) {r : ℝ} (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hrN : r ≤ 1 / (N + 1 : ℝ)) :
    ∃ m : ℕ, N + 1 ≤ m ∧ r ≤ 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 2 * r := by
  let m : ℕ := ⌊1 / r⌋₊
  have hNdiv : (N + 1 : ℝ) ≤ 1 / r := by
    rw [le_div_iff₀ hr]
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < N + 1)).mp hrN
  have hNm : N + 1 ≤ m := by
    apply Nat.le_floor
    simpa only [Nat.cast_add, Nat.cast_one] using hNdiv
  have hmpos : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    positivity
  have hmr : (m : ℝ) ≤ 1 / r := by
    simpa only [m] using Nat.floor_le (show 0 ≤ 1 / r by positivity)
  have hleft : r ≤ 1 / (m : ℝ) := by
    rw [le_div_iff₀ hmpos]
    calc
      r * (m : ℝ) ≤ r * (1 / r) := mul_le_mul_of_nonneg_left hmr hr.le
      _ = 1 := by field_simp
  have h1r : 1 ≤ 1 / r := by
    rw [one_le_div₀ hr]
    linarith
  have hfloor : (1 / r) / 2 < (m : ℝ) := by
    simpa only [m] using Nat.div_two_lt_floor h1r
  have hright : 1 / (m : ℝ) ≤ 2 * r := by
    rw [div_le_iff₀ hmpos]
    calc
      1 = (2 * r) * ((1 / r) / 2) := by field_simp
      _ ≤ (2 * r) * m := (mul_lt_mul_of_pos_left hfloor (by positivity)).le
      _ = 2 * r * (m : ℝ) := by norm_num
  exact ⟨m, hNm, hleft, hright⟩

/-- The concrete reciprocal-radius Borel strata used for the local-dimension
selection.  The factor two records the closed-ball/open-ball conversion. -/
def reciprocalClosedBallStratum {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : ℝ≥0) (N : ℕ) : Set X :=
  {x | ∀ n ≥ N, μ (Metric.closedBall x (1 / (n + 1 : ℝ))) ≤
    ENNReal.ofReal (2 / (n + 1 : ℝ)) ^ (d : ℝ)}

theorem measurableSet_reciprocalClosedBallStratum {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [SFinite μ] (d : ℝ≥0) (N : ℕ) :
    MeasurableSet (reciprocalClosedBallStratum μ d N) := by
  rw [show reciprocalClosedBallStratum μ d N =
      ⋂ n : {n : ℕ // N ≤ n}, {x | μ (Metric.closedBall x (1 / (n.1 + 1 : ℝ))) ≤
        ENNReal.ofReal (2 / (n.1 + 1 : ℝ)) ^ (d : ℝ)} by
        ext x
        simp only [reciprocalClosedBallStratum, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hx n
          exact hx n.1 n.2
        · intro hx n hn
          exact hx ⟨n, hn⟩]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le (measurable_measure_closedBall_center (μ := μ) (1 / (n.1 + 1 : ℝ)))
      measurable_const

/-- The non-fine set is covered by the concrete countable closed-ball
strata.  This is the promised local-cutoff plus reciprocal-mesh reduction. -/
theorem not_fine_subset_iUnion_reciprocalClosedBallStratum {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {d : ℝ≥0} :
    {x | ¬ (∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
      ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r))} ⊆
      ⋃ N : ℕ, reciprocalClosedBallStratum μ d N := by
  intro x hx
  obtain ⟨R, hR, hsmall⟩ := exists_eventually_lt_ball_of_not_fine hx
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < R / 2 by positivity)
  refine Set.mem_iUnion.mpr ⟨N, ?_⟩
  intro n hn
  let q : ℝ := 1 / (n + 1 : ℝ)
  have hNn : (N + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqle : q ≤ 1 / (N + 1 : ℝ) := by
    dsimp [q]
    exact one_div_le_one_div_of_le (by positivity) hNn
  have h2qR : 2 * q < R := by
    calc
      2 * q ≤ 2 * (1 / (N + 1 : ℝ)) := mul_le_mul_of_nonneg_left hqle (by norm_num)
      _ < R := by nlinarith
  have hsub : Metric.closedBall x q ⊆ Metric.ball x (2 * q) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt (by linarith)
  have hqbound : μ (Metric.closedBall x q) ≤ ENNReal.ofReal (2 * q) ^ (d : ℝ) :=
    (measure_mono hsub).trans (hsmall (2 * q) (by positivity) h2qR).le
  convert hqbound using 1
  dsimp [q]
  congr 2
  field_simp

/-- Strictly exceeding `d` forces one actual positive-mass Borel reciprocal
stratum.  This is the Borel positive set required before compact selection. -/
theorem exists_positive_reciprocalClosedBallStratum_of_lt_upperHausdorffDimension
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {d : ℝ≥0}
    (hd : (d : ℝ≥0∞) < Harmonic.upperHausdorffDimension μ) :
    ∃ N : ℕ, MeasurableSet (reciprocalClosedBallStratum μ d N) ∧
      μ (reciprocalClosedBallStratum μ d N) ≠ 0 := by
  let B : Set X := {x | ¬ (∀ ε > (0 : ℝ), ∃ r, 0 < r ∧ r < ε ∧
    ENNReal.ofReal r ^ (d : ℝ) ≤ μ (Metric.ball x r))}
  have hBpos : μ B ≠ 0 :=
    measure_not_fine_le_ball_ne_zero_of_lt_upperHausdorffDimension hd
  have hB : B ⊆ ⋃ N : ℕ, reciprocalClosedBallStratum μ d N :=
    not_fine_subset_iUnion_reciprocalClosedBallStratum
  by_contra h
  push Not at h
  have hnull (N : ℕ) : μ (reciprocalClosedBallStratum μ d N) = 0 :=
    h N (measurableSet_reciprocalClosedBallStratum μ d N)
  have hU : μ (⋃ N : ℕ, reciprocalClosedBallStratum μ d N) = 0 :=
    measure_iUnion_null hnull
  exact hBpos (measure_mono_null hB hU)

/-- A reciprocal stratum controls every sufficiently small centered closed
ball, with the explicit mesh cost `4^d`. -/
theorem reciprocalClosedBallStratum_small_ball {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {d : ℝ≥0} {N : ℕ}
    {y : X} (hy : y ∈ reciprocalClosedBallStratum μ d N) {r : ℝ}
    (hr : 0 < r) (hrhalf : r ≤ 1 / 2) (hrN : r ≤ 1 / (N + 1 : ℝ)) :
    μ (Metric.closedBall y r) ≤ ENNReal.ofReal (4 * r) ^ (d : ℝ) := by
  obtain ⟨m, hNm, hrq, hqr⟩ := exists_nat_reciprocal_bracket_ge N hr hrhalf hrN
  have hmone : 1 ≤ m := by omega
  have hn : N ≤ m - 1 := Nat.le_sub_of_add_le hNm
  have hmesh := hy (m - 1) hn
  have hmesh' : μ (Metric.closedBall y (1 / (m : ℝ))) ≤
      ENNReal.ofReal (2 / (m : ℝ)) ^ (d : ℝ) := by
    convert hmesh using 1 <;> norm_num [Nat.cast_sub hmone]
  have hsub : Metric.closedBall y r ⊆ Metric.closedBall y (1 / (m : ℝ)) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact hz.trans hrq
  calc
    μ (Metric.closedBall y r) ≤ μ (Metric.closedBall y (1 / (m : ℝ))) := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 / (m : ℝ)) ^ (d : ℝ) := hmesh'
    _ ≤ ENNReal.ofReal (4 * r) ^ (d : ℝ) := by
      refine ENNReal.rpow_le_rpow ?_ d.2
      apply ENNReal.ofReal_le_ofReal
      calc
        2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
        _ ≤ 2 * (2 * r) := mul_le_mul_of_nonneg_left hqr (by norm_num)
        _ = 4 * r := by ring

/-- A uniform centered estimate on `E`, valid through twice the observation
scale, yields a global Frostman estimate for the restricted measure. -/
theorem isFrostman_restrict_of_uniform_ball {n : ℕ} {s C : ℝ}
    (μ : Measure (Ambient n)) {E : Set (Ambient n)} (hC : 0 ≤ C)
    (hball : ∀ y ∈ E, ∀ r : ℝ, 0 < r → r ≤ 2 →
      μ (Metric.ball y r) ≤ ENNReal.ofReal (C * r ^ s)) :
    IsFrostman s (μ.restrict E) := by
  let D : ℝ := C * 2 ^ s
  have hD : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  refine ⟨D, hD, fun x r hr hr1 => ?_⟩
  by_cases hinter : (Metric.ball x r ∩ E).Nonempty
  · obtain ⟨y, hyB, hyE⟩ := hinter
    have hsub : Metric.ball x r ⊆ Metric.ball y (2 * r) := by
      intro z hz
      rw [Metric.mem_ball] at hyB hz ⊢
      calc
        dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
        _ < r + r := add_lt_add hz (by simpa [dist_comm] using hyB)
        _ = 2 * r := by ring
    have h2r : 0 < 2 * r := by positivity
    have h2rle : 2 * r ≤ 2 := by nlinarith
    calc
      (μ.restrict E) (Metric.ball x r) ≤ μ (Metric.ball x r) :=
        Measure.restrict_apply_le _ _
      _ ≤ μ (Metric.ball y (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (C * (2 * r) ^ s) := hball y hyE (2 * r) h2r h2rle
      _ = ENNReal.ofReal (D * r ^ s) := by
        dsimp [D]
        rw [Real.mul_rpow (by positivity) hr.le]
        ring_nf
  · have hdisjoint : Disjoint (Metric.ball x r) E := Set.disjoint_left.mpr fun z hzB hzE =>
      hinter ⟨z, hzB, hzE⟩
    have hempty : Metric.ball x r ∩ E = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun z hz => (Set.disjoint_left.mp hdisjoint hz.1 hz.2)
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, hempty, measure_empty]
    positivity

/-- A measure dominated by a Frostman measure satisfies the same ball estimate. -/
theorem IsFrostman.mono_measure {n : ℕ} {s : ℝ} {μ ν : Measure (Ambient n)}
    (hμ : IsFrostman s μ) (hν : ν ≤ μ) :
    IsFrostman s ν := by
  obtain ⟨C, hC, hball⟩ := hμ
  refine ⟨C, hC, fun x r hr hr1 => (hν (Metric.ball x r)).trans (hball x r hr hr1)⟩

/-- A positive measurable portion of a finite Frostman measure contains a compact
positive-mass portion. Restricting to that compact preserves the same Frostman bound. -/
theorem exists_compact_pos_frostman_restriction {n : ℕ} {s : ℝ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {E : Set (Ambient n)}
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) (hFrostman : IsFrostman s μ) :
    ∃ K : Set (Ambient n), K ⊆ E ∧ IsCompact K ∧ 0 < μ K ∧
      IsFrostman s (μ.restrict K) := by
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact_of_ne_top
    (measure_ne_top μ E) (show (0 : ℝ≥0∞) < μ E from pos_iff_ne_zero.mpr hpos)
  refine ⟨K, hKE, hK, hKpos, hFrostman.mono_measure Measure.restrict_le_self⟩

/-- Restricting a finite Frostman measure to the compact selection produces
exactly the compactly supported source required by `FixedSourceBound`. -/
theorem exists_compact_frostman_source {n : ℕ} {s : ℝ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {E : Set (Ambient n)}
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) (hFrostman : IsFrostman s μ) :
    ∃ K : Set (Ambient n), K ⊆ E ∧ IsCompact K ∧ 0 < μ K ∧
      IsCompact (μ.restrict K).support ∧ IsFrostman s (μ.restrict K) := by
  obtain ⟨K, hKE, hK, hKpos, hF⟩ :=
    exists_compact_pos_frostman_restriction μ hE hpos hFrostman
  refine ⟨K, hKE, hK, hKpos, ?_, hF⟩
  apply hK.of_isClosed_subset (μ.restrict K).isClosed_support
  intro x hx
  simpa only [hK.isClosed.closure_eq] using (Measure.support_restrict_subset hx).1

/-- A positive Borel set with a uniform centered closed-ball estimate contains
a compact positive-mass Frostman source.  This uses only Euclidean regularity
and the preceding ball-transfer lemma, not Wiener regularity of a domain. -/
theorem exists_compact_frostman_source_of_uniform_closedBall {n : ℕ} {s C : ℝ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {E : Set (Ambient n)}
    (hE : MeasurableSet E) (hpos : μ E ≠ 0) (hC : 0 ≤ C)
    (hball : ∀ y ∈ E, ∀ r : ℝ, 0 < r → r ≤ 2 →
      μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∃ K : Set (Ambient n), K ⊆ E ∧ IsCompact K ∧ 0 < μ K ∧
      IsCompact (μ.restrict K).support ∧ IsFrostman s (μ.restrict K) := by
  have hF : IsFrostman s (μ.restrict E) :=
    isFrostman_restrict_of_uniform_ball μ hC fun y hy r hr hr2 =>
      (measure_mono Metric.ball_subset_closedBall).trans (hball y hy r hr hr2)
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact_of_ne_top
    (measure_ne_top μ E) (show (0 : ℝ≥0∞) < μ E from pos_iff_ne_zero.mpr hpos)
  refine ⟨K, hKE, hK, hKpos, ?_, hF.mono_measure (Measure.restrict_mono_set μ hKE)⟩
  apply hK.of_isClosed_subset (μ.restrict K).isClosed_support
  intro x hx
  simpa only [hK.isClosed.closure_eq] using (Measure.support_restrict_subset hx).1

/-- A finite measure whose upper Hausdorff dimension exceeds `d` has a
positive compact portion with a uniform centered `d`-power bound for
the original measure. The restriction is a compactly supported
Frostman source. -/
theorem exists_compact_frostman_source_of_upperDimension {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {d : ℝ≥0}
    (hd : (d : ℝ≥0∞) < Harmonic.upperHausdorffDimension μ) :
    ∃ K : Set (Ambient n), IsCompact K ∧ 0 < μ K ∧
      IsCompact (μ.restrict K).support ∧ IsFrostman (d : ℝ) (μ.restrict K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ r : ℝ, 0 < r → r ≤ 2 →
        μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C * r ^ (d : ℝ)) := by
  obtain ⟨N, hE, hpos⟩ := exists_positive_reciprocalClosedBallStratum_of_lt_upperHausdorffDimension hd
  let E := reciprocalClosedBallStratum μ d N
  let r₀ := min (1 / 2 : ℝ) (1 / (N + 1 : ℝ))
  let mass := (μ univ).toReal
  let C := max ((4 : ℝ) ^ (d : ℝ)) (mass / r₀ ^ (d : ℝ))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hC : 0 ≤ C := (Real.rpow_nonneg (by norm_num) _).trans (le_max_left _ _)
  have hball (y : Ambient n) (hy : y ∈ E) (r : ℝ) (hr : 0 < r) (_hr₂ : r ≤ 2) :
      μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C * r ^ (d : ℝ)) := by
    by_cases hsmall : r ≤ r₀
    · have h₁ := reciprocalClosedBallStratum_small_ball hy hr
        (hsmall.trans (min_le_left _ _)) (hsmall.trans (min_le_right _ _))
      refine h₁.trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (x := 4 * r) (p := (d : ℝ)) (by positivity) d.2,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hr.le _))
    · have hle : r₀ ^ (d : ℝ) ≤ r ^ (d : ℝ) :=
        Real.rpow_le_rpow hr₀.le (le_of_not_ge hsmall) d.2
      have hmass : 0 ≤ mass := ENNReal.toReal_nonneg
      calc
        _ ≤ μ univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal mass := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            mass = (mass / r₀ ^ (d : ℝ)) * r₀ ^ (d : ℝ) := by
              field_simp [(Real.rpow_pos_of_pos hr₀ _).ne']
            _ ≤ (mass / r₀ ^ (d : ℝ)) * r ^ (d : ℝ) :=
              mul_le_mul_of_nonneg_left hle (div_nonneg hmass (Real.rpow_nonneg hr₀.le _))
            _ ≤ C * r ^ (d : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)
  obtain ⟨K, hKE, hK, hKpos, hKs, hKF⟩ :=
    exists_compact_frostman_source_of_uniform_closedBall μ hE hpos hC hball
  exact ⟨K, hK, hKpos, hKs, hKF, C, hC, fun y hy => hball y (hKE hy)⟩

end Codimension
