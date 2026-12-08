module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Harmonic

section EMetric

variable {X ι : Type*} [EMetricSpace X] [MeasurableSpace X]

/-- The infimum of Hausdorff dimensions of measurable full-measure carriers. -/
noncomputable def upperHausdorffDimension (μ : Measure X) : ℝ≥0∞ :=
  sInf {d | ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = d}

theorem upperHausdorffDimension_le_dimH {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (hfull : μ sᶜ = 0) : upperHausdorffDimension μ ≤ dimH s :=
  sInf_le ⟨s, hs, hfull, rfl⟩

theorem le_upperHausdorffDimension {μ : Measure X} {d : ℝ≥0∞}
    (h : ∀ s : Set X, MeasurableSet s → μ sᶜ = 0 → d ≤ dimH s) :
    d ≤ upperHausdorffDimension μ := by
  refine le_sInf ?_
  rintro _ ⟨s, hs, hfull, rfl⟩
  exact h s hs hfull

theorem exists_full_carrier_dimH_lt {μ : Measure X} {d : ℝ≥0∞}
    (h : upperHausdorffDimension μ < d) :
    ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s < d := by
  obtain ⟨_, ⟨s, hs, hfull, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  exact ⟨s, hs, hfull, hlt⟩

theorem upperHausdorffDimension_le_of_absolutelyContinuous {μ ν : Measure X} (h : μ ≪ ν) :
    upperHausdorffDimension μ ≤ upperHausdorffDimension ν :=
  le_upperHausdorffDimension fun _ hs hfull => upperHausdorffDimension_le_dimH hs (h hfull)

theorem upperHausdorffDimension_mono {μ ν : Measure X} (h : μ ≤ ν) :
    upperHausdorffDimension μ ≤ upperHausdorffDimension ν :=
  upperHausdorffDimension_le_of_absolutelyContinuous (Measure.absolutelyContinuous_of_le h)

theorem upperHausdorffDimension_eq_of_mutuallyAbsolutelyContinuous {μ ν : Measure X}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) : upperHausdorffDimension μ = upperHausdorffDimension ν :=
  le_antisymm (upperHausdorffDimension_le_of_absolutelyContinuous hμν)
    (upperHausdorffDimension_le_of_absolutelyContinuous hνμ)

@[simp] theorem upperHausdorffDimension_zero : upperHausdorffDimension (0 : Measure X) = 0 :=
  le_antisymm (by
    simpa only [dimH_empty] using upperHausdorffDimension_le_dimH (μ := (0 : Measure X))
      (s := ∅) MeasurableSet.empty (by simp)) zero_le

theorem upperHausdorffDimension_smul {μ : Measure X} {c : ℝ≥0∞} (hc : c ≠ 0) :
    upperHausdorffDimension (c • μ) = upperHausdorffDimension μ :=
  upperHausdorffDimension_eq_of_mutuallyAbsolutelyContinuous Measure.smul_absolutelyContinuous
    (Measure.absolutelyContinuous_smul hc)

theorem upperHausdorffDimension_sum [Countable ι] (μ : ι → Measure X) :
    upperHausdorffDimension (Measure.sum μ) = ⨆ i, upperHausdorffDimension (μ i) := by
  classical
  refine le_antisymm ?_ (iSup_le fun i =>
    upperHausdorffDimension_le_of_absolutelyContinuous
      (Measure.absolutelyContinuous_sum_right i Measure.AbsolutelyContinuous.rfl))
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  choose s hs hfull hdim using fun i =>
    exists_full_carrier_dimH_lt ((le_iSup (fun j => upperHausdorffDimension (μ j)) i).trans_lt hd)
  have hsm : MeasurableSet (⋃ i, s i) := MeasurableSet.iUnion hs
  have hsum : Measure.sum μ (⋃ i, s i)ᶜ = 0 := by
    rw [Measure.sum_apply _ hsm.compl]
    refine tsum_eq_zero_iff.2 fun i => ?_
    exact measure_mono_null (compl_subset_compl.mpr (subset_iUnion s i)) (hfull i)
  refine (upperHausdorffDimension_le_dimH hsm hsum).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun i => (hdim i).le

theorem upperHausdorffDimension_add (μ ν : Measure X) :
    upperHausdorffDimension (μ + ν) = max (upperHausdorffDimension μ) (upperHausdorffDimension ν) := by
  have hμle : μ ≤ μ + ν := Measure.le_iff.2 fun s _ => by
    rw [add_apply]
    exact le_self_add
  have hνle : ν ≤ μ + ν := Measure.le_iff.2 fun s _ => by
    rw [add_apply]
    exact le_add_self
  refine le_antisymm ?_ (max_le (upperHausdorffDimension_mono hμle)
    (upperHausdorffDimension_mono hνle))
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  obtain ⟨s, hs, hμ, hsdim⟩ := exists_full_carrier_dimH_lt ((le_max_left _ _).trans_lt hd)
  obtain ⟨t, ht, hν, htdim⟩ := exists_full_carrier_dimH_lt ((le_max_right _ _).trans_lt hd)
  have hfull : (μ + ν) (s ∪ t)ᶜ = 0 := by
    rw [add_apply, measure_mono_null (compl_subset_compl.mpr subset_union_left) hμ,
      measure_mono_null (compl_subset_compl.mpr subset_union_right) hν, add_zero]
  exact (upperHausdorffDimension_le_dimH (hs.union ht) hfull).trans
    (dimH_union s t ▸ max_le hsdim.le htdim.le)

theorem upperHausdorffDimension_restrict_iUnion [Countable ι] (μ : Measure X) (s : ι → Set X) :
    upperHausdorffDimension (μ.restrict (⋃ i, s i)) =
      ⨆ i, upperHausdorffDimension (μ.restrict (s i)) := by
  refine le_antisymm ?_ (iSup_le fun i =>
    upperHausdorffDimension_mono (Measure.restrict_mono_set μ (subset_iUnion s i)))
  rw [← upperHausdorffDimension_sum]
  exact upperHausdorffDimension_mono Measure.restrict_iUnion_le

theorem upperHausdorffDimension_eq_iSup_restrict [Countable ι] {μ : Measure X} {s : ι → Set X}
    (hfull : μ (⋃ i, s i)ᶜ = 0) :
    upperHausdorffDimension μ = ⨆ i, upperHausdorffDimension (μ.restrict (s i)) := by
  rw [← upperHausdorffDimension_restrict_iUnion, Measure.restrict_eq_self_of_ae_mem
    (mem_ae_iff.mpr hfull)]

end EMetric

section Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Uniform small-ball upper bounds give domination of the restricted measure by
Hausdorff measure of the same exponent. -/
theorem restrict_le_hausdorffMeasure_of_ball_le {μ : Measure X} {s : Set X} {d : ℝ≥0}
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ s, ∀ r ∈ Ioo (0 : ℝ) δ, μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ)) :
    μ.restrict s ≤ μH[(d : ℝ)] := by
  apply Measure.le_hausdorffMeasure (d : ℝ) _ (ENNReal.ofReal (δ / 2)) (by positivity)
  intro t ht
  have hdiam_top : ediam t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hdiam_lt : diam t < δ :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ht).trans_lt (by linarith)
  calc
    μ.restrict s t ≤ μ.restrict s (closure t) := measure_mono subset_closure
    _ ≤ ediam t ^ (d : ℝ) := by
      rcases (closure t ∩ s).eq_empty_or_nonempty with hempty | ⟨x, hxt, hxs⟩
      · rw [Measure.restrict_apply isClosed_closure.measurableSet, hempty, measure_empty]
        exact zero_le
      · have H : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ (d : ℝ)) (𝓝[>] (diam t))
            (𝓝 (ediam t ^ (d : ℝ))) := by
          have hdiam : ENNReal.ofReal (diam t) = ediam t := ENNReal.ofReal_toReal hdiam_top
          rw [← hdiam]
          exact ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).tendsto
            (diam t)).mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto H ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hdiam_lt)]
          with r hr hrd
        have hr' : diam t < r := hr
        have hsub : closure t ⊆ ball x r := by
          intro y hy
          apply mem_ball.mpr
          rw [← diam_closure t] at hr'
          exact (dist_le_diam_of_mem' (by rwa [ediam_closure]) hy hxt).trans_lt hr'
        calc
          μ.restrict s (closure t) ≤ μ.restrict s (ball x r) := measure_mono hsub
          _ ≤ μ (ball x r) := Measure.restrict_apply_le _ _
          _ ≤ ENNReal.ofReal r ^ (d : ℝ) := h x hxs r ⟨diam_nonneg.trans_lt hr', hrd⟩

/-- Any positive-measure set on which the small-ball upper bound holds
pointwise has Hausdorff dimension at least the exponent. -/
theorem le_dimH_of_eventually_ball_le {μ : Measure X} {s : Set X} {d : ℝ≥0}
    (hs : μ s ≠ 0)
    (h : ∀ x ∈ s, ∀ᶠ r : ℝ in 𝓝[>] 0, μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ)) :
    (d : ℝ≥0∞) ≤ dimH s := by
  let p (n : ℕ) : Set X := {x ∈ s | ∀ r ∈ Ioo (0 : ℝ) (1 / (n + 1 : ℝ)),
    μ (ball x r) ≤ ENNReal.ofReal r ^ (d : ℝ)}
  have hs_cover : s ⊆ ⋃ n, p n := by
    intro x hx
    obtain ⟨δ, hδ, hz⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h x hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ from hδ)
    exact mem_iUnion.mpr ⟨n, hx, fun r hr => hz ⟨hr.1, hr.2.trans hn⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, μ (p n) ≠ 0 := by
    by_contra! hall
    exact hs (measure_mono_null hs_cover (measure_iUnion_null hall))
  have hle : μ.restrict (p n) ≤ μH[(d : ℝ)] :=
    restrict_le_hausdorffMeasure_of_ball_le (by positivity) fun x hx => hx.2
  refine le_dimH_of_hausdorffMeasure_ne_zero ?_
  intro hz
  apply hn
  have hval := Measure.le_iff'.mp hle (p n)
  rw [Measure.restrict_apply_self] at hval
  have hsub : p n ⊆ s := fun _ hx => hx.1
  rw [measure_mono_null hsub hz] at hval
  exact nonpos_iff_eq_zero.mp hval

/-- If a finite measure admits the stated pointwise small-ball lower bound,
the set of centers has Hausdorff dimension at most the exponent. -/
theorem dimH_le_of_eventually_le_ball [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} {d : ℝ≥0}
    (h : ∀ x ∈ s, ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r ^ (d : ℝ) ≤ μ (ball x r)) :
    dimH s ≤ (d : ℝ≥0∞) := by
  classical
  let T (R : ℝ) : Set (X × ℝ) := {p | p.1 ∈ s ∧ 0 < p.2 ∧ p.2 < R ∧
    ENNReal.ofReal p.2 ^ (d : ℝ) ≤ μ (ball p.1 p.2)}
  let R (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hcover (n : ℕ) : ∃ u ⊆ T (R n),
      (u.PairwiseDisjoint fun p => ball p.1 p.2) ∧
      s ⊆ ⋃ p : u, ball p.1.1 (4 * p.1.2) := by
    obtain ⟨u, hut, hdisj, hu⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball (T (R n)) Prod.fst Prod.snd
        (R n) (fun p hp => hp.2.2.1.le) 4 (by norm_num)
    refine ⟨u, hut, hdisj, fun x hx => ?_⟩
    obtain ⟨δ, hδ, hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h x hx)
    let r := min δ (R n) / 2
    have hrmin : 0 < min δ (R n) := lt_min (show 0 < δ from hδ) (by positivity)
    have hr : 0 < r := half_pos hrmin
    have hlt : r < min δ (R n) := half_lt_self hrmin
    have hmem : (x, r) ∈ T (R n) := ⟨hx, hr, hlt.trans_le (min_le_right _ _),
      hp ⟨hr, hlt.trans_le (min_le_left _ _)⟩⟩
    obtain ⟨p, hp', hball⟩ := hu (x, r) hmem
    exact mem_iUnion.mpr ⟨⟨p, hp'⟩, hball (mem_ball_self hr)⟩
  choose u hut hdisj hu using hcover
  have hcount (n : ℕ) : Countable (u n) :=
    (hdisj n).countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun p hp => ⟨p.1, mem_ball_self (hut n hp).2.1⟩)
  let t (n : ℕ) (p : u n) : Set X := ball p.1.1 (4 * p.1.2)
  have hdiam (n : ℕ) (p : u n) : ediam (t n p) ≤ ENNReal.ofReal (8 * p.1.2) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    have hx' : dist x p.1.1 < 4 * p.1.2 := mem_ball.mp hx
    have hy' : dist y p.1.1 < 4 * p.1.2 := mem_ball.mp hy
    exact (dist_triangle_right x y p.1.1).trans (by linarith)
  have hlimit : Tendsto (fun n => ENNReal.ofReal (8 * R n)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 : ℝ))
  have hmass : μH[(d : ℝ)] s ≤ ENNReal.ofReal 8 ^ (d : ℝ) * μ univ := by
    refine (Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) s
      (fun n => ENNReal.ofReal (8 * R n)) hlimit t
      (Eventually.of_forall fun n p => (hdiam n p).trans (ENNReal.ofReal_le_ofReal
        (by have := (hut n p.2).2.2.1; linarith))) (Eventually.of_forall hu)).trans ?_
    refine Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    calc
      (∑' p : u n, ediam (t n p) ^ (d : ℝ)) ≤
          ∑' p : u n, ENNReal.ofReal 8 ^ (d : ℝ) * μ (ball p.1.1 p.1.2) := by
        refine tsum_le_tsum fun p => (ENNReal.rpow_le_rpow (hdiam n p) d.2).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ d.2]
        exact mul_le_mul_right (hut n p.2).2.2.2 _
      _ ≤ ENNReal.ofReal 8 ^ (d : ℝ) * μ univ := by
        rw [ENNReal.tsum_mul_left, ← measure_biUnion (hcount n) (hdisj n) (fun _ _ => isOpen_ball.measurableSet)]
        exact mul_le_mul_right (measure_mono (subset_univ _)) _
  exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg d.2 ENNReal.ofReal_ne_top)
      (measure_ne_top μ _)) hmass)

/-- The pointwise logarithmic quotient used to define local dimension. -/
noncomputable def localDimensionQuotient (μ : Measure X) (x : X) (r : ℝ) : ℝ :=
  Real.log (μ (ball x r)).toReal / Real.log r

omit [BorelSpace X] in
private theorem eventually_ball_le_of_tendsto_localDimensionQuotient
    {μ : Measure X} [IsFiniteMeasure μ] {x : X} {d : ℝ} {a : ℝ≥0}
    (hx : x ∈ μ.support) (ha : (a : ℝ) < d)
    (h : Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, μ (ball x r) ≤ ENNReal.ofReal r ^ (a : ℝ) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ)),
    h.eventually (Ioi_mem_nhds ha)] with r hr hr1 hl
  have hr0 : 0 < r := hr
  have hm : 0 < μ (ball x r) := (Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x hr0)
  have hlog : Real.log (μ (ball x r)).toReal < (a : ℝ) * Real.log r :=
    (lt_div_iff_of_neg (Real.log_neg hr0 hr1)).mp hl
  have hpow := (Real.lt_rpow_iff_log_lt
    (ENNReal.toReal_pos hm.ne' (measure_ne_top μ _)) hr0).2 hlog
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (ball x r)), ENNReal.ofReal_rpow_of_pos hr0]
  exact ENNReal.ofReal_le_ofReal hpow.le

omit [BorelSpace X] in
private theorem eventually_le_ball_of_tendsto_localDimensionQuotient
    {μ : Measure X} [IsFiniteMeasure μ] {x : X} {d : ℝ} {a : ℝ≥0}
    (hx : x ∈ μ.support) (ha : d < (a : ℝ))
    (h : Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 d)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r ^ (a : ℝ) ≤ μ (ball x r) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ)),
    h.eventually (Iio_mem_nhds ha)] with r hr hr1 hl
  have hr0 : 0 < r := hr
  have hm : 0 < μ (ball x r) := (Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x hr0)
  have hlog : (a : ℝ) * Real.log r < Real.log (μ (ball x r)).toReal :=
    (div_lt_iff_of_neg (Real.log_neg hr0 hr1)).mp hl
  have hpow := (Real.rpow_lt_iff_lt_log hr0
    (ENNReal.toReal_pos hm.ne' (measure_ne_top μ _))).2 hlog
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (ball x r)), ENNReal.ofReal_rpow_of_pos hr0]
  exact ENNReal.ofReal_le_ofReal hpow.le

/-- The almost-everywhere value of the local logarithmic quotient of a nonzero
finite measure is its upper Hausdorff dimension. -/
theorem upperHausdorffDimension_eq_of_ae_tendsto_localDimensionQuotient
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0) {d : ℝ≥0}
    (h : ∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d : ℝ))) :
    upperHausdorffDimension μ = (d : ℝ≥0∞) := by
  classical
  have hgood : ∀ᵐ x ∂μ, x ∈ μ.support ∧
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d : ℝ)) :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).and h
  obtain ⟨N, hsub, hN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hg (x) (hx : x ∈ Nᶜ) : x ∈ μ.support ∧
      Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 (d : ℝ)) :=
    not_not.mp (fun hbad => hx (hsub hbad))
  refine le_antisymm ?_ (le_upperHausdorffDimension fun s _ hs => ?_)
  · refine (upperHausdorffDimension_le_dimH hN.compl (by simpa only [compl_compl])).trans ?_
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨a, hda, hab⟩ := exists_between hb
    have ha_top : a ≠ ⊤ := ne_top_of_lt hab
    have hda' : (d : ℝ) < (a.toNNReal : ℝ) := by
      exact_mod_cast (show (d : ℝ≥0∞) < (a.toNNReal : ℝ≥0∞) by
        rwa [ENNReal.coe_toNNReal ha_top])
    have hdim := dimH_le_of_eventually_le_ball (μ := μ) (s := Nᶜ) (d := a.toNNReal) fun x hx =>
      eventually_le_ball_of_tendsto_localDimensionQuotient (hg x hx).1 hda' (hg x hx).2
    rw [ENNReal.coe_toNNReal ha_top] at hdim
    exact hdim.trans hab.le
  · by_contra! hd
    obtain ⟨a, hsa, had⟩ := exists_between hd
    have ha_top : a ≠ ⊤ := ne_top_of_lt had
    have had' : (a.toNNReal : ℝ) < (d : ℝ) := by
      exact_mod_cast (show (a.toNNReal : ℝ≥0∞) < (d : ℝ≥0∞) by
        rwa [ENNReal.coe_toNNReal ha_top])
    have hfull : μ (s ∩ Nᶜ)ᶜ = 0 := by
      rw [compl_inter, compl_compl]
      exact measure_union_null hs hnull
    have hpos : μ (s ∩ Nᶜ) ≠ 0 := by
      rw [measure_of_measure_compl_eq_zero hfull, Measure.measure_univ_ne_zero]
      exact hμ
    have hdim := le_dimH_of_eventually_ball_le (μ := μ) (s := s ∩ Nᶜ) (d := a.toNNReal) hpos
      fun x hx => eventually_ball_le_of_tendsto_localDimensionQuotient (hg x hx.2).1 had' (hg x hx.2).2
    rw [ENNReal.coe_toNNReal ha_top] at hdim
    exact hsa.not_ge (hdim.trans (dimH_mono inter_subset_left))

end Metric

end Harmonic
