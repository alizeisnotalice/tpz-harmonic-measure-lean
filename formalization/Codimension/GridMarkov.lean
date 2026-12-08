module

public import Codimension.GridStoppingPast
public import Codimension.GridExitLimit
public import Codimension.WienerTransition
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/-! The Markov transition at a grid approximation to first exit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology CompactlySupported

namespace Harmonic

theorem euclideanWiener_integral_future_gridExit {n : ℕ}
    (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D)
    {h : Time} (hh : 0 < h) (horizon : ℕ) (s : Time)
    (f : Ambient n → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := euclideanWiener n pole
    let σ := fun path => (Codimension.gridExitIndex (exitTime D path) h horizon : ℝ≥0) * h
    (∫ path, f (path (σ path + s)) ∂μ) =
      ∫ path, wienerTransition s f (path (σ path)) ∂μ := by
  classical
  let μ := euclideanWiener n pole
  let idx (path : Path (Ambient n)) := Codimension.gridExitIndex (exitTime D path) h horizon
  let σ (path : Path (Ambient n)) : Time := (idx path : ℝ≥0) * h
  let A (k : ℕ) : Set (Path (Ambient n)) := {path | idx path = k}
  let P (k : ℕ) (path : Path (Ambient n)) := f (path ((k : ℝ≥0) * h + s))
  let Q (k : ℕ) (path : Path (Ambient n)) := wienerTransition s f (path ((k : ℝ≥0) * h))
  have hA (k : ℕ) : MeasurableSet (A k) :=
    (Codimension.measurable_gridExitIndex h horizon |>.comp (measurable_exitTime hD))
      (measurableSet_singleton k)
  have hP (k : ℕ) : Measurable (P k) := hf.comp (ContinuousMap.measurable_eval _)
  have hQ (k : ℕ) : Measurable (Q k) :=
    (measurable_wienerTransition s hf).comp (ContinuousMap.measurable_eval _)
  have hPI (k : ℕ) : Integrable ((A k).indicator (P k)) μ := by
    refine Integrable.indicator ((integrable_const M).mono' (hP k).aestronglyMeasurable
      (ae_of_all _ fun path => hbound _)) (hA k)
  have hQI (k : ℕ) : Integrable ((A k).indicator (Q k)) μ := by
    refine Integrable.indicator ((integrable_const M).mono' (hQ k).aestronglyMeasurable
      (ae_of_all _ fun path => wienerTransition_norm_le s f M hbound _)) (hA k)
  have hidx (path : Path (Ambient n)) : idx path ≤ horizon := by
    dsimp only [idx]
    unfold Codimension.gridExitIndex
    split
    · exact le_rfl
    · exact min_le_right _ _
  have hsum (V : ℕ → Path (Ambient n) → ℝ) (path : Path (Ambient n)) :
      V (idx path) path = ∑ k ∈ Finset.range (horizon + 1), (A k).indicator (V k) path := by
    symm
    rw [Finset.sum_eq_single (idx path)]
    · exact indicator_of_mem (show path ∈ A (idx path) from rfl) _
    · intro k hk hne
      exact indicator_of_notMem (fun hp : idx path = k => hne hp.symm) _
    · exact fun hn => (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx path)))).elim
  have hstep (k : ℕ) : (∫ path, (A k).indicator (P k) path ∂μ) =
      ∫ path, (A k).indicator (Q k) path ∂μ := by
    let t : Time := (k : ℝ≥0) * h
    obtain ⟨S, hS, hEq⟩ := MeasurableSpace.measurableSet_comap.mp
      (measurableSet_gridExitIndex_eq_past hD hh horizon k)
    have hEq' : pastValues t ⁻¹' S = A k := hEq
    rw [← hEq']
    exact (by
      simpa only [indicator_apply, mem_preimage, t, P, Q] using
        euclideanWiener_integral_future_on_past pole t s S hS f hf M hM hbound)
  change (∫ path, P (idx path) path ∂μ) = ∫ path, Q (idx path) path ∂μ
  simp_rw [hsum P, hsum Q]
  rw [integral_finsetSum _ (fun k _ => hPI k), integral_finsetSum _ (fun k _ => hQI k)]
  exact Finset.sum_congr rfl fun k _ => hstep k

theorem tendsto_integral_future_gridExit {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {T : Time} (hT : 0 < T) (s : Time) (f : Ambient n → ℝ) (hf : Continuous f)
    (M : ℝ) (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := euclideanWiener n pole
    Tendsto (fun j : ℕ =>
      let h : Time := T / (j + 1 : ℝ≥0)
      ∫ path, f (path ((Codimension.gridExitIndex (exitTime D path) h (j + 1) : ℝ≥0) * h + s)) ∂μ)
      atTop (𝓝 (∫ path, f (path (min (exitTime D path).toNNReal T + s)) ∂μ)) := by
  dsimp only
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro j
    let h : Time := T / (j + 1 : ℝ≥0)
    have ht : Measurable (fun path : Path (Ambient n) =>
      (Codimension.gridExitIndex (exitTime D path) h (j + 1) : ℝ≥0) * h + s) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ≥0) * h + s)).comp
        ((Codimension.measurable_gridExitIndex h (j + 1)).comp (measurable_exitTime hD))
    exact (hf.measurable.comp (continuous_eval.measurable.comp
      (measurable_id.prodMk ht))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all _ fun path => hbound _
  · filter_upwards [euclideanWiener_ae_finiteExit hn pole hb] with path hfin
    have hw : Continuous (fun t : Time => f (path (t + s))) :=
      hf.comp (path.continuous.comp (continuous_id.add continuous_const))
    exact hw.continuousAt.tendsto.comp (Codimension.tendsto_gridExitTime_mesh hfin hT)

private theorem euclideanWiener_integral_future_clippedExit {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {T : Time} (hT : 0 < T) (s : Time) (f : Ambient n → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    let μ := euclideanWiener n pole
    (∫ path, f (path (min (exitTime D path).toNNReal T + s)) ∂μ) =
      ∫ path, wienerTransition s f (path (min (exitTime D path).toNNReal T)) ∂μ := by
  have hleft := tendsto_integral_future_gridExit hn pole hD hb hT s f hf M hbound
  have hright := Codimension.tendsto_integral_gridExitTime_mesh hn pole hD hb hT
    (wienerTransition s f) (continuous_wienerTransition s hf M hbound) M
    (wienerTransition_norm_le s f M hbound)
  apply tendsto_nhds_unique hleft
  refine hright.congr' (Eventually.of_forall fun j => ?_)
  let h : Time := T / (j + 1 : ℝ≥0)
  have hh : 0 < h := by dsimp [h]; positivity
  exact (euclideanWiener_integral_future_gridExit pole hD hh (j + 1) s f hf.measurable M hM hbound).symm

/-- For a fixed elapsed time after exit, the expected test agrees with the
free transition averaged over the exit location. -/
theorem euclideanWiener_integral_future_exit {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (s : Time) (f : Ambient n → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    (∫ path, f (path ((exitTime D path).toNNReal + s)) ∂euclideanWiener n pole) =
      ∫ x, wienerTransition s f x ∂harmonicMeasure D pole := by
  have hright := Codimension.tendsto_integral_clippedExit hn pole hD hb
    (wienerTransition s f) (measurable_wienerTransition s hf.measurable) M
    (wienerTransition_norm_le s f M hbound)
  have hleft : Tendsto (fun j : ℕ => ∫ path,
      f (path (min (exitTime D path).toNNReal (j : ℝ≥0) + s)) ∂euclideanWiener n pole)
      atTop (𝓝 (∫ path, f (path ((exitTime D path).toNNReal + s)) ∂euclideanWiener n pole)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · intro j
      have ht : Measurable (fun path : Path (Ambient n) =>
          min (exitTime D path).toNNReal (j : ℝ≥0) + s) :=
        ((measurable_exitTime hD).ennreal_toNNReal.min measurable_const).add measurable_const
      exact (hf.measurable.comp (continuous_eval.measurable.comp
        (measurable_id.prodMk ht))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j => ae_of_all _ fun path => hbound _
    · refine ae_of_all _ fun path => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (exitTime D path).toNNReal
      filter_upwards [eventually_ge_atTop N] with j hj
      have hle : (exitTime D path).toNNReal ≤ (j : ℝ≥0) := hN.trans (by exact_mod_cast hj)
      rw [min_eq_left hle]
  apply tendsto_nhds_unique _ hright
  refine hleft.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjpos : (0 : ℝ≥0) < (j : ℝ≥0) := by exact_mod_cast (Nat.succ_le_iff.mp hj)
  exact euclideanWiener_integral_future_clippedExit hn pole hD hb hjpos s f hf M hM hbound

/-- The exact one-time law written as an affine image of the standard
Gaussian, including elapsed time zero. -/
theorem euclideanWiener_eval_hasLaw_scaled_stdGaussian {n : ℕ} (x : Ambient n) (s : Time) :
    HasLaw (fun path : Path (Ambient n) => path s)
      ((stdGaussian (Ambient n)).map (fun z => x + Real.sqrt (s : ℝ) • z))
      (euclideanWiener n x) := by
  let μ := euclideanWiener n x
  let Z (path : Path (Ambient n)) := path (0 + s) - path 0
  let F (z : Ambient n) := x + z
  have hZ : Measurable Z := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hF : Measurable F := continuous_const.add continuous_id |>.measurable
  have hscale : Measurable (fun z : Ambient n => Real.sqrt (s : ℝ) • z) := by fun_prop
  refine ⟨(ContinuousMap.measurable_eval s).aemeasurable, ?_⟩
  change μ.map (fun path : Path (Ambient n) => path s) = _
  calc
    _ = μ.map (F ∘ Z) := Measure.map_congr ((euclideanWiener_ae_start x).mono (fun path hp => by
      dsimp [F, Z]
      rw [hp, zero_add, add_sub_cancel]))
    _ = (μ.map Z).map F := (Measure.map_map hF hZ).symm
    _ = _ := by
      rw [(euclideanWiener_increment_hasLaw x 0 s).map_eq, Measure.map_map hF hscale]
      rfl

/-- The distribution at an elapsed time after exit is the free Gaussian
transition started at a point drawn from harmonic measure. -/
theorem euclideanWiener_future_exit_law {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) (s : Time) :
    (euclideanWiener n pole).map (fun path => path ((exitTime D path).toNNReal + s)) =
      ((harmonicMeasure D pole).prod (stdGaussian (Ambient n))).map
        (fun z => z.1 + Real.sqrt (s : ℝ) • z.2) := by
  let μ := euclideanWiener n pole
  let γ := stdGaussian (Ambient n)
  let X : Path (Ambient n) → Ambient n := fun path => path ((exitTime D path).toNNReal + s)
  let Y : Ambient n × Ambient n → Ambient n := fun z => z.1 + Real.sqrt (s : ℝ) • z.2
  have hX : Measurable X := continuous_eval.measurable.comp
    (measurable_id.prodMk ((measurable_exitTime hD).ennreal_toNNReal.add measurable_const))
  have hY : Measurable Y := by unfold Y; fun_prop
  let : IsProbabilityMeasure (harmonicMeasure D pole) := harmonicMeasure_isProbabilityMeasure hn pole hD hb
  let : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (((harmonicMeasure D pole).prod γ).map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  change μ.map X = ((harmonicMeasure D pole).prod γ).map Y
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  let M' := max M 0
  have hbound (x : Ambient n) : ‖f x‖ ≤ M' := (hM x).trans (le_max_left _ _)
  have hf : Measurable (f : Ambient n → ℝ) := f.continuous.measurable
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable,
    integral_map hY.aemeasurable hf.aestronglyMeasurable]
  have hi : Integrable (fun z => f (Y z)) ((harmonicMeasure D pole).prod γ) :=
    (integrable_const M').mono' (f.continuous.measurable.comp hY).aestronglyMeasurable
      (ae_of_all _ fun z => hbound _)
  rw [integral_prod _ hi]
  exact euclideanWiener_integral_future_exit hn pole hD hb s f f.continuous M'
    (le_max_right _ _) hbound

end Harmonic
