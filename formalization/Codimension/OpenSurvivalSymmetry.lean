module

public import Codimension.ClosedCoreGridLimit
public import Codimension.KilledOccupation
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped NNReal ENNReal Topology

namespace Codimension

theorem closedCoreSurvives_iff_beforeExit {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (T : Time) (path : Path (Ambient n)) :
    closedCoreSurvives D T path ↔ (T : ℝ≥0∞) < exitTime D path := by
  rw [lt_iff_not_ge, exitTime_le_iff_exists hD path T]
  push Not
  rfl

theorem eventually_closedInnerCoreSurvives_iff_beforeExit {n : ℕ}
    {D : Set (Ambient n)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (T : Time) (path : Path (Ambient n)) :
    ∀ᶠ j : ℕ in atTop, (closedCoreSurvives (closure (innerCore D j)) T path ↔
      (T : ℝ≥0∞) < exitTime D path) := by
  have hsub (j : ℕ) : closure (innerCore D j) ⊆ D := innerCore_closure_subset D j
  by_cases h : (T : ℝ≥0∞) < exitTime D path
  · have hfull := (closedCoreSurvives_iff_beforeExit hD T path).mpr h
    have htrace : path '' Iic T ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      exact hfull r hr
    have hcompact : IsCompact (path '' Iic T) := by
      rw [show Iic T = Icc (0 : Time) T by ext r; simp]
      exact isCompact_Icc.image path.continuous
    filter_upwards [eventually_compact_subset_innerCore hD hcompact htrace hDc] with j hj
    exact ⟨fun _ => h, fun _ r hr => subset_closure (hj ⟨r, hr, rfl⟩)⟩
  · exact Eventually.of_forall fun j =>
      ⟨fun hj => False.elim (h ((closedCoreSurvives_iff_beforeExit hD T path).mp
        (fun r hr => hsub j (hj r hr)))), fun hh => False.elim (h hh)⟩

open Classical in
theorem tendsto_lintegral_closedInnerCore_to_beforeExit {n : ℕ}
    {D : Set (Ambient n)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty)
    (T : Time) (x : Ambient n) {f : Ambient n → ℝ≥0∞}
    (hf : Measurable f) (hb : ∀ x, f x ≤ 1) :
    Tendsto (fun j : ℕ => ∫⁻ path : Path (Ambient n),
      (if closedCoreSurvives (closure (innerCore D j)) T path then f (path T) else 0)
        ∂euclideanWiener n x) atTop
      (𝓝 (∫⁻ path : Path (Ambient n),
        (if (T : ℝ≥0∞) < exitTime D path then f (path T) else 0)
          ∂euclideanWiener n x)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
  · intro j
    exact Measurable.ite (isClosed_set_closedCoreSurvives isClosed_closure T).measurableSet
      (hf.comp (ContinuousMap.measurable_eval T)) measurable_const
  · intro j
    exact Eventually.of_forall fun path => by
      by_cases hp : closedCoreSurvives (closure (innerCore D j)) T path <;> simp [hp, hb]
  · simp
  · exact Eventually.of_forall fun path =>
      tendsto_const_nhds.congr' ((eventually_closedInnerCoreSurvives_iff_beforeExit hD hDc T path).mono
        fun _ hj => by simp only [hj])

open Classical in
/-- Fixed-time reciprocity of Brownian motion stopped on exiting a bounded open domain. -/
theorem lintegral_wiener_beforeExit_endpoint_symm {n : ℕ} {D : Set (Ambient n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDc : Dᶜ.Nonempty)
    {T : Time} (hT : 0 < T) {f g : Ambient n → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1) :
    (∫⁻ x in D, f x * (∫⁻ path : Path (Ambient n),
      (if (T : ℝ≥0∞) < exitTime D path then g (path T) else 0) ∂euclideanWiener n x)) =
    ∫⁻ x in D, g x * (∫⁻ path : Path (Ambient n),
      (if (T : ℝ≥0∞) < exitTime D path then f (path T) else 0) ∂euclideanWiener n x) := by
  let C (j : ℕ) := closure (innerCore D j)
  have hCj (j : ℕ) : IsClosed (C j) := isClosed_closure
  have hsub (j : ℕ) : C j ⊆ D := innerCore_closure_subset D j
  let A (v : Ambient n → ℝ≥0∞) (j : ℕ) (path : Path (Ambient n)) :=
    if closedCoreSurvives (C j) T path then v (path T) else 0
  let B (v : Ambient n → ℝ≥0∞) (path : Path (Ambient n)) :=
    if (T : ℝ≥0∞) < exitTime D path then v (path T) else 0
  let L (u v : Ambient n → ℝ≥0∞) (j : ℕ) :=
    ∫⁻ x in C j, u x * (∫⁻ path, A v j path ∂euclideanWiener n x)
  have hlimit {u v : Ambient n → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
      (hu1 : ∀ x, u x ≤ 1) (hv1 : ∀ x, v x ≤ 1) :
      Tendsto (L u v) atTop
        (𝓝 (∫⁻ x in D, u x * (∫⁻ path, B v path ∂euclideanWiener n x))) := by
    have hb (j : ℕ) (x : Ambient n) :
        (∫⁻ path, A v j path ∂euclideanWiener n x) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _ : Path (Ambient n), (1 : ℝ≥0∞) ∂euclideanWiener n x := by
          apply lintegral_mono
          intro path
          by_cases hp : closedCoreSurvives (C j) T path <;> simp [A, hp, hv1]
        _ = _ := by simp
    have hL : L u v = fun j =>
        ∫⁻ x in D, (C j).indicator
          (fun x => u x * (∫⁻ path, A v j path ∂euclideanWiener n x)) x := by
      funext j
      rw [lintegral_indicator (hCj j).measurableSet, Measure.restrict_restrict (hCj j).measurableSet,
        inter_eq_left.mpr (hsub j)]
    rw [hL]
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    · intro j
      have hAm : Measurable (A v j) :=
        Measurable.ite (isClosed_set_closedCoreSurvives (hCj j) T).measurableSet
          (hv.comp (ContinuousMap.measurable_eval T)) measurable_const
      exact (hu.mul (measurable_lintegral_euclideanWiener hAm)).indicator (hCj j).measurableSet
    · intro j
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ C j
      · rw [indicator_of_mem hx]
        exact (mul_le_mul' (hu1 x) (hb j x)).trans_eq (one_mul 1)
      · rw [indicator_of_notMem hx]
        exact zero_le
    · rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact ((measure_mono subset_closure).trans_lt hDb.isCompact_closure.measure_lt_top).ne
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      have ht := ENNReal.Tendsto.const_mul
        (tendsto_lintegral_closedInnerCore_to_beforeExit hD hDc T x hv hv1)
        (Or.inr ((hu1 x).trans_lt ENNReal.one_lt_top).ne)
      refine ht.congr' ((eventually_mem_innerCore hD hDc hx).mono fun j hj => ?_)
      have hj' : x ∈ C j := subset_closure hj
      change u x * (∫⁻ path, A v j path ∂euclideanWiener n x) =
        (C j).indicator (fun y => u y * (∫⁻ path, A v j path ∂euclideanWiener n y)) x
      rw [indicator_of_mem hj']
  refine tendsto_nhds_unique (hlimit hf hg hf1 hg1) ((hlimit hg hf hg1 hf1).congr' ?_)
  exact Eventually.of_forall fun j => (lintegral_wiener_closedCore_endpoint_symm
    (hCj j) (hDb.subset (hsub j)) hT hf hg hf1 hg1).symm

end Codimension
