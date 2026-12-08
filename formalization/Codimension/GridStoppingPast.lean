module

public import Codimension.DiscreteDynkin
public import Codimension.PastSurvival
public import Harmonic.EuclideanWiener
import Mathlib.Tactic

public section

/-! Past measurability of the grid-rounded stopping index. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Harmonic

theorem pastValues_comap_mono {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {s t : Time} (hst : s ≤ t) :
    MeasurableSpace.comap (pastValues (E := E) s) inferInstance ≤
      MeasurableSpace.comap (pastValues (E := E) t) inferInstance := by
  let R : (Iic t → E) → (Iic s → E) := fun x r => x ⟨r, r.2.trans hst⟩
  have hR : Measurable R := Measurable.of_eval fun r =>
    measurable_pi_apply (⟨(r : Time), r.2.trans hst⟩ : Iic t)
  exact MeasurableSpace.comap_le_comap_of_eq_comp R hR (show pastValues s = R ∘ pastValues t from rfl)

theorem measurableSet_gridExitIndex_le_past {n : ℕ}
    {D : Set (Ambient n)} (hD : IsOpen D) {h : Time} (hh : 0 < h)
    (horizon k : ℕ) :
    @MeasurableSet (Path (Ambient n))
      (MeasurableSpace.comap (pastValues ((k : ℝ≥0) * h)) inferInstance)
      {path | Codimension.gridExitIndex (exitTime D path) h horizon ≤ k} := by
  by_cases hk : k < horizon
  · have heq : {path : Path (Ambient n) | Codimension.gridExitIndex (exitTime D path) h horizon ≤ k} =
        {path | (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞) < exitTime D path}ᶜ := by
      ext path
      change Codimension.gridExitIndex (exitTime D path) h horizon ≤ k ↔
        ¬ ((↑((k : ℝ≥0) * h) : ℝ≥0∞) < exitTime D path)
      rw [ENNReal.coe_mul, ← Codimension.lt_gridExitIndex_iff hh hk, not_lt]
    rw [heq]
    exact (measurableSet_survival_past hD _).compl
  · have hin (path : Path (Ambient n)) :
        Codimension.gridExitIndex (exitTime D path) h horizon ≤ k := by
      apply le_trans _ (le_of_not_gt hk)
      unfold Codimension.gridExitIndex
      split
      · exact le_rfl
      · exact min_le_right _ _
    rw [show {path : Path (Ambient n) | Codimension.gridExitIndex (exitTime D path) h horizon ≤ k} =
      univ by ext path; simp [hin]]
    exact MeasurableSet.univ

theorem measurableSet_gridExitIndex_eq_past {n : ℕ}
    {D : Set (Ambient n)} (hD : IsOpen D) {h : Time} (hh : 0 < h)
    (horizon k : ℕ) :
    @MeasurableSet (Path (Ambient n))
      (MeasurableSpace.comap (pastValues ((k : ℝ≥0) * h)) inferInstance)
      {path | Codimension.gridExitIndex (exitTime D path) h horizon = k} := by
  cases k with
  | zero =>
    exact (show {path : Path (Ambient n) | Codimension.gridExitIndex (exitTime D path) h horizon ≤ 0} =
      {path | Codimension.gridExitIndex (exitTime D path) h horizon = 0} from
        by ext path; simp) ▸ measurableSet_gridExitIndex_le_past hD hh horizon 0
  | succ k =>
    have heq : {path : Path (Ambient n) | Codimension.gridExitIndex (exitTime D path) h horizon = k + 1} =
      {path | Codimension.gridExitIndex (exitTime D path) h horizon ≤ k + 1} \
        {path | Codimension.gridExitIndex (exitTime D path) h horizon ≤ k} := by
      ext path
      change Codimension.gridExitIndex (exitTime D path) h horizon = k + 1 ↔
        Codimension.gridExitIndex (exitTime D path) h horizon ≤ k + 1 ∧
          ¬ Codimension.gridExitIndex (exitTime D path) h horizon ≤ k
      omega
    rw [heq]
    apply (measurableSet_gridExitIndex_le_past hD hh horizon (k + 1)).diff
    have hst : (k : ℝ≥0) * h ≤ ((k + 1 : ℕ) : ℝ≥0) * h := by gcongr; omega
    exact pastValues_comap_mono hst _ (measurableSet_gridExitIndex_le_past hD hh horizon k)

end Harmonic
