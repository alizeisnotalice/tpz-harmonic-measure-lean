module

public import Codimension.RepairMass
public import Codimension.RetainedCompact
import Mathlib.Tactic

@[expose] public section

/-! The exact summable-loss and positive-limit passage in TPZ v1.0 §2.2.
The existence of the regular compact selection and its single-stage Green
comparison are deliberately kept separate. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Codimension

/-- Given the selected compacts, carry out the final passage in Theorem 2.1
using the actual finite-exit harmonic masses. -/
theorem geometric_coefficient_of_retained_compacts {n : ℕ}
    (D K : ℕ → Set (Harmonic.Ambient n)) (ν : Measure (Harmonic.Ambient n))
    (p : Harmonic.Ambient n) {a C : ℝ}
    (ho : ∀ j, IsOpen (D j)) (hD : Monotone D) (hK : ∀ j, IsCompact (K j))
    (hKnested : Antitone K)
    (hout : ∀ j, K j ⊆ (D j)ᶜ)
    (hloss : (∑' j, ν (K j \ K (j + 1))) < ν (K 0))
    (hdom : ν.restrict (K 0) ≤ Harmonic.harmonicMeasure (D 0) p)
    (hstage : ∀ j,
      a * (Harmonic.harmonicMeasure (D j) p (⋂ i, K i)).toReal ≤
        C * (Harmonic.harmonicMeasure (D (j + 1)) p (⋂ i, K i)).toReal) :
    a ≤ C := by
  let F := ⋂ j, K j
  have hF : MeasurableSet F := MeasurableSet.iInter fun j => (hK j).isClosed.measurableSet
  have hFout (j : ℕ) : F ⊆ (D j)ᶜ := by
    intro x hx
    exact hout j (mem_iInter.mp hx j)
  have hi := (exists_compact_iInter_pos_of_summable_losses ν K hK hKnested hloss).2
  have hdomF := retained_mass_le_of_restrict_le ν (Harmonic.harmonicMeasure (D 0) p)
    F (K 0) hF (iInter_subset K 0) hdom
  have hb := harmonicMeasure_apply_le_one (D 0) F p (ho 0)
  have hpos : 0 < (Harmonic.harmonicMeasure (D 0) p F).toReal :=
    ENNReal.toReal_pos (hi.trans_le hdomF).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top hb)
  obtain ⟨L, hL, hlim⟩ := retainedMass_tendsto_of_nested D F p ho hD hF hFout hpos
  exact coefficient_le_of_successive_mass_bound hlim hL (Eventually.of_forall hstage)

end Codimension
