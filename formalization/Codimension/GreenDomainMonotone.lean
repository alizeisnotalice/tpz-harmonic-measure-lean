module

public import Codimension.GreenInteriorSymmetry
public import Codimension.FrostmanZeroCenters
public import Codimension.RepairMass
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped ENNReal

namespace Codimension

/-- Domain monotonicity of the actual Green representative, almost
everywhere, directly from monotonicity of the killed occupation measure. -/
theorem ae_greenNewton_le_of_domain_subset {n : ℕ} (hn : 3 ≤ n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDU : D ⊆ U) (p : Ambient n) :
    ∀ᵐ x : Ambient n ∂volume, greenNewton D p x ≤ greenNewton U p x := by
  letI : IsFiniteMeasure (harmonicMeasure D p) :=
    ⟨(harmonicMeasure_apply_le_one D univ p hD).trans_lt ENNReal.one_lt_top⟩
  have hden :
      (fun x => ENNReal.ofReal (2 * greenNewton D p x)) ≤ᵐ[(volume : Measure (Ambient n))]
        (fun x => ENNReal.ofReal (2 * greenNewton U p x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    · exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_greenNewton D p))
    · intro A hA _
      rw [← killedOccupation_apply_greenNewton hn hD hDb hA p,
        ← killedOccupation_apply_greenNewton hn hU hUb hA p]
      exact (killedOccupation_mono p hDU) A
  filter_upwards [hden, greenNewton_nonneg_ae hn p hD hDb,
    greenNewton_nonneg_ae hn p hU hUb] with x hx hfx hgx
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ 2 * greenNewton U p x)).mp hx
  linarith

/-- The pointwise comparison used on the smaller punctured domain
in Proposition 2.4. -/
theorem greenNewton_le_of_domain_subset {n : ℕ} (hn : 3 ≤ n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDU : D ⊆ U) {p : Ambient n} (hp : p ∈ D) :
    ∀ x ∈ D \ {p}, greenNewton D p x ≤ greenNewton U p x := by
  let V := D \ {p}
  let f := greenNewton D p
  let g := greenNewton U p
  have hV : IsOpen V := hD.sdiff isClosed_singleton
  have hsub {E : Set (Ambient n)} (hE : IsOpen E) (hDE : D ⊆ E) :
      V ⊆ (frontier E ∪ {p})ᶜ := by
    rintro x ⟨hxD,hxp⟩ (hxF | hxP)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hE) hxF) (hDE hxD)
    · exact hxp hxP
  have hf : ContinuousOn f V := (continuousOn_greenNewton_off_frontier hn p hD hDb hp).mono
    (hsub hD Subset.rfl)
  have hg : ContinuousOn g V := (continuousOn_greenNewton_off_frontier hn p hU hUb (hDU hp)).mono
    (hsub hU hDU)
  have hae : (fun x => max (f x) (g x)) =ᵐ[(volume : Measure (Ambient n)).restrict V] g :=
    (ae_restrict_of_ae (ae_greenNewton_le_of_domain_subset hn hD hU hDb hUb hDU p)).mono
      fun _ h => max_eq_right h
  exact fun x hx => (le_max_left (f x) (g x)).trans_eq
    (Measure.eqOn_open_of_ae_eq hae hV (hf.sup hg) hg hx)

end Codimension
