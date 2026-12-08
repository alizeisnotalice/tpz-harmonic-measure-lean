module

public import Codimension.GreenInteriorSymmetry
public import Codimension.RegularFrostmanCenter
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic
open scoped ENNReal

namespace Codimension

/-- The actual Green representative vanishes at every regular Frostman
center; interior reciprocity is a theorem rather than a premise. -/
theorem greenNewton_eq_zero_of_regular_frostman {n : ℕ}
    (hn : 3 ≤ n) {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p z : Ambient n} (hp : p ∈ D) (hz : z ∈ frontier D) (hreg : RegularExitAt D z)
    {s K r₀ : ℝ} (hs : (n : ℝ) - 2 < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hcenter : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      harmonicMeasure D p (Metric.ball z r) ≤ ENNReal.ofReal (K * r ^ s)) :
    greenNewton D p z = 0 :=
  greenNewton_eq_zero_of_regular_frostman_of_symm hn hD hDb hp hz hreg
    (fun _ hx _ => greenNewton_symm hn hD hDb hp hx) hs hK hr₀ hcenter

/-- Uniform Green decay near a compact set of regular Frostman centers,
without an extra symmetry premise. -/
theorem exists_greenNewton_decay_infDist_of_regular_frostman {n : ℕ}
    (hn : 3 ≤ n) {D E : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hE : IsCompact E) (hEn : E.Nonempty) {p : Ambient n} (hp : p ∈ D)
    (hfront : E ⊆ frontier D) (hregular : ∀ z ∈ E, RegularExitAt D z)
    {s K r₀ r : ℝ}
    (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrF : r ≤ r₀/4)
    (hsep : ∀ z ∈ E, 2*r ≤ ‖z-p‖)
    (hcenter : ∀ z ∈ E, ∀ t : ℝ, 0 < t → t ≤ r₀ →
      harmonicMeasure D p (Metric.ball z t) ≤ ENNReal.ofReal (K * t ^ s)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᵐ x : Ambient n ∂volume, Metric.infDist x E < r →
        greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ))) ∧
      ∀ x ∈ D, Metric.infDist x E < r →
        greenNewton D p x ≤ C * (Metric.infDist x E)^(s+2-(n : ℝ)) :=
  exists_greenNewton_decay_infDist_of_regular_frostman_of_symm hn hD hDb hE hEn hp
    hfront hregular (fun _ hx _ => greenNewton_symm hn hD hDb hp hx)
    hs₀ hs₁ hK hr₀ hr hr₁ hrF hsep hcenter

end Codimension
