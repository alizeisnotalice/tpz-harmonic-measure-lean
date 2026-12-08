module
public import Codimension.TorusCompactPeriodization
public import Codimension.TorusLatticeFundamental
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter

noncomputable local instance sourceHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace Codimension

/-- The actual periodized density, represented without selecting any
arbitrary representative of a locally integrable function. -/
noncomputable def torusPeriodizedSource {n : ℕ} (F : Ambient n → ℝ)
    (x : UnitAddTorus (Fin n)) : ℝ :=
  unitPeriodize F (WithLp.toLp 2 (unitTorusSection (Fin n) x))

theorem torusPeriodizedSource_lift {n : ℕ} (F : Ambient n → ℝ) (x : Ambient n) :
    torusPeriodizedSource F (unitTorusQuotient _ (WithLp.ofLp x)) = unitPeriodize F x := by
  obtain ⟨m,hm⟩ := unitTorusQuotient_eq_implies_lattice (WithLp.ofLp x)
    (unitTorusSection (Fin n) (unitTorusQuotient _ (WithLp.ofLp x)))
    ((unitTorusQuotient_unitTorusSection _ _).symm)
  have hx : x = WithLp.toLp 2 (unitTorusSection (Fin n) (unitTorusQuotient _ (WithLp.ofLp x)))
      + torusLatticeVec m := by
    ext i
    exact congrFun hm i
  unfold torusPeriodizedSource
  conv_rhs => rw [hx]
  exact (unitPeriodize_periodic F _ m).symm

theorem measurable_torusPeriodizedSource {n : ℕ} (F : Ambient n → ℝ)
    (hF : ContDiff ℝ 0 F) (R : ℝ) (hR : ∀ x, R < ‖x‖ → F x = 0) :
    Measurable (torusPeriodizedSource F) := by
  exact ((contDiff_unitPeriodize F hF R hR).continuous.measurable.comp
    (PiLp.volume_preserving_toLp (ι:=Fin n)).measurable).comp (measurable_unitTorusSection _)

/-- Integration against a measurable observation on the quotient agrees with
integration of its periodic lift against the Euclidean density when the
Euclidean product is integrable. The test may have an integrable singularity. -/
theorem integral_torusPeriodizedSource_mul {n : ℕ} (F : Ambient n → ℝ)
    (hFc : ContDiff ℝ 0 F) (R : ℝ) (hR : ∀ x, R < ‖x‖ → F x = 0)
    (g : UnitAddTorus (Fin n) → ℝ) (hg : Measurable g)
    (hI : Integrable (fun x : Ambient n => F x * g (unitTorusQuotient _ (WithLp.ofLp x)))) :
    (∫ x, torusPeriodizedSource F x * g x) =
      ∫ x : Ambient n, F x * g (unitTorusQuotient _ (WithLp.ofLp x)) := by
  let A (x : Fin n → ℝ) := F (WithLp.toLp 2 x)
  let H (x : Fin n → ℝ) := A x * g (unitTorusQuotient _ x)
  have hH : Integrable H :=
    (PiLp.volume_preserving_toLp (ι:=Fin n)).integrable_comp_of_integrable hI
  have hQ := measurePreserving_unitTorusQuotient (Fin n)
  have hV := PiLp.volume_preserving_ofLp (ι:=Fin n)
  have ht : Measurable (fun x => torusPeriodizedSource F x * g x) :=
    (measurable_torusPeriodizedSource F hFc R hR).mul hg
  calc
    _ = ∫ x, torusPeriodizedSource F (unitTorusQuotient _ x) * g (unitTorusQuotient _ x)
        ∂unitCubeMeasure (Fin n) := by
      conv_lhs => rw [← hQ.map_eq]
      exact integral_map hQ.measurable.aemeasurable ht.aestronglyMeasurable
    _ = ∫ x, ∑' m : Fin n → ℤ, H (x + fun i => (m i : ℝ)) ∂unitCubeMeasure (Fin n) := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      have hl := torusPeriodizedSource_lift F (WithLp.toLp 2 x)
      change torusPeriodizedSource F (unitTorusQuotient _ x) =
        unitPeriodize F (WithLp.toLp 2 x) at hl
      dsimp only
      rw [hl]
      simp only [H,unitTorusQuotient_add_lattice,tsum_mul_right,unitPeriodize]
      rfl
    _ = ∫ x, H x := (integral_eq_cube_tsum_lattice_translate H hH).symm
    _ = _ := by
      conv_lhs => rw [← hV.map_eq]
      apply integral_map hV.measurable.aemeasurable
      rw [hV.map_eq]
      exact hH.aestronglyMeasurable

theorem integral_torusPeriodizedSource {n : ℕ} (F : Ambient n → ℝ) (hF : Integrable F)
    (hFc : ContDiff ℝ 0 F) (R : ℝ) (hR : ∀ x, R < ‖x‖ → F x = 0) :
    (∫ x, torusPeriodizedSource F x) = ∫ x, F x := by
  have hI : Integrable (fun x : Ambient n => F x * 1) := by simpa using hF
  simpa using integral_torusPeriodizedSource_mul F hFc R hR (fun _ => 1)
    measurable_const hI

theorem torusLatticeVec_sub {n : ℕ} (p q : Fin n → ℤ) :
    torusLatticeVec (p-q) = torusLatticeVec p - torusLatticeVec q := by
  ext i
  exact Int.cast_sub _ _

/-- No two translates of a ball of radius less than one-half can contribute
to its periodization. Thus no factor is lost in the pointwise density bound. -/
theorem unitPeriodize_mem_Icc {n : ℕ} (F : Ambient n → ℝ) {R B : ℝ}
    (hRlt : R < 1/2) (hB : 0 ≤ B) (hR : ∀ z, R < ‖z‖ → F z = 0)
    (hF : ∀ z, F z ∈ Icc 0 B) (x : Ambient n) :
    unitPeriodize F x ∈ Icc 0 B := by
  classical
  by_cases hex : ∃ m : Fin n → ℤ, F (x+torusLatticeVec m) ≠ 0
  · obtain ⟨m,hm⟩ := hex
    unfold unitPeriodize
    rw [tsum_eq_single m]
    · exact hF _
    · intro j hj
      by_contra hj'
      have h₁ : ‖x+torusLatticeVec j‖ ≤ R := le_of_not_gt (mt (hR _) hj')
      have h₂ : ‖x+torusLatticeVec m‖ ≤ R := le_of_not_gt (mt (hR _) hm)
      have hh := one_le_norm_lattice_nonzero (sub_ne_zero.mpr hj)
      change 1 ≤ ‖torusLatticeVec (j-m)‖ at hh
      rw [torusLatticeVec_sub] at hh
      have h := norm_sub_le (x+torusLatticeVec j) (x+torusLatticeVec m)
      rw [add_sub_add_left_eq_sub] at h
      linarith
  · push_neg at hex
    change (∑' m : Fin n → ℤ, F (x+torusLatticeVec m)) ∈ Icc 0 B
    simp [hex,hB]

end Codimension
