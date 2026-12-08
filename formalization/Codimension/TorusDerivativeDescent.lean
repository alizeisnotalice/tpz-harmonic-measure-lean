module
public import Codimension.TorusGreenSmoothConvolution
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology

namespace Codimension

noncomputable def unitTorusSection (d : Type*) (x : UnitAddTorus d) : d → ℝ :=
  fun i => (AddCircle.measurableEquivIoc (1:ℝ) 0 (x i) : ℝ)

theorem measurable_unitTorusSection (d : Type*) :
    Measurable (unitTorusSection d) :=
  Measurable.of_eval fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc (1:ℝ) 0).measurable.comp (measurable_pi_apply i))

theorem unitTorusQuotient_unitTorusSection (d : Type*) (x : UnitAddTorus d) :
    unitTorusQuotient d (unitTorusSection d x) = x := by
  funext i
  exact AddCircle.coe_equivIoc (p := (1:ℝ)) (a := 0)

theorem unitTorusQuotient_eq_implies_lattice {d : Type*} (x y : d → ℝ)
    (h : unitTorusQuotient d x = unitTorusQuotient d y) :
    ∃ m : d → ℤ, x = y + fun i => (m i : ℝ) := by
  have hh (i : d) : ∃ m : ℤ, (m : ℝ) = x i-y i := by
    have hi : ((x i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
    have hz : ((x i-y i : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,hi,sub_self]
    obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hz
    exact ⟨m,by simpa using hm⟩
  choose m hm using hh
  refine ⟨m,funext fun i => ?_⟩
  change x i = y i + (m i : ℝ)
  linarith only [hm i]

theorem unitTorusQuotient_sub {d : Type*} (x y : d → ℝ) :
    unitTorusQuotient d (x-y) = unitTorusQuotient d x-unitTorusQuotient d y := by
  funext i
  change (((x i-y i : ℝ) : UnitAddCircle)) = (x i : UnitAddCircle)-(y i : UnitAddCircle)
  exact AddCircle.coe_sub (1:ℝ) (x i) (y i)

/-- Any measurable integer-periodic lift descends through a measurable
section; its values do not depend on the choice of representative. -/
theorem unitTorus_lift_of_periodic {d Y : Type*} [MeasurableSpace Y]
    (F : (d → ℝ) → Y) (hF : Measurable F)
    (hp : ∀ (x : d → ℝ) (m : d → ℤ), F (x + fun i => (m i : ℝ)) = F x) :
    ∃ f : UnitAddTorus d → Y, Measurable f ∧ ∀ x, f (unitTorusQuotient d x) = F x := by
  let f := F ∘ unitTorusSection d
  refine ⟨f,hF.comp (measurable_unitTorusSection d),?_⟩
  intro x
  obtain ⟨m,hm⟩ := unitTorusQuotient_eq_implies_lattice x
    (unitTorusSection d (unitTorusQuotient d x))
    (unitTorusQuotient_unitTorusSection d _).symm
  change F (unitTorusSection d (unitTorusQuotient d x)) = F x
  calc
    _ = F (unitTorusSection d (unitTorusQuotient d x) + fun i => (m i : ℝ)) :=
      (hp _ m).symm
    _ = F x := congrArg F hm.symm

theorem fderiv_preserves_translation_period
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E → Y) (hF : Differentiable ℝ F) (p : E)
    (hp : ∀ x, F (x+p) = F x) (x : E) :
    fderiv ℝ F (x+p) = fderiv ℝ F x := by
  have h := ((hF (x+p)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const p))
  have he : F ∘ (fun y => id y+p) = F := funext hp
  rw [he,ContinuousLinearMap.comp_id] at h
  exact h.unique (hF x).hasFDerivAt

end Codimension
