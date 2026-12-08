module
public import Codimension.TorusPeriodizedSource
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open scoped Topology ENNReal

noncomputable local instance torusCentralChartHaar : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusCentralChartProb : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

noncomputable def unitTorusCentralSection (n : ℕ) (x : UnitAddTorus (Fin n)) : Ambient n :=
  WithLp.toLp 2 fun i => (AddCircle.measurableEquivIoc (1:ℝ) (-1/2:ℝ) (x i) : ℝ)

def unitTorusCentralCube (n : ℕ) : Set (Ambient n) :=
  {x | ∀ i : Fin n, x i ∈ Ioc (-1/2:ℝ) (1/2:ℝ)}

theorem measurableSet_unitTorusCentralCube (n : ℕ) : MeasurableSet (unitTorusCentralCube n) := by
  have h : MeasurableSet (univ.pi fun _ : Fin n => Ioc (-1/2:ℝ) (1/2:ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  convert h.preimage (PiLp.volume_preserving_ofLp (ι:=Fin n)).measurable using 1
  ext x
  simp [unitTorusCentralCube]

theorem measurable_unitTorusCentralSection (n : ℕ) : Measurable (unitTorusCentralSection n) :=
  (PiLp.volume_preserving_toLp (ι:=Fin n)).measurable.comp
    (Measurable.of_eval fun i => measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc (1:ℝ) (-1/2:ℝ)).measurable.comp (measurable_pi_apply i)))

theorem unitTorusCentralSection_quotient {n : ℕ} {x : Ambient n}
    (hx : x ∈ unitTorusCentralCube n) :
    unitTorusCentralSection n (unitTorusQuotient _ (WithLp.ofLp x)) = x := by
  ext i
  have h : (x i) ∈ Ioc (-1/2:ℝ) ((-1/2:ℝ)+1) := by convert hx i using 2 <;> norm_num
  exact AddCircle.equivIoc_coe_of_mem h

theorem mem_unitTorusCentralCube_of_norm_lt {n : ℕ} {x : Ambient n} (h : ‖x‖ < 1/2) :
    x ∈ unitTorusCentralCube n := by
  intro i
  have hx := (PiLp.norm_apply_le x i).trans_lt h
  rw [Real.norm_eq_abs,abs_lt] at hx
  exact ⟨by linarith [hx.1],hx.2.le⟩

theorem measurePreserving_unitTorusQuotient_central (n : ℕ) :
    MeasurePreserving (fun x : Ambient n => unitTorusQuotient _ (WithLp.ofLp x))
      (volume.restrict (unitTorusCentralCube n)) (volume : Measure (UnitAddTorus (Fin n))) := by
  let T := univ.pi fun _ : Fin n => Ioc (-1/2:ℝ) (1/2:ℝ)
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hV : MeasurePreserving (WithLp.ofLp : Ambient n → (Fin n → ℝ))
      (volume.restrict (unitTorusCentralCube n)) (volume.restrict T) := by
    have h := (PiLp.volume_preserving_ofLp (ι:=Fin n)).restrict_preimage hT
    have he : unitTorusCentralCube n = (WithLp.ofLp : Ambient n → (Fin n → ℝ)) ⁻¹' T := by
      ext x
      simp [T,unitTorusCentralCube]
    rw [he]
    exact h
  have hQ : MeasurePreserving (unitTorusQuotient (Fin n)) (volume.restrict T)
      (volume : Measure (UnitAddTorus (Fin n))) := by
    have he := Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
      (fun _ => Ioc (-1/2:ℝ) (1/2:ℝ))
    change MeasurePreserving _ ((Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict T) _
    rw [he]
    change MeasurePreserving _ _ (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle)))
    apply measurePreserving_pi
    intro i
    change MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      ((volume : Measure ℝ).restrict (Ioc (-1/2:ℝ) (1/2:ℝ))) AddCircle.haarAddCircle
    have h := UnitAddCircle.measurePreserving_mk (-1/2:ℝ)
    convert h using 2 <;> norm_num [AddCircle.volume_eq_smul_haarAddCircle]
  exact hQ.comp hV

/-- Haar and Euclidean integration agree with centered representatives on
any test carried by the open norm half-ball. -/
theorem integral_unitTorusCentralSection {n : ℕ} (f : Ambient n → ℝ) (hf : Measurable f)
    (h₀ : ∀ x ∉ unitTorusCentralCube n, f x = 0) :
    (∫ u, f (unitTorusCentralSection n u)) = ∫ x, f x := by
  let q (x : Ambient n) := unitTorusQuotient (Fin n) (WithLp.ofLp x)
  let T := unitTorusCentralCube n
  have hQ := measurePreserving_unitTorusQuotient_central n
  have hm : Measurable (f ∘ unitTorusCentralSection n) :=
    hf.comp (measurable_unitTorusCentralSection n)
  have hs : MeasurableSet T := measurableSet_unitTorusCentralCube n
  calc
    _ = ∫ x in T, f (unitTorusCentralSection n (q x)) := by
      conv_lhs => rw [← hQ.map_eq]
      exact integral_map hQ.measurable.aemeasurable hm.aestronglyMeasurable
    _ = ∫ x in T, f x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) hs] with x hx
      change f (unitTorusCentralSection n (unitTorusQuotient _ (WithLp.ofLp x))) = f x
      rw [unitTorusCentralSection_quotient hx]
    _ = _ := by
      rw [← integral_indicator hs]
      congr 1
      funext x
      classical
      by_cases hx : x ∈ T
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx,h₀ x hx]

theorem lintegral_unitTorusCentralSection {n : ℕ} (f : Ambient n → ℝ≥0∞) (hf : Measurable f)
    (h₀ : ∀ x ∉ unitTorusCentralCube n, f x = 0) :
    (∫⁻ u, f (unitTorusCentralSection n u)) = ∫⁻ x, f x := by
  let q (x : Ambient n) := unitTorusQuotient (Fin n) (WithLp.ofLp x)
  let T := unitTorusCentralCube n
  have hQ := measurePreserving_unitTorusQuotient_central n
  have hm : Measurable (f ∘ unitTorusCentralSection n) :=
    hf.comp (measurable_unitTorusCentralSection n)
  have hs : MeasurableSet T := measurableSet_unitTorusCentralCube n
  calc
    _ = ∫⁻ x in T, f (unitTorusCentralSection n (q x)) := by
      conv_lhs => rw [← hQ.map_eq]
      exact lintegral_map hm hQ.measurable
    _ = ∫⁻ x in T, f x := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) hs] with x hx
      change f (unitTorusCentralSection n (unitTorusQuotient _ (WithLp.ofLp x))) = f x
      rw [unitTorusCentralSection_quotient hx]
    _ = _ := by
      rw [← lintegral_indicator hs]
      congr 1
      funext x
      classical
      by_cases hx : x ∈ T
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx,h₀ x hx]

end Codimension
