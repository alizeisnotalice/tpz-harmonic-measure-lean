module
public import Codimension.TorusGreenShortLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace Codimension

def unitLatticeTile {d : Type*} (m : d → ℤ) : Set (d → ℝ) :=
  univ.pi fun i => Ioc (m i : ℝ) ((m i : ℝ)+1)

theorem measurableSet_unitLatticeTile {d : Type*} [Fintype d] (m : d → ℤ) :
    MeasurableSet (unitLatticeTile m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem iUnion_unitLatticeTile {d : Type*} :
    (⋃ m : d → ℤ, unitLatticeTile m) = univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  refine ⟨fun i => ⌈x i⌉-1,?_⟩
  intro i _
  have h₁ := Int.ceil_lt_add_one (x i)
  have h₂ := Int.le_ceil (x i)
  simp only [mem_Ioc,Int.cast_sub,Int.cast_one,sub_add_cancel]
  exact ⟨by linarith,h₂⟩

theorem pairwise_disjoint_unitLatticeTile {d : Type*} :
    Pairwise (fun m n : d → ℤ => Disjoint (unitLatticeTile m) (unitLatticeTile n)) := by
  classical
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hmn
  funext i
  obtain ⟨h₁,h₂⟩ := hx i (mem_univ i)
  obtain ⟨h₃,h₄⟩ := hy i (mem_univ i)
  rcases lt_trichotomy (m i) (n i) with h|h|h
  · have h₅ : (m i : ℝ)+1 ≤ (n i : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr h)
    linarith
  · exact h
  · have h₅ : (n i : ℝ)+1 ≤ (m i : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr h)
    linarith

theorem unitCubeMeasure_eq_volume_restrict {d : Type*} [Fintype d] :
    unitCubeMeasure d = (volume : Measure (d → ℝ)).restrict (unitLatticeTile 0) := by
  unfold unitCubeMeasure unitLatticeTile
  simp only [Pi.zero_apply,Int.cast_zero,zero_add]
  exact (Measure.restrict_pi_pi (fun _ : d => (volume : Measure ℝ)) (fun _ : d => Ioc (0:ℝ) 1)).symm

theorem unitLatticeTile_translation_preimage {d : Type*} (m : d → ℤ) :
    (fun x : d → ℝ => x + fun i => (m i : ℝ)) ⁻¹' unitLatticeTile m = unitLatticeTile 0 := by
  ext x
  simp only [unitLatticeTile,mem_preimage,mem_univ_pi,Pi.add_apply,Pi.zero_apply,Int.cast_zero,zero_add,mem_Ioc]
  constructor <;> intro h i <;> specialize h i <;> constructor <;> linarith [h.1,h.2]

theorem unitCubeMeasure_translate {d : Type*} [Fintype d] (m : d → ℤ) :
    (unitCubeMeasure d).map (fun x => x + fun i => (m i : ℝ)) =
      (volume : Measure (d → ℝ)).restrict (unitLatticeTile m) := by
  let a : d → ℝ := fun i => (m i : ℝ)
  let φ := fun x => x+a
  have hφ : Measurable φ := measurable_id.add measurable_const
  have hpre : φ ⁻¹' unitLatticeTile m = unitLatticeTile 0 :=
    unitLatticeTile_translation_preimage m
  have heq : (volume : Measure (d → ℝ)).map φ = volume :=
    map_add_right_eq_self volume a
  rw [unitCubeMeasure_eq_volume_restrict,← hpre]
  ext A hA
  rw [Measure.map_apply hφ hA,Measure.restrict_apply (hφ hA),Measure.restrict_apply hA,
    ← preimage_inter,← Measure.map_apply hφ (hA.inter (measurableSet_unitLatticeTile m)),heq]

/-- Full Euclidean integration decomposes into translates of the genuine
unit cube, using the same normalized local measure as the torus lift. -/
theorem integral_eq_tsum_lattice_unitCube {d V : Type*} [Fintype d] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (f : (d → ℝ) → V) (hf : Integrable f) :
    (∫ x, f x) = ∑' m : d → ℤ, ∫ x, f (x + fun i => (m i : ℝ)) ∂unitCubeMeasure d := by
  have hI : IntegrableOn f (⋃ m : d → ℤ, unitLatticeTile m) := by
    rw [iUnion_unitLatticeTile,integrableOn_univ]
    exact hf
  have h := integral_iUnion measurableSet_unitLatticeTile pairwise_disjoint_unitLatticeTile hI
  rw [iUnion_unitLatticeTile, setIntegral_univ] at h
  rw [h]
  apply tsum_congr
  intro m
  let a : d → ℝ := fun i => (m i : ℝ)
  have hφ : Measurable (fun x => x+a) := measurable_id.add measurable_const
  have hmap := unitCubeMeasure_translate m
  have hfi : AEStronglyMeasurable f ((unitCubeMeasure d).map (fun x => x+a)) := by
    rw [hmap]
    exact hf.aestronglyMeasurable.restrict
  rw [← hmap,integral_map hφ.aemeasurable hfi]

theorem integral_of_lattice_translation_eq {d V : Type*} [Fintype d] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (m : d → ℤ) (f : (d → ℝ) → V) (hf : Integrable f) :
    (∫ x, f (x + fun i => (m i : ℝ)) ∂unitCubeMeasure d) =
      ∫ x in unitLatticeTile m, f x := by
  let a : d → ℝ := fun i => (m i : ℝ)
  have hφ : Measurable (fun x => x+a) := measurable_id.add measurable_const
  have hmap := unitCubeMeasure_translate m
  have hfi : AEStronglyMeasurable f ((unitCubeMeasure d).map (fun x => x+a)) := by
    rw [hmap]
    exact hf.aestronglyMeasurable.restrict
  rw [← hmap,integral_map hφ.aemeasurable hfi]

theorem integrable_unitLattice_translate {d V : Type*} [Fintype d] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (m : d → ℤ) (f : (d → ℝ) → V) (hf : Integrable f) :
    Integrable (fun x => f (x + fun i => (m i : ℝ))) (unitCubeMeasure d) := by
  let a : d → ℝ := fun i => (m i : ℝ)
  have hφ : Measurable (fun x => x+a) := measurable_id.add measurable_const
  have hmap := unitCubeMeasure_translate m
  have hfi : Integrable f ((unitCubeMeasure d).map (fun x => x+a)) := by
    rw [hmap]; exact hf.restrict
  exact hfi.comp_measurable hφ

theorem summable_integral_norm_unitLattice_translate {d V : Type*} [Fintype d] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (f : (d → ℝ) → V) (hf : Integrable f) :
    Summable (fun m : d → ℤ => ∫ x, ‖f (x + fun i => (m i : ℝ))‖ ∂unitCubeMeasure d) := by
  have hI : IntegrableOn (fun x => ‖f x‖) (⋃ m : d → ℤ, unitLatticeTile m) := by
    rw [iUnion_unitLatticeTile,integrableOn_univ]
    exact hf.norm
  have h := hasSum_integral_iUnion measurableSet_unitLatticeTile pairwise_disjoint_unitLatticeTile hI
  apply h.summable.congr
  intro m
  let a : d → ℝ := fun i => (m i : ℝ)
  have hφ : Measurable (fun x => x+a) := measurable_id.add measurable_const
  have hmap := unitCubeMeasure_translate m
  have hfi : AEStronglyMeasurable (fun x => ‖f x‖)
      ((unitCubeMeasure d).map (fun x => x+a)) := by
    rw [hmap]
    exact hf.norm.aestronglyMeasurable.restrict
  rw [← hmap,integral_map hφ.aemeasurable hfi]

theorem integral_eq_cube_tsum_lattice_translate {d V : Type*} [Fintype d] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (f : (d → ℝ) → V) (hf : Integrable f) :
    (∫ x, f x) = ∫ x, ∑' m : d → ℤ, f (x + fun i => (m i : ℝ)) ∂unitCubeMeasure d := by
  rw [integral_eq_tsum_lattice_unitCube f hf]
  exact integral_tsum_of_summable_integral_norm (fun m => integrable_unitLattice_translate m f hf)
    (summable_integral_norm_unitLattice_translate f hf)

end Codimension
