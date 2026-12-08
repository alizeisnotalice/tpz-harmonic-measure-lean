module
public import Codimension.TorusDerivativeDescent
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ENNReal

noncomputable local instance torusGreenActualRieszHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusGreenActualRieszHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

local notation "ActualHessian" d => (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d →L[ℝ] ℂ)
noncomputable local instance torusActualRieszHessianGroup {d : Type*} [Fintype d] :
    NormedAddCommGroup (ActualHessian d) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance torusActualRieszHessianSpaceC {d : Type*} [Fintype d] :
    NormedSpace ℂ (ActualHessian d) := ContinuousLinearMap.toNormedSpace

theorem torusGreenLiftConvolution_eq_torus_of_lift {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (F : EuclideanSpace ℝ d → ℂ)
    (hF : ∀ x : d → ℝ, f (unitTorusQuotient d x) = F (WithLp.toLp 2 x))
    (x : EuclideanSpace ℝ d) :
    torusGreenLiftConvolution F x = torusGreenConvolution f (unitTorusQuotient d (WithLp.ofLp x)) := by
  unfold torusGreenLiftConvolution torusGreenConvolution
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have h := hF (WithLp.ofLp x-y)
  rw [unitTorusQuotient_sub] at h
  have he : (WithLp.toLp 2 (WithLp.ofLp x-y) : EuclideanSpace ℝ d) =
      x-WithLp.toLp 2 y := rfl
  rw [he] at h
  exact congrArg (fun a => torusGreenDensityOnCube y * a) h.symm

/-- Periodic Green convolution and its two directional derivatives admit
bounded measurable representatives on the torus, with actual derivative
identities on the Euclidean lift. -/
theorem torusGreenConvolution_actual_derivative_reps {n : ℕ}
    (f : UnitAddTorus (Fin (n+1)) → ℂ) (F : EuclideanSpace ℝ (Fin (n+1)) → ℂ)
    (hF : ∀ x : Fin (n+1) → ℝ, f (unitTorusQuotient _ x) = F (WithLp.toLp 2 x))
    (hC : ContDiff ℝ 2 F) (C : ℝ)
    (hb : ∀ z, ‖F z‖ ≤ C ∧ ‖fderiv ℝ F z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C)
    (i j : Fin (n+1)) :
    let G := torusGreenLiftConvolution F
    let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
    ∃ g d h : UnitAddTorus (Fin (n+1)) → ℂ, ∃ B : ℝ,
      Measurable g ∧ Measurable d ∧ Measurable h ∧
      (∀ x, ‖g x‖ ≤ B ∧ ‖d x‖ ≤ B ∧ ‖h x‖ ≤ B) ∧
      g = torusGreenConvolution f ∧
      (∀ x : Fin (n+1) → ℝ, g (unitTorusQuotient _ x) = G (WithLp.toLp 2 x)) ∧
      (∀ x : Fin (n+1) → ℝ, d (unitTorusQuotient _ x) =
        fderiv ℝ G (WithLp.toLp 2 x) (e j)) ∧
      (∀ x : Fin (n+1) → ℝ, h (unitTorusQuotient _ x) =
        fderiv ℝ (fderiv ℝ G) (WithLp.toLp 2 x) (e i) (e j)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin (n+1))
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let G := torusGreenLiftConvolution F
  let ν := unitCubeMeasure (Fin (n+1))
  let K := torusGreenDensityOnCube (d := Fin (n+1))
  let z (x : E) (y : Fin (n+1) → ℝ) := x-WithLp.toLp 2 y
  let D (x : E) := fderiv ℝ G x (e j)
  let H (x : E) := fderiv ℝ (fderiv ℝ G) x (e i) (e j)
  have hK : Integrable K ν := torusGreenDensityOnCube_integrable
  have hZ (x : E) : Continuous (z x) := continuous_const.sub (PiLp.continuous_toLp 2 _)
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := ((contDiff_succ_iff_fderiv (n := 1)).mp hC).2.2
  have hD2F : Continuous (fderiv ℝ (fderiv ℝ F)) := hDF.continuous_fderiv (by norm_num)
  have hD (x : E) := (torusGreenLiftConvolution_hasFDerivAt_twice F hC C hb x).1
  have hH (x : E) := (torusGreenLiftConvolution_hasFDerivAt_twice F hC C hb x).2
  have hGdiff : Differentiable ℝ G := fun x => (hD x).differentiableAt
  have hDGdiff : Differentiable ℝ (fderiv ℝ G) := fun x => (hH x).differentiableAt
  have hMeasG : Measurable (fun x : Fin (n+1) → ℝ => G (WithLp.toLp 2 x)) :=
    (hGdiff.continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hMeasD : Measurable (fun x : Fin (n+1) → ℝ => D (WithLp.toLp 2 x)) :=
    ((apply ℝ ℂ (e j)).continuous.comp (hDGdiff.continuous.comp (PiLp.continuous_toLp 2 _))).measurable
  have hMeasH : Measurable (fun x : Fin (n+1) → ℝ => H (WithLp.toLp 2 x)) := by
    let ev : (E →L[ℝ] E →L[ℝ] ℂ) →L[ℝ] ℂ := (apply ℝ ℂ (e j)).comp (apply ℝ (E →L[ℝ] ℂ) (e i))
    change Measurable (fun x : Fin (n+1) → ℝ => ev (fderiv ℝ (fderiv ℝ G) (WithLp.toLp 2 x)))
    exact ev.continuous.measurable.comp ((measurable_fderiv ℝ (fderiv ℝ G)).comp (PiLp.continuous_toLp 2 _).measurable)
  have hpG (p : Fin (n+1) → ℤ) (x : E) : G (x+WithLp.toLp 2 (fun i => (p i : ℝ))) = G x := by
    unfold G
    rw [torusGreenLiftConvolution_eq_torus_of_lift f F hF,torusGreenLiftConvolution_eq_torus_of_lift f F hF]
    exact congrArg (torusGreenConvolution f) (unitTorusQuotient_add_lattice (WithLp.ofLp x) p)
  have hpD (p : Fin (n+1) → ℤ) (x : E) :
      fderiv ℝ G (x+WithLp.toLp 2 (fun i => (p i : ℝ))) = fderiv ℝ G x :=
    fderiv_preserves_translation_period G hGdiff _ (hpG p) x
  have hpH (p : Fin (n+1) → ℤ) (x : E) :
      fderiv ℝ (fderiv ℝ G) (x+WithLp.toLp 2 (fun i => (p i : ℝ))) = fderiv ℝ (fderiv ℝ G) x :=
    fderiv_preserves_translation_period (fderiv ℝ G) hDGdiff _ (hpD p) x
  obtain ⟨g,hg,hgE⟩ := unitTorus_lift_of_periodic _ hMeasG (fun x p => hpG p (WithLp.toLp 2 x))
  obtain ⟨d,hd,hdE⟩ := unitTorus_lift_of_periodic _ hMeasD (fun x p =>
    congrArg (fun A : E →L[ℝ] ℂ => A (e j)) (hpD p (WithLp.toLp 2 x)))
  obtain ⟨h,hh,hhE⟩ := unitTorus_lift_of_periodic _ hMeasH (fun x p =>
    congrArg (fun A : E →L[ℝ] E →L[ℝ] ℂ => A (e i) (e j)) (hpH p (WithLp.toLp 2 x)))
  let B := ∫ y, ‖K y‖*C ∂ν
  refine ⟨g,d,h,B,hg,hd,hh,?_,?_,hgE,hdE,hhE⟩
  · intro u
    let x := unitTorusSection (Fin (n+1)) u
    rw [← unitTorusQuotient_unitTorusSection _ u,hgE,hdE,hhE]
    let y : E := WithLp.toLp 2 x
    have hG (w : E) : ‖G w‖ ≤ B := by
      apply (norm_integral_le_integral_norm _).trans
      have hM : Integrable (fun v => K v * F (z w v)) ν :=
        (hK.norm.mul_const C).mono' (hK.aestronglyMeasurable.mul
          ((hC.continuous.comp (hZ w)).aestronglyMeasurable)) (ae_of_all _ fun v =>
            (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hb _).1 (norm_nonneg _)))
      exact integral_mono_ae hM.norm (hK.norm.mul_const C) (ae_of_all _ fun v =>
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hb _).1 (norm_nonneg _)))
    change ‖G y‖ ≤ B ∧ ‖D y‖ ≤ B ∧ ‖H y‖ ≤ B
    have hDb : ‖fderiv ℝ G y‖ ≤ B := by
      rw [(hD y).fderiv]
      apply (norm_integral_le_integral_norm _).trans
      have he (v : Fin (n+1) → ℝ) : ‖K v • fderiv ℝ F (z y v)‖ ≤ ‖K v‖*C :=
        (opNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _).2.1 (norm_nonneg _))
      have hi := (hK.norm.mul_const C).mono' (hK.aestronglyMeasurable.smul
        ((hDF.continuous.comp (hZ y)).aestronglyMeasurable)) (ae_of_all _ he)
      exact integral_mono_ae hi.norm (hK.norm.mul_const C) (ae_of_all _ he)
    have hHb : ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ B := by
      rw [(hH y).fderiv]
      apply (norm_integral_le_integral_norm _).trans
      have he (v : Fin (n+1) → ℝ) : ‖K v • fderiv ℝ (fderiv ℝ F) (z y v)‖ ≤ ‖K v‖*C :=
        (opNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _).2.2 (norm_nonneg _))
      have hi := (hK.norm.mul_const C).mono' (hK.aestronglyMeasurable.smul
        ((hD2F.comp (hZ y)).aestronglyMeasurable)) (ae_of_all _ he)
      exact integral_mono_ae hi.norm (hK.norm.mul_const C) (ae_of_all _ he)
    exact ⟨hG y,((le_opNorm _ _).trans_eq (by rw [e.norm_eq_one,mul_one])).trans hDb,
      ((le_opNorm _ _).trans_eq (by rw [e.norm_eq_one,mul_one])).trans
        (((le_opNorm _ _).trans_eq (by rw [e.norm_eq_one,mul_one])).trans hHb)⟩
  · funext u
    let x := unitTorusSection (Fin (n+1)) u
    calc
      g u = G (WithLp.toLp 2 x) := by rw [← unitTorusQuotient_unitTorusSection _ u,hgE]
      _ = _ := by unfold G; rw [torusGreenLiftConvolution_eq_torus_of_lift f F hF,WithLp.ofLp_toLp,
        unitTorusQuotient_unitTorusSection]

theorem mFourierCoeff_memLp_toLp_eq {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (hf : MemLp f 2 volume) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (hf.toLp f) k = UnitAddTorus.mFourierCoeff f k := by
  unfold UnitAddTorus.mFourierCoeff
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => congrArg
    (fun z : ℂ => UnitAddTorus.mFourier (-k) x • z) hx)

/-- The genuine mixed Hessian of the smooth Green convolution equals the
Riesz multiplier in L² with the manuscript's negative-Hessian convention. -/
theorem torusGreenConvolution_actual_negative_Hessian_eq_Riesz {n : ℕ}
    (f : UnitAddTorus (Fin (n+1)) → ℂ) (hf : Measurable f)
    (F : EuclideanSpace ℝ (Fin (n+1)) → ℂ)
    (hF : ∀ x : Fin (n+1) → ℝ, f (unitTorusQuotient _ x) = F (WithLp.toLp 2 x))
    (hC : ContDiff ℝ 2 F) (C : ℝ)
    (hb : ∀ z, ‖F z‖ ≤ C ∧ ‖fderiv ℝ F z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C)
    (i j : Fin (n+1)) :
    let G := torusGreenLiftConvolution F
    let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
    ∀ hLp : MemLp f 2 volume,
    ∃ h : UnitAddTorus (Fin (n+1)) → ℂ, ∃ hh : MemLp h 2 volume,
      (∀ x : Fin (n+1) → ℝ, h (unitTorusQuotient _ x) =
        -fderiv ℝ (fderiv ℝ G) (WithLp.toLp 2 x) (e i) (e j)) ∧
      hh.toLp h = unitAddTorusFourierMultiplier (torusRieszSymbol i j)
        (norm_torusRieszSymbol_le_one i j) (hLp.toLp f) := by
  dsimp only
  intro hLp
  let G := torusGreenLiftConvolution F
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let q := unitTorusQuotient (Fin (n+1))
  obtain ⟨g,d,h,B,hg,hd,hh,hB,hEq,hgEq,hdEq,hhEq⟩ :=
    torusGreenConvolution_actual_derivative_reps f F hF hC C hb i j
  have hbF (x : UnitAddTorus (Fin (n+1))) : ‖f x‖ ≤ C := by
    let y := unitTorusSection (Fin (n+1)) x
    calc
      _ = ‖f (q y)‖ := congrArg (fun v => ‖f v‖) (unitTorusQuotient_unitTorusSection _ x).symm
      _ = ‖F (WithLp.toLp 2 y)‖ := congrArg norm (hF y)
      _ ≤ _ := (hb _).1
  have hG (y : Fin n → ℝ) (s : ℝ) (_ : s ∈ Icc 0 1) :
      HasDerivAt (fun u => g (q (j.insertNth u y))) (d (q (j.insertNth s y))) s := by
    simp_rw [q,hgEq,hdEq]
    have h := (torusGreenLiftConvolution_hasFDerivAt_twice F hC C hb
      (WithLp.toLp 2 (j.insertNth s y))).1
    rw [h.fderiv]
    exact h.comp_hasDerivAt s (hasDerivAt_toLp_insertNth j y s)
  have hD (y : Fin n → ℝ) (s : ℝ) (_ : s ∈ Icc 0 1) :
      HasDerivAt (fun u => d (q (i.insertNth u y))) (h (q (i.insertNth s y))) s := by
    simp_rw [q,hdEq,hhEq]
    have h₂ := (torusGreenLiftConvolution_hasFDerivAt_twice F hC C hb
      (WithLp.toLp 2 (i.insertNth s y))).2
    let ev : (EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] ℂ) →L[ℝ] ℂ := apply ℝ ℂ (e j)
    have hv := h₂.comp_hasDerivAt s (hasDerivAt_toLp_insertNth i y s)
    have h := ev.hasFDerivAt.comp_hasDerivAt s hv
    rw [h₂.fderiv]
    exact h
  have hNg : MemLp (fun x => -h x) 2 volume :=
    MemLp.of_bound hh.neg.aestronglyMeasurable B (ae_of_all _ fun x => by simpa using (hB x).2.2)
  have hgLp : MemLp g 2 volume :=
    MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun x => (hB x).1)
  refine ⟨fun x => -h x,hNg,fun x => congrArg Neg.neg (hhEq x),?_⟩
  apply torusGreen_negativeMixedHessian_eq_Riesz_of_coefficients (g := hgLp.toLp g)
  · intro k
    rw [mFourierCoeff_memLp_toLp_eq,mFourierCoeff_memLp_toLp_eq,hEq]
    exact mFourierCoeff_torusGreenConvolution f hf C hbF k
  · intro k
    rw [mFourierCoeff_memLp_toLp_eq,mFourierCoeff_memLp_toLp_eq]
    have hm := mFourierCoeff_of_cube_mixed_derivatives i j g d h hg hd hh B hB hG hD k
    have hn : UnitAddTorus.mFourierCoeff (fun x => -h x) k = -UnitAddTorus.mFourierCoeff h k := by
      unfold UnitAddTorus.mFourierCoeff
      simp only [smul_neg,integral_neg]
    rw [hn,hm,neg_mul,neg_neg]

end Codimension
