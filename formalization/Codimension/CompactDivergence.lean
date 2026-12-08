module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Codimension.Statements
import Mathlib.Tactic

@[expose] public section

/-! A zero-flux divergence theorem for functions vanishing on a box boundary. -/

open MeasureTheory Set
open scoped Laplacian RealInnerProductSpace

namespace Codimension

theorem integral_divergence_box_eq_zero
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (f : Fin (n + 1) → (Fin (n + 1) → ℝ) → E)
    (f' : Fin (n + 1) → (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) →L[ℝ] E)
    (hcont : ∀ i, ContinuousOn (f i) (Icc a b))
    (hderiv : ∀ x ∈ pi univ (fun i => Ioo (a i) (b i)), ∀ i,
      HasFDerivAt (f i) (f' i x) x)
    (hint : IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1)) (Icc a b))
    (hfront : ∀ i x, f i (Fin.insertNth i (b i) x) = 0)
    (hback : ∀ i x, f i (Fin.insertNth i (a i) x) = 0) :
    (∫ x in Icc a b, ∑ i, f' i x (Pi.single i 1)) = 0 := by
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b hle f f' ∅ countable_empty
    hcont (fun x hx i => hderiv x hx.1 i) hint]
  simp_rw [hfront, hback]
  simp

/-- A box zero-flux formula globalizes as soon as the divergence vanishes
outside that box.  This is the form used for compactly supported cutoffs. -/
theorem integral_divergence_eq_zero_of_vanish_off_box
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (f : Fin (n + 1) → (Fin (n + 1) → ℝ) → E)
    (f' : Fin (n + 1) → (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) →L[ℝ] E)
    (hcont : ∀ i, ContinuousOn (f i) (Icc a b))
    (hderiv : ∀ x ∈ pi univ (fun i => Ioo (a i) (b i)), ∀ i,
      HasFDerivAt (f i) (f' i x) x)
    (hint : IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1)) (Icc a b))
    (hfront : ∀ i x, f i (Fin.insertNth i (b i) x) = 0)
    (hback : ∀ i x, f i (Fin.insertNth i (a i) x) = 0)
    (houtside : ∀ x, x ∉ Icc a b → ∑ i, f' i x (Pi.single i 1) = 0) :
    (∫ x, ∑ i, f' i x (Pi.single i 1)) = 0 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtside]
  exact integral_divergence_box_eq_zero a b hle f f' hcont hderiv hint hfront hback

/-- A compactly supported `C²` function has zero integrated coordinate trace
on every box whose boundary misses the support of its gradient.  The trace is
written with coordinate derivatives so it can be identified with a Laplacian
by `laplacian_eq_iteratedFDeriv_orthonormalBasis`. -/
theorem integral_coordinate_hessian_box_eq_zero
    {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (hfront : ∀ i x, fderiv ℝ H (Fin.insertNth i (b i) x) (Pi.single i 1) = 0)
    (hback : ∀ i x, fderiv ℝ H (Fin.insertNth i (a i) x) (Pi.single i 1) = 0) :
    (∫ x in Icc a b, ∑ i,
      fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x (Pi.single i 1)) = 0 := by
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun i x => fderiv ℝ H x (Pi.single i 1)
  let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun i x => fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x
  have hpartial (i : Fin (n + 1)) :
      ContDiff ℝ 1 (fun x => fderiv ℝ H x (Pi.single i 1)) :=
    (hH.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  have hcont : ∀ i, ContinuousOn (f i) (Icc a b) := fun i =>
    (hpartial i).continuous.continuousOn
  have hderiv : ∀ x ∈ pi univ (fun i => Ioo (a i) (b i)), ∀ i,
      HasFDerivAt (f i) (f' i x) x := by
    intro x _ i
    exact (hpartial i).differentiable_one.differentiableAt.hasFDerivAt
  have hint : IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1)) (Icc a b) := by
    have hcont' : Continuous (fun x => ∑ i, f' i x (Pi.single i 1)) := by
      apply continuous_finsetSum Finset.univ
      intro i _
      exact ((hpartial i).continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)
    exact hcont'.continuousOn.integrableOn_compact isCompact_Icc
  change (∫ x in Icc a b, ∑ i, f' i x (Pi.single i 1)) = 0
  apply integral_divergence_box_eq_zero a b hle f f' hcont hderiv hint
  · intro i x
    exact hfront i x
  · intro i x
    exact hback i x

/-- The global coordinate trace has zero integral whenever it is supported in
a box and the gradient has zero normal coordinate traces on that box. -/
theorem integral_coordinate_hessian_eq_zero_of_vanish_off_box
    {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (H : (Fin (n + 1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (hfront : ∀ i x, fderiv ℝ H (Fin.insertNth i (b i) x) (Pi.single i 1) = 0)
    (hback : ∀ i x, fderiv ℝ H (Fin.insertNth i (a i) x) (Pi.single i 1) = 0)
    (houtside : ∀ x, x ∉ Icc a b → ∑ i,
      fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x (Pi.single i 1) = 0) :
    (∫ x, ∑ i,
      fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x (Pi.single i 1)) = 0 := by
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun i x => fderiv ℝ H x (Pi.single i 1)
  let f' : Fin (n + 1) → (Fin (n + 1) → ℝ) →
      (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun i x => fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x
  have hpartial (i : Fin (n + 1)) :
      ContDiff ℝ 1 (fun x => fderiv ℝ H x (Pi.single i 1)) :=
    (hH.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  have hcont : ∀ i, ContinuousOn (f i) (Icc a b) := fun i =>
    (hpartial i).continuous.continuousOn
  have hderiv : ∀ x ∈ pi univ (fun i => Ioo (a i) (b i)), ∀ i,
      HasFDerivAt (f i) (f' i x) x := by
    intro x _ i
    exact (hpartial i).differentiable_one.differentiableAt.hasFDerivAt
  have hint : IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1)) (Icc a b) := by
    have hcont' : Continuous (fun x => ∑ i, f' i x (Pi.single i 1)) := by
      apply continuous_finsetSum Finset.univ
      intro i _
      exact ((hpartial i).continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const)
    exact hcont'.continuousOn.integrableOn_compact isCompact_Icc
  change (∫ x, ∑ i, f' i x (Pi.single i 1)) = 0
  apply integral_divergence_eq_zero_of_vanish_off_box a b hle f f' hcont hderiv hint
  · intro i x
    exact hfront i x
  · intro i x
    exact hback i x
  · intro x hx
    exact houtside x hx

/-- A compact support in a finite coordinate space fits strictly inside a
symmetric coordinate box. -/
theorem HasCompactSupport.exists_strict_coordinate_box
    {n : ℕ} {E : Type*} [Zero E] (f : (Fin (n + 1) → ℝ) → E)
    (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ pi univ (fun _ => Ioo (-R) R) := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Fin (n + 1) → ℝ)
  refine ⟨|r| + 1, by positivity, ?_⟩
  intro x hx
  rw [mem_pi]
  intro i _
  have hnorm : ‖x‖ ≤ r := by
    have hball := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    exact hball
  have hcoord (i : Fin (n + 1)) : -(|r| + 1) < x i ∧ x i < |r| + 1 := by
    have habs : |x i| ≤ |r| :=
      (norm_le_pi_norm x i).trans (hnorm.trans (le_abs_self r))
    have hlt : |r| < |r| + 1 := by linarith
    exact abs_lt.mp (habs.trans_lt hlt)
  exact hcoord i

/-- The integrated coordinate Hessian trace of a compactly supported `C²`
function on a positive-dimensional coordinate space vanishes. -/
theorem integral_coordinate_hessian_eq_zero_of_hasCompactSupport
    {n : ℕ} (H : (Fin (n + 1) → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (hcompact : HasCompactSupport H) :
    (∫ x, ∑ i,
      fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x (Pi.single i 1)) = 0 := by
  have hgradcompact : HasCompactSupport (fderiv ℝ H) :=
    HasCompactSupport.fderiv ℝ hcompact
  obtain ⟨R, hR, hbox⟩ :=
    HasCompactSupport.exists_strict_coordinate_box (fderiv ℝ H) hgradcompact
  let a : Fin (n + 1) → ℝ := fun _ => -R
  let b : Fin (n + 1) → ℝ := fun _ => R
  have hab : a ≤ b := by
    intro i
    dsimp [a, b]
    linarith
  have hfront : ∀ i x, fderiv ℝ H (Fin.insertNth i (b i) x) (Pi.single i 1) = 0 := by
    intro i x
    have hnot : Fin.insertNth i (b i) x ∉ tsupport (fderiv ℝ H) := by
      intro hmem
      have hlt := (hbox hmem) i (mem_univ i)
      exact (lt_irrefl (b i)) (by simpa [b] using hlt.2)
    have hzero : fderiv ℝ H (Fin.insertNth i (b i) x) = 0 := by
      rw [← Function.notMem_support]
      exact fun hs => hnot (subset_closure hs)
    simp [hzero]
  have hback : ∀ i x, fderiv ℝ H (Fin.insertNth i (a i) x) (Pi.single i 1) = 0 := by
    intro i x
    have hnot : Fin.insertNth i (a i) x ∉ tsupport (fderiv ℝ H) := by
      intro hmem
      have hlt := (hbox hmem) i (mem_univ i)
      exact (lt_irrefl (a i)) (by simpa [a] using hlt.1)
    have hzero : fderiv ℝ H (Fin.insertNth i (a i) x) = 0 := by
      rw [← Function.notMem_support]
      exact fun hs => hnot (subset_closure hs)
    simp [hzero]
  have houtside : ∀ x, x ∉ Icc a b → ∑ i,
      fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x (Pi.single i 1) = 0 := by
    intro x hx
    have hnot : x ∉ tsupport (fderiv ℝ H) := by
      intro hmem
      apply hx
      rw [mem_Icc]
      constructor <;> intro i
      · exact ((hbox hmem) i (mem_univ i)).1.le
      · exact ((hbox hmem) i (mem_univ i)).2.le
    have hHess : fderiv ℝ (fderiv ℝ H) x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hH2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) x) x :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp hH).2.2.differentiable (by norm_num) x).hasFDerivAt
    have hdiag (i : Fin (n + 1)) :
        fderiv ℝ (fun z => fderiv ℝ H z (Pi.single i 1)) x (Pi.single i 1) = 0 := by
      have hp := hH2.clm_apply (hasFDerivAt_const (x := x) (c := Pi.single i 1))
      rw [hp.fderiv]
      simp [hHess]
    simp_rw [hdiag]
    simp
  exact integral_coordinate_hessian_eq_zero_of_vanish_off_box a b hab H hH hfront hback houtside

private theorem laplacian_toPi_coordinate_trace
    {n : ℕ} (H : Ambient n → ℝ) (hH : ContDiff ℝ 2 H)
    (x : Fin n → ℝ) :
    Δ H ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm x) =
      ∑ i, fderiv ℝ (fun z => fderiv ℝ
        (H ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm)
          z (Pi.single i 1)) x (Pi.single i 1) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let h := H ∘ e
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hh : ContDiff ℝ 2 h := hH.comp e.contDiff
  have hsecond (i : Fin n) :
      fderiv ℝ (fun z => fderiv ℝ h z (Pi.single i 1)) x (Pi.single i 1) =
        iteratedFDeriv ℝ 2 h x ![Pi.single i 1, Pi.single i 1] := by
    have hH2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) x :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp hh).2.2.differentiable (by norm_num) x).hasFDerivAt
    have hp := hH2.clm_apply (hasFDerivAt_const (x := x) (c := Pi.single i 1))
    rw [iteratedFDeriv_two_apply, hp.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H b]
  change (∑ i, iteratedFDeriv ℝ 2 H (e x) ![b i, b i]) =
    ∑ i, fderiv ℝ (fun z => fderiv ℝ h z (Pi.single i 1)) x (Pi.single i 1)
  simp_rw [hsecond]
  change (∑ i, iteratedFDeriv ℝ 2 H (e x) ![b i, b i]) =
    ∑ i, iteratedFDeriv ℝ 2 h x ![Pi.single i 1, Pi.single i 1]
  apply Finset.sum_congr rfl
  intro i _
  change (iteratedFDeriv ℝ 2 H (e x)) ![b i, b i] =
    (iteratedFDeriv ℝ 2 (H ∘ e.toContinuousLinearMap) x) ![Pi.single i 1, Pi.single i 1]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right e.toContinuousLinearMap hH x
    (by norm_num)]
  have hei : e (Pi.single i 1) = b i := by
    simp [e, b, PiLp.toLp_single]
  have hvec : (fun j => e (![Pi.single i 1, Pi.single i 1] j)) = ![b i, b i] := by
    funext j
    fin_cases j <;> simp [hei]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (iteratedFDeriv ℝ 2 H (e x)) ![b i, b i] =
    (iteratedFDeriv ℝ 2 H (e x)) (fun j => e (![Pi.single i 1, Pi.single i 1] j))
  rw [hvec]

/-- The Laplacian of a compactly supported `C²` scalar function has zero
integral on every positive-dimensional Euclidean space. -/
theorem integral_laplacian_eq_zero_of_hasCompactSupport_succ
    {n : ℕ} (H : Ambient (n + 1) → ℝ) (hH : ContDiff ℝ 2 H)
    (hcompact : HasCompactSupport H) :
    (∫ x, Δ H x) = 0 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm
  let h := H ∘ e
  have hh : ContDiff ℝ 2 h := hH.comp e.contDiff
  have hc : HasCompactSupport h := hcompact.comp_homeomorph e.toHomeomorph
  have htrace := integral_coordinate_hessian_eq_zero_of_hasCompactSupport h hh hc
  rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  convert htrace using 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x => laplacian_toPi_coordinate_trace H hH x)

/-- A compactly supported `C²` scalar function has zero integrated Laplacian.
The zero-dimensional case is the empty orthonormal-basis trace; the positive
dimensional case is reduced exactly to the coordinate zero-flux theorem above. -/
theorem integral_laplacian_eq_zero_of_hasCompactSupport
    {n : ℕ} (H : Ambient n → ℝ) (hH : ContDiff ℝ 2 H)
    (hcompact : HasCompactSupport H) :
    (∫ x, Δ H x) = 0 := by
  cases n with
  | zero =>
      have hzero (x : Ambient 0) : Δ H x = 0 := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H
          (EuclideanSpace.basisFun (Fin 0) ℝ)]
        simp
      simp_rw [hzero]
      simp
  | succ n =>
      exact integral_laplacian_eq_zero_of_hasCompactSupport_succ H hH hcompact

end Codimension
