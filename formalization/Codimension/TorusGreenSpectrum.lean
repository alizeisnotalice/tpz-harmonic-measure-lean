module
public import Codimension.TorusEntropyDuality
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Interval Laplacian

namespace Codimension

theorem multiTorusFrequencySq_one_le {d : Type*} [Fintype d] {k : d → ℤ} (hk : k ≠ 0) :
    1 ≤ multiTorusFrequencySq k := by
  classical
  have he : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i,hi⟩ := he
  have hA : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
  have hB : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast hA
  have hC : 1 ≤ (k i : ℝ)^2 := (one_le_sq_iff_one_le_abs _).mpr hB
  have hD : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have h := sq_torusRealFrequency_le k i
  have hprod := mul_le_mul hD hC (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg (2*Real.pi))
  unfold torusRealFrequency at h
  rw [mul_pow] at h
  exact (by simpa using hprod : (1:ℝ) ≤ (2*Real.pi)^2*(k i : ℝ)^2) |>.trans h

/-- Heat-integral split for the mean-zero Green multiplier. A small-time
periodized Gaussian supplies the first term; the remaining part is smooth
by the exponential weight. Here time is Brownian time. -/
theorem torus_green_symbol_split (q : ℝ) (hq : 0 < q) :
    (1/2:ℝ)*(∫ t in (0:ℝ)..1, Real.exp (-t*q/2)) + Real.exp (-q/2)/q = q⁻¹ := by
  let A (t : ℝ) := (-2/q) * Real.exp (-t*q/2)
  have h (t : ℝ) : HasDerivAt A (Real.exp (-t*q/2)) t := by
    have hl : HasDerivAt (fun s : ℝ => -s*q/2) (-q/2) t := by
      simpa only [id,Pi.neg_apply,neg_mul,one_mul] using (((hasDerivAt_id t).neg).mul_const q).div_const 2
    have hD := (hl.exp).const_mul (-2/q)
    convert hD using 1
    field_simp
  have hcont : Continuous (fun t : ℝ => Real.exp (-t*q/2)) := by fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => h t) (hcont.intervalIntegrable _ _)
  change (∫ t in (0:ℝ)..1, Real.exp (-t*q/2)) = A 1 - A 0 at hh
  rw [hh]
  dsimp [A]
  norm_num
  ring

/-- Nonzero-mode smooth correction after removing Brownian times below one. -/
noncomputable def torusLateGreenTerm {d : Type*} [Fintype d] (k : d → ℤ) :
    EuclideanSpace ℝ d → ℂ :=
  ((Real.exp (-(1/2:ℝ)*multiTorusFrequencySq k)/multiTorusFrequencySq k : ℝ):ℂ) •
    multiTorusMode k

noncomputable def torusLateGreenLift {d : Type*} [Fintype d] : EuclideanSpace ℝ d → ℂ :=
  fun x => ∑' k : d → ℤ, torusLateGreenTerm k x

theorem norm_torusLateGreenCoeff_le {d : Type*} [Fintype d] (k : d → ℤ) :
    ‖((Real.exp (-(1/2:ℝ)*multiTorusFrequencySq k)/multiTorusFrequencySq k : ℝ):ℂ)‖ ≤
      Real.exp (-(1/2:ℝ)*multiTorusFrequencySq k) := by
  by_cases hk : k = 0
  · subst k
    simp [multiTorusFrequencySq,unitCircleFrequencySq]
  · have hq := multiTorusFrequencySq_one_le hk
    have hp := zero_lt_one.trans_le hq
    rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) hp.le)]
    exact (div_le_iff₀ hp).mpr (le_mul_of_one_le_right (Real.exp_nonneg _) hq)

noncomputable def torusLateGreenMajorant {d : Type*} [Fintype d] (k : d → ℤ) : ℝ :=
  Real.exp (-(1/2:ℝ)*multiTorusFrequencySq k)*(1+multiTorusFrequencySq k)

theorem summable_torusLateGreenMajorant {d : Type*} [Fintype d] :
    Summable (torusLateGreenMajorant (d := d)) := by
  have h₀ := summable_multiTorusGaussian (d := d) (1/2) (by norm_num)
  have h₁ := summable_multiTorusGaussian_polynomial (d := d)
    (a := 1/2) (by norm_num) 1
  convert h₀.add h₁ using 1
  funext k
  unfold torusLateGreenMajorant multiTorusFrequencySq
  ring

theorem norm_iteratedFDeriv_torusLateGreenTerm_le {d : Type*} [Fintype d]
    (k : d → ℤ) (x : EuclideanSpace ℝ d) (m : ℕ) (hm : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (torusLateGreenTerm k) x‖ ≤ torusLateGreenMajorant k := by
  unfold torusLateGreenTerm
  rw [iteratedFDeriv_const_smul_apply ((contDiff_multiTorusMode k).of_le le_top).contDiffAt,norm_smul]
  exact mul_le_mul (norm_torusLateGreenCoeff_le k)
    (norm_iteratedFDeriv_multiTorusMode_le k x m hm) (norm_nonneg _) (Real.exp_nonneg _)

theorem contDiff_torusLateGreenTerm {d : Type*} [Fintype d] (k : d → ℤ) :
    ContDiff ℝ 2 (torusLateGreenTerm k) := by
  unfold torusLateGreenTerm
  exact ContDiff.const_smul (R := ℂ) _ ((contDiff_multiTorusMode k).of_le le_top)

theorem contDiff_torusLateGreenLift {d : Type*} [Fintype d] :
    ContDiff ℝ 2 (torusLateGreenLift (d := d)) :=
  contDiff_tsum (fun k => contDiff_torusLateGreenTerm k) (v := fun _ => torusLateGreenMajorant)
    (fun _ _ => summable_torusLateGreenMajorant)
    (fun m k x hm => norm_iteratedFDeriv_torusLateGreenTerm_le k x m (by exact_mod_cast hm))

theorem laplacian_torusLateGreenLift {d : Type*} [Fintype d] (x : EuclideanSpace ℝ d) :
    Δ (torusLateGreenLift (d := d)) x =
      ∑' k : d → ℤ, if k = 0 then 0 else
        -((Real.exp (-(1/2:ℝ)*multiTorusFrequencySq k)):ℂ)*multiTorusMode k x := by
  classical
  let b := EuclideanSpace.basisFun d ℝ
  let L := ∑ i : d, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ d) ℂ ![b i,b i]
  have hL (v : EuclideanSpace ℝ d → ℂ) : Δ v x = L (iteratedFDeriv ℝ 2 v x) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
    simp [L]
  have hSum : Summable (fun k => iteratedFDeriv ℝ 2 (torusLateGreenTerm k) x) :=
    Summable.of_norm_bounded summable_torusLateGreenMajorant
      (fun k => norm_iteratedFDeriv_torusLateGreenTerm_le k x 2 (le_refl _))
  unfold torusLateGreenLift
  rw [hL,
    iteratedFDeriv_tsum_apply (N := (2:ℕ∞)) (v := fun _ => torusLateGreenMajorant)
      (fun k => contDiff_torusLateGreenTerm k) (fun _ _ => summable_torusLateGreenMajorant)
      (fun m k y hm => norm_iteratedFDeriv_torusLateGreenTerm_le k y m (by exact_mod_cast hm))
      (by norm_num) x,L.map_tsum hSum]
  apply tsum_congr
  intro k
  rw [← hL (torusLateGreenTerm k)]
  unfold torusLateGreenTerm
  rw [laplacian_smul _ ((contDiff_multiTorusMode k).of_le (by simp)).contDiffAt,laplacian_multiTorusMode]
  by_cases hk : k = 0
  · subst k
    simp [multiTorusFrequencySq,unitCircleFrequencySq]
  · have hn : (multiTorusFrequencySq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      ((zero_lt_one.trans_le (multiTorusFrequencySq_one_le hk)).ne')
    simp only [hk,if_false,smul_eq_mul,Complex.ofReal_div]
    field_simp

end Codimension
