module

public import Codimension.ConcreteLogGeneratorBound
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal Laplacian

namespace Codimension

theorem abs_sum_basis_mul_le {n : ℕ} (f g : Ambient n →L[ℝ] ℝ) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    |∑ i, f (b i) * g (b i)| ≤ (n : ℝ) * ‖f‖ * ‖g‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    _ ≤ ∑ i, |f (b i) * g (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, ‖f‖ * ‖g‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hnorm := b.orthonormal.norm_eq_one i
      have hf : |f (b i)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs, hnorm] using f.le_opNorm (b i)
      have hg : |g (b i)| ≤ ‖g‖ := by simpa [Real.norm_eq_abs, hnorm] using g.le_opNorm (b i)
      rw [abs_mul]
      exact mul_le_mul hf hg (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- Uniform bound for the derivative-of-cutoff error, using G≤u and
one square-integrable derivative instead of a Cauchy-Schwarz integral. -/
theorem weighted_log_cross_abs_le {G u q v k t : ℝ} (hG : 0 ≤ G)
    (hGu : G ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k) (ht : 0 < t) (hq : |q| ≤ k*v) :
    |G * (q/(u+t))| ≤ k*(1+v^2) := by
  have huu : 0 < u+t := by linarith
  have hfrac : G/(u+t) ≤ 1 := (div_le_one huu).2 (by linarith)
  have hfrac₀ : 0 ≤ G/(u+t) := by positivity
  have hv' : v ≤ 1+v^2 := by nlinarith [sq_nonneg (v-1/2)]
  calc
    _ = (G/(u+t))*|q| := by rw [abs_mul,abs_of_nonneg hG,abs_div,abs_of_pos huu]; ring
    _ ≤ 1*(k*v) := mul_le_mul hfrac hq (abs_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hv' hk

theorem weighted_log_laplacianCutoff_abs_le {G u A q k t : ℝ} (hG : 0 ≤ G)
    (hGu : G ≤ u) (huA : u ≤ A) (hk : 0 ≤ k) (ht : 0 < t) (ht₁ : t ≤ 1) (hq : |q| ≤ k) :
    |G * (Real.log (u+t)*q)| ≤ k * max 1 (A*Real.log (A+1)) := by
  have hL := height_mul_abs_log_shift_le (hG.trans hGu) huA ht ht₁
  rw [abs_mul,abs_of_nonneg hG,abs_mul]
  calc
    _ = (G*|Real.log (u+t)|)*|q| := by ring
    _ ≤ (u*|Real.log (u+t)|)*k :=
      mul_le_mul (mul_le_mul_of_nonneg_right hGu (abs_nonneg _)) hq
        (abs_nonneg _) (mul_nonneg (hG.trans hGu) (abs_nonneg _))
    _ ≤ _ := by rw [mul_comm k]; exact mul_le_mul_of_nonneg_right hL hk

theorem weighted_log_energy_le {G u ψ v t : ℝ} (hG : 0 ≤ G) (hGu : G ≤ u)
    (hψ : ψ ∈ Icc 0 1) (ht : 0 < t) :
    G * ψ * v^2/(u+t)^2 ≤ (1/t)*v^2 := by
  have hu : 0 ≤ u := hG.trans hGu
  have hpos : 0 < u+t := by positivity
  have hGψ : G*ψ ≤ u+t := (mul_le_of_le_one_right hG hψ.2).trans (by linarith)
  have hfrac : (G*ψ)/(u+t)^2 ≤ 1/(u+t) := by
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    calc
      G*ψ ≤ u+t := hGψ
      _ = (1/(u+t))*(u+t)^2 := by field_simp
  have hfrac' : (G*ψ)/(u+t)^2 ≤ 1/t :=
    hfrac.trans (one_div_le_one_div_of_le ht (by linarith))
  calc
    _ = ((G*ψ)/(u+t)^2)*v^2 := by ring
    _ ≤ (1/t)*v^2 := mul_le_mul_of_nonneg_right hfrac' (sq_nonneg _)

/-- A real, square-gradient dominator for the actual weighted generator.
Only the energy term has a constant depending on the log shift. -/
theorem greenLogGenerator_weighted_abs_le {n : ℕ} (hn : 3 ≤ n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDU : D ⊆ U) {p x : Ambient n} (hp : p ∈ D) (hx : x ∈ D \ {p})
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψ01 : ψ x ∈ Icc 0 1) {t A P Q : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (huA : greenNewton U p x ≤ A)
    (hP : ‖fderiv ℝ ψ x‖ ≤ P) (hQ : |Δ ψ x| ≤ Q) :
    let v := ‖fderiv ℝ (greenNewton U p) x‖
    |greenNewton D p x * greenLogGenerator D U p ψ t x| ≤
      (1/t)*v^2 + (2*n*P)*(1+v^2) + Q*max 1 (A*Real.log (A+1)) := by
  let u := greenNewton U p
  let G := greenNewton D p x
  let v := ‖fderiv ℝ u x‖
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let q := 2 * ∑ i, (fderiv ℝ ψ x) (b i) * (fderiv ℝ u x) (b i)
  have hp₀ : 0 ≤ P := (norm_nonneg _).trans hP
  have hq₀ : 0 ≤ Q := (abs_nonneg _).trans hQ
  have hG : 0 ≤ G := by
    apply greenNewton_nonneg_off_frontier hn p hD hDb hp
    rintro (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf) hx.1
    · exact hx.2 he
  have hGu : G ≤ u x := greenNewton_le_of_domain_subset hn hD hU hDb hUb hDU hp x hx
  have hq : |q| ≤ (2*n*P)*v := by
    have h := abs_sum_basis_mul_le (fderiv ℝ ψ x) (fderiv ℝ u x)
    dsimp only at h
    rw [show q = 2 * (∑ i, (fderiv ℝ ψ x) (b i) * (fderiv ℝ u x) (b i)) from rfl,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h' := mul_le_mul_of_nonneg_left ((show |∑ i, _| ≤ (n:ℝ)*‖fderiv ℝ ψ x‖*v from h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity)) (norm_nonneg _)))
      (by norm_num : (0:ℝ) ≤ 2)
    convert h' using 1 <;> ring
  have henergy := weighted_log_energy_le (v := v) hG hGu hψ01 ht
  have hcross := weighted_log_cross_abs_le hG hGu (norm_nonneg _) (by positivity) ht hq
  have hlog := weighted_log_laplacianCutoff_abs_le hG hGu huA hq₀ ht ht₁ hQ
  change |G * greenLogGenerator D U p ψ t x| ≤ _
  rw [greenLogGenerator,indicator_of_mem hx.1,laplacian_greenLogTest_of_interior hn
    hD hU hDb hUb hDU hp hx hψ ht]
  change |G * (-(ψ x*v^2/(u x+t)^2) + q/(u x+t) + Real.log (u x+t)*Δ ψ x)| ≤ _
  rw [mul_add,mul_add, mul_neg]
  calc
    _ ≤ |-(G*(ψ x*v^2/(u x+t)^2)) + G*(q/(u x+t))| +
          |G*(Real.log (u x+t)*Δ ψ x)| := abs_add_le _ _
    _ ≤ (|-(G*(ψ x*v^2/(u x+t)^2))| + |G*(q/(u x+t))|) +
          |G*(Real.log (u x+t)*Δ ψ x)| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_neg, abs_of_nonneg (by have := hψ01.1; positivity)]
      have hE : G * (ψ x*v^2/(u x+t)^2) ≤ 1/t*v^2 := by
        convert henergy using 1 <;> ring
      exact add_le_add (add_le_add hE hcross) hlog

end Codimension
