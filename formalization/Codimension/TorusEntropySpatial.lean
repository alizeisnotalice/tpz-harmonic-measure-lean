module
public import Codimension.TorusPeriodicIBP
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set
open scoped BigOperators

namespace Codimension

/-- The spatial integration-by-parts equality in the de Bruijn identity,
on the probability-normalized cube, before identifying Laplacian with time
derivative. -/
theorem torus_entropy_diffusion_spatial {n : ℕ}
    (F : (Fin (n+1) → ℝ) → ℝ)
    (DF DDF : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ)
    (hFc : Continuous F) (hDFc : ∀ i, Continuous (DF i))
    (hDDFc : ∀ i, Continuous (DDF i)) (hFpos : ∀ x, 0 < F x)
    (hF : ∀ (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (i.insertNth u y)) (DF i (i.insertNth s y)) s)
    (hDF : ∀ (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => DF i (i.insertNth u y)) (DDF i (i.insertNth s y)) s)
    (hper : ∀ (i : Fin (n+1)) (y : Fin n → ℝ), F (i.insertNth 1 y) = F (i.insertNth 0 y))
    (hDper : ∀ (i : Fin (n+1)) (y : Fin n → ℝ), DF i (i.insertNth 1 y) = DF i (i.insertNth 0 y)) :
    let ν := unitCubeMeasure (Fin (n+1))
    (∫ x, (Real.log (F x)+1) * (∑ i, DDF i x) ∂ν) =
      -(∫ x, ∑ i, (DF i x)^2 / F x ∂ν) := by
  dsimp only
  let ν := unitCubeMeasure (Fin (n+1))
  let L := fun x => Real.log (F x)+1
  let DL (i : Fin (n+1)) (x : Fin (n+1) → ℝ) := DF i x / F x
  have hLc : Continuous L := (hFc.log (fun x => (hFpos x).ne')).add continuous_const
  have hDLc (i : Fin (n+1)) : Continuous (DL i) := (hDFc i).div hFc (fun x => (hFpos x).ne')
  have hL (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ) (hs : s ∈ Icc 0 1) :
      HasDerivAt (fun u => L (i.insertNth u y)) (DL i (i.insertNth s y)) s := by
    have hx := ((hF i y s hs).log (hFpos _).ne').add_const 1
    simpa [L,DL] using hx
  have hI₁ (i : Fin (n+1)) : Integrable (fun x => DL i x * DF i x) ν :=
    continuous_integrable_unitCube ((hDLc i).mul (hDFc i))
  have hI₂ (i : Fin (n+1)) : Integrable (fun x => L x * DDF i x) ν :=
    continuous_integrable_unitCube (hLc.mul (hDDFc i))
  have hpair (i : Fin (n+1)) : (∫ x, L x * DDF i x ∂ν) = -(∫ x, DL i x * DF i x ∂ν) :=
    integral_unitCube_coordinate_integration_by_parts i L (DF i) (DL i) (DDF i)
      (hI₁ i) (hI₂ i) (hL i) (hDF i) (fun y => by dsimp [L]; rw [hper i y]) (hDper i)
  have heq (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : (DF i x)^2 / F x = DL i x * DF i x := by
    simp only [DL,div_eq_mul_inv]
    ring
  simp_rw [heq,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hI₂ i),integral_finsetSum _ (fun i _ => hI₁ i)]
  simp_rw [hpair,Finset.sum_neg_distrib]

/-- The gradient cross-term in the second entropy identity. The decomposition
of the Laplacian of the composite Bellman potential is a separate chain rule. -/
theorem torus_weighted_potential_spatial {n : ℕ}
    (F Ψ : (Fin (n+1) → ℝ) → ℝ)
    (DF DΨ DDF DDΨ : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ)
    (hFc : Continuous F) (hΨc : Continuous Ψ)
    (hDFc : ∀ i, Continuous (DF i)) (hDΨc : ∀ i, Continuous (DΨ i))
    (hDDFc : ∀ i, Continuous (DDF i)) (hDDΨc : ∀ i, Continuous (DDΨ i))
    (hF : ∀ (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => F (i.insertNth u y)) (DF i (i.insertNth s y)) s)
    (hΨ : ∀ (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => Ψ (i.insertNth u y)) (DΨ i (i.insertNth s y)) s)
    (hDF : ∀ (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => DF i (i.insertNth u y)) (DDF i (i.insertNth s y)) s)
    (hDΨ : ∀ (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ), s ∈ Icc 0 1 →
      HasDerivAt (fun u => DΨ i (i.insertNth u y)) (DDΨ i (i.insertNth s y)) s)
    (hFp : ∀ (i : Fin (n+1)) (y : Fin n → ℝ), F (i.insertNth 1 y) = F (i.insertNth 0 y))
    (hΨp : ∀ (i : Fin (n+1)) (y : Fin n → ℝ), Ψ (i.insertNth 1 y) = Ψ (i.insertNth 0 y))
    (hDFp : ∀ (i : Fin (n+1)) (y : Fin n → ℝ), DF i (i.insertNth 1 y) = DF i (i.insertNth 0 y))
    (hDΨp : ∀ (i : Fin (n+1)) (y : Fin n → ℝ), DΨ i (i.insertNth 1 y) = DΨ i (i.insertNth 0 y)) :
    let ν := unitCubeMeasure (Fin (n+1))
    (∫ x, Ψ x * (∑ i, DDF i x) + F x * (∑ i, DDΨ i x) ∂ν) =
      -2*(∫ x, ∑ i, DF i x * DΨ i x ∂ν) := by
  dsimp only
  let ν := unitCubeMeasure (Fin (n+1))
  have hI₁ (i : Fin (n+1)) : Integrable (fun x => DΨ i x * DF i x) ν :=
    continuous_integrable_unitCube ((hDΨc i).mul (hDFc i))
  have hI₂ (i : Fin (n+1)) : Integrable (fun x => Ψ x * DDF i x) ν :=
    continuous_integrable_unitCube (hΨc.mul (hDDFc i))
  have hI₃ (i : Fin (n+1)) : Integrable (fun x => DF i x * DΨ i x) ν :=
    continuous_integrable_unitCube ((hDFc i).mul (hDΨc i))
  have hI₄ (i : Fin (n+1)) : Integrable (fun x => F x * DDΨ i x) ν :=
    continuous_integrable_unitCube (hFc.mul (hDDΨc i))
  have hpair₁ (i : Fin (n+1)) : (∫ x, Ψ x * DDF i x ∂ν) = -(∫ x, DF i x * DΨ i x ∂ν) := by
    have h := integral_unitCube_coordinate_integration_by_parts i Ψ (DF i) (DΨ i) (DDF i)
      (hI₁ i) (hI₂ i) (hΨ i) (hDF i) (hΨp i) (hDFp i)
    simpa only [mul_comm (DΨ i _) (DF i _)] using h
  have hpair₂ (i : Fin (n+1)) : (∫ x, F x * DDΨ i x ∂ν) = -(∫ x, DF i x * DΨ i x ∂ν) :=
    integral_unitCube_coordinate_integration_by_parts i F (DΨ i) (DF i) (DDΨ i)
      (hI₃ i) (hI₄ i) (hF i) (hDΨ i) (hFp i) (hDΨp i)
  simp_rw [Finset.mul_sum]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hI₂ i))
    (integrable_finsetSum _ (fun i _ => hI₄ i)),
    integral_finsetSum _ (fun i _ => hI₂ i),integral_finsetSum _ (fun i _ => hI₄ i),
    integral_finsetSum _ (fun i _ => hI₃ i)]
  simp_rw [hpair₁,hpair₂,Finset.sum_neg_distrib]
  ring

end Codimension
