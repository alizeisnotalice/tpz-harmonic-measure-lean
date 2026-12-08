module

public import Codimension.FreePotential
public import Codimension.GaussianConvolutionHeat
public import Codimension.NewtonHessianBounds
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set

namespace Codimension

/-!
Dimension-raising heat-kernel identities and the directional Newton Hessian.
-/

/-- The coordinate embedding which appends `m` zero coordinates. -/
noncomputable def heatPad (m n : ℕ) (w : Ambient n) : Ambient (n + m) :=
  WithLp.toLp 2 (Fin.addCases w.ofLp (fun _ : Fin m => (0 : ℝ)))

theorem norm_sq_heatPad (m n : ℕ) (w : Ambient n) :
    ‖heatPad m n w‖ ^ 2 = ‖w‖ ^ 2 := by
  unfold heatPad Ambient
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
  simp

theorem norm_heatPad (m n : ℕ) (w : Ambient n) :
    ‖heatPad m n w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg (heatPad m n w)) (norm_nonneg w)).mp
  exact norm_sq_heatPad m n w

theorem heatPad_ne_zero {m n : ℕ} (w : Ambient n) (hw : w ≠ 0) :
    heatPad m n w ≠ 0 := by
  intro hpad
  apply hw
  apply norm_eq_zero.mp
  rw [← norm_heatPad m n w, hpad, norm_zero]

theorem gaussianHeatKernel_div_time_eq_dim_add_two
    {n : ℕ} {v : ℝ} (hv : 0 < v) (w : Ambient n) (z : Ambient (n + 2))
    (hzw : ‖z‖ = ‖w‖) :
    gaussianHeatKernel n v w / v =
      2 * Real.pi * gaussianHeatKernel (n + 2) v z := by
  unfold gaussianHeatKernel
  have hbase : 0 < 2 * Real.pi * v := by positivity
  have hpow : -(((n + 2 : ℕ) : ℝ) / 2) = -((n : ℝ) / 2) - 1 := by
    push_cast
    ring
  rw [hzw, hpow, Real.rpow_sub hbase, Real.rpow_one]
  field_simp

theorem gaussianHeatKernel_div_time_sq_eq_dim_add_four
    {n : ℕ} {v : ℝ} (hv : 0 < v) (w : Ambient n) (z : Ambient (n + 4))
    (hzw : ‖z‖ = ‖w‖) :
    gaussianHeatKernel n v w / v ^ 2 =
      (2 * Real.pi) ^ 2 * gaussianHeatKernel (n + 4) v z := by
  unfold gaussianHeatKernel
  have hbase : 0 < 2 * Real.pi * v := by positivity
  have hpow : -(((n + 4 : ℕ) : ℝ) / 2) = -((n : ℝ) / 2) - 2 := by
    push_cast
    ring
  rw [hzw, hpow, Real.rpow_sub hbase]
  norm_num [Real.rpow_natCast]
  field_simp

/-- The first inverse-time moment is an ordinary Newton kernel in two added
dimensions, provided the added coordinates are zero (expressed by equality of
radii). -/
theorem integral_gaussianHeatKernel_div_time_eq_dim_add_two_newton
    {n : ℕ} (hn : 3 ≤ n) (w : Ambient n) (z : Ambient (n + 2)) (hz : z ≠ 0)
    (hzw : ‖z‖ = ‖w‖) :
    (∫ v : ℝ in Ioi 0, gaussianHeatKernel n v w / v) =
      4 * Real.pi * newtonKernel (n + 2) z := by
  have hdim : 3 ≤ n + 2 := by omega
  have hheat := newtonKernel_eq_half_integral_heat hdim hz
  have hintegral : (∫ v : ℝ in Ioi 0, gaussianHeatKernel (n + 2) v z) =
      2 * newtonKernel (n + 2) z := by
    linarith
  calc
    _ = ∫ v : ℝ in Ioi 0, 2 * Real.pi * gaussianHeatKernel (n + 2) v z := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      exact gaussianHeatKernel_div_time_eq_dim_add_two hv w z hzw
    _ = 2 * Real.pi * ∫ v : ℝ in Ioi 0, gaussianHeatKernel (n + 2) v z := by
      rw [integral_const_mul]
    _ = _ := by rw [hintegral]; ring

/-- The second inverse-time moment is a Newton kernel in four added
dimensions, with the exact heat-kernel normalization retained. -/
theorem integral_gaussianHeatKernel_div_time_sq_eq_dim_add_four_newton
    {n : ℕ} (w : Ambient n) (z : Ambient (n + 4)) (hz : z ≠ 0)
    (hzw : ‖z‖ = ‖w‖) :
    (∫ v : ℝ in Ioi 0, gaussianHeatKernel n v w / v ^ 2) =
      8 * Real.pi ^ 2 * newtonKernel (n + 4) z := by
  have hdim : 3 ≤ n + 4 := by omega
  have hheat := newtonKernel_eq_half_integral_heat hdim hz
  have hintegral : (∫ v : ℝ in Ioi 0, gaussianHeatKernel (n + 4) v z) =
      2 * newtonKernel (n + 4) z := by
    linarith
  calc
    _ = ∫ v : ℝ in Ioi 0,
        (2 * Real.pi) ^ 2 * gaussianHeatKernel (n + 4) v z := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      exact gaussianHeatKernel_div_time_sq_eq_dim_add_four hv w z hzw
    _ = (2 * Real.pi) ^ 2 * ∫ v : ℝ in Ioi 0,
        gaussianHeatKernel (n + 4) v z := by
      rw [integral_const_mul]
    _ = _ := by rw [hintegral]; ring

/-- Exact padded form of the first weighted heat-time integral. -/
theorem integral_gaussianHeatKernel_div_time_eq_padded_newton
    {n : ℕ} (hn : 3 ≤ n) (w : Ambient n) (hw : w ≠ 0) :
    (∫ v : ℝ in Ioi 0, gaussianHeatKernel n v w / v) =
      4 * Real.pi * newtonKernel (n + 2) (heatPad 2 n w) := by
  apply integral_gaussianHeatKernel_div_time_eq_dim_add_two_newton hn w
    (heatPad 2 n w) (heatPad_ne_zero w hw)
  exact norm_heatPad 2 n w

/-- Exact padded form of the second weighted heat-time integral. -/
theorem integral_gaussianHeatKernel_div_time_sq_eq_padded_newton
    {n : ℕ} (w : Ambient n) (hw : w ≠ 0) :
    (∫ v : ℝ in Ioi 0, gaussianHeatKernel n v w / v ^ 2) =
      8 * Real.pi ^ 2 * newtonKernel (n + 4) (heatPad 4 n w) := by
  apply integral_gaussianHeatKernel_div_time_sq_eq_dim_add_four_newton w
    (heatPad 4 n w) (heatPad_ne_zero w hw)
  exact norm_heatPad 4 n w

/-- The first weighted kernel is integrable away from its pole, by a
two-dimensional zero-coordinate padding. -/
theorem integrableOn_gaussianHeatKernel_div_time
    {n : ℕ} (hn : 3 ≤ n) (w : Ambient n) (hw : w ≠ 0) :
    IntegrableOn (fun v : ℝ => gaussianHeatKernel n v w / v) (Ioi 0) := by
  have hpad := integrableOn_gaussianHeatKernel_time (n := n + 2) (by omega)
    (heatPad_ne_zero w hw)
  refine (integrableOn_congr_fun
    (f := fun v : ℝ => 2 * Real.pi * gaussianHeatKernel (n + 2) v (heatPad 2 n w))
    (g := fun v : ℝ => gaussianHeatKernel n v w / v) (fun v hv => ?_)
      measurableSet_Ioi).mp ?_
  · exact (gaussianHeatKernel_div_time_eq_dim_add_two hv w (heatPad 2 n w)
      (norm_heatPad 2 n w)).symm
  · exact hpad.const_mul (2 * Real.pi)

/-- The second weighted kernel is integrable away from its pole, by a
four-dimensional zero-coordinate padding. -/
theorem integrableOn_gaussianHeatKernel_div_time_sq
    {n : ℕ} (w : Ambient n) (hw : w ≠ 0) :
    IntegrableOn (fun v : ℝ => gaussianHeatKernel n v w / v ^ 2) (Ioi 0) := by
  have hpad := integrableOn_gaussianHeatKernel_time (n := n + 4) (by omega)
    (heatPad_ne_zero w hw)
  refine (integrableOn_congr_fun
    (f := fun v : ℝ => (2 * Real.pi) ^ 2 *
      gaussianHeatKernel (n + 4) v (heatPad 4 n w))
    (g := fun v : ℝ => gaussianHeatKernel n v w / v ^ 2) (fun v hv => ?_)
      measurableSet_Ioi).mp ?_
  · exact (gaussianHeatKernel_div_time_sq_eq_dim_add_four hv w (heatPad 4 n w)
      (norm_heatPad 4 n w)).symm
  · exact hpad.const_mul ((2 * Real.pi) ^ 2)

theorem gaussianHeatKernelHessian_apply_apply
    {n : ℕ} (v : ℝ) (w u : Ambient n) :
    gaussianHeatKernelHessian v w u u =
      (-inner ℝ u u) * (gaussianHeatKernel n v w / v) +
        (inner ℝ w u) ^ 2 * (gaussianHeatKernel n v w / v ^ 2) := by
  simp only [gaussianHeatKernelHessian, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [innerSL_apply_apply ℝ u u, innerSL_apply_apply ℝ w u]
  ring

/-- The exact positive-time integral of the directional Gaussian Hessian.
The two terms are respectively the Newton kernels in dimensions `n + 2` and
`n + 4` generated by the inverse-time factors. -/
theorem integral_gaussianHeatKernelHessian_apply_apply_eq_padded_newton
    {n : ℕ} (hn : 3 ≤ n) (w u : Ambient n) (hw : w ≠ 0) :
    (∫ v : ℝ in Ioi 0, gaussianHeatKernelHessian v w u u) =
      (-inner ℝ u u) * (4 * Real.pi * newtonKernel (n + 2) (heatPad 2 n w)) +
        (inner ℝ w u) ^ 2 *
          (8 * Real.pi ^ 2 * newtonKernel (n + 4) (heatPad 4 n w)) := by
  have hfirst := integrableOn_gaussianHeatKernel_div_time hn w hw
  have hsecond := integrableOn_gaussianHeatKernel_div_time_sq w hw
  have hfirst' : IntegrableOn (fun v : ℝ => (-inner ℝ u u) *
      (gaussianHeatKernel n v w / v)) (Ioi 0) := by
    exact hfirst.const_mul (-inner ℝ u u)
  have hsecond' : IntegrableOn (fun v : ℝ => (inner ℝ w u) ^ 2 *
      (gaussianHeatKernel n v w / v ^ 2)) (Ioi 0) := by
    exact hsecond.const_mul ((inner ℝ w u) ^ 2)
  calc
    _ = ∫ v : ℝ in Ioi 0, (-inner ℝ u u) *
        (gaussianHeatKernel n v w / v) + (inner ℝ w u) ^ 2 *
          (gaussianHeatKernel n v w / v ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      exact gaussianHeatKernelHessian_apply_apply v w u
    _ = (∫ v : ℝ in Ioi 0, (-inner ℝ u u) *
        (gaussianHeatKernel n v w / v)) +
        ∫ v : ℝ in Ioi 0, (inner ℝ w u) ^ 2 *
          (gaussianHeatKernel n v w / v ^ 2) := by
      rw [integral_add hfirst' hsecond']
    _ = _ := by
      rw [integral_const_mul, integral_const_mul,
        integral_gaussianHeatKernel_div_time_eq_padded_newton hn w hw,
        integral_gaussianHeatKernel_div_time_sq_eq_padded_newton w hw]

/-- The sphere-area recursion in the normalization used by `newtonKernel`. -/
theorem unitSphereArea_add_two {n : ℕ} (hn : 0 < n) :
    unitSphereArea (n + 2) = (2 * Real.pi / (n : ℝ)) * unitSphereArea n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hhalf : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hcast : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by
    push_cast
    ring
  have hgamma : Real.Gamma ((n : ℝ) / 2 + 1) =
      ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    exact Real.Gamma_add_one (by linarith)
  unfold unitSphereArea
  rw [hcast, hgamma, Real.rpow_add Real.pi_pos, Real.rpow_one]
  field_simp [hn', (Real.Gamma_pos_of_pos hhalf).ne']

/-- Exact directional radial Hessian of the Newton kernel off its pole. -/
theorem fderiv_fderiv_newtonKernel_apply_radial
    {n : ℕ} (w u : Ambient n) (hw : w ≠ 0) :
    fderiv ℝ (fderiv ℝ (newtonKernel n)) w u u =
      (((n : ℝ) - 2) * unitSphereArea n)⁻¹ *
        ((2 - (n : ℝ)) * ‖w‖ ^ (-(n : ℝ)) * inner ℝ u u +
          ((2 - (n : ℝ)) * (-(n : ℝ))) * ‖w‖ ^ (-(n : ℝ) - 2) *
            (inner ℝ w u) ^ 2) := by
  let c : ℝ := (((n : ℝ) - 2) * unitSphereArea n)⁻¹
  let p : ℝ := (2 - (n : ℝ)) / 2
  let f : Ambient n → ℝ := fun y => (‖y‖ ^ 2) ^ p
  have heq : newtonKernel n = c • f := by
    funext y
    simp only [newtonKernel, norm_rpow_newtonExponent_eq_normSq, f, p, c,
      Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hpower1 : (‖w‖ ^ 2) ^ (p - 1) = ‖w‖ ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [p]
    ring
  have hpower2 : (‖w‖ ^ 2) ^ (p - 2) = ‖w‖ ^ (-(n : ℝ) - 2) := by
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [p]
    ring
  have hp1 : 2 * p = 2 - (n : ℝ) := by dsimp [p]; ring
  have hp2 : 4 * p * (p - 1) = (2 - (n : ℝ)) * (-(n : ℝ)) := by
    dsimp [p]
    ring
  rw [heq, fderiv_const_smul_field (f := f) c,
    fderiv_const_smul_field (f := fderiv ℝ f) c]
  change c * (fderiv ℝ (fderiv ℝ f) w u u) = _
  rw [fderiv_fderiv_normSq_rpow_apply w p hw u u, hp1, hp2, hpower1, hpower2]
  dsimp [c]
  ring

theorem newtonKernel_heatPad_two {n : ℕ} (w : Ambient n) :
    newtonKernel (n + 2) (heatPad 2 n w) =
      ‖w‖ ^ (-(n : ℝ)) / ((n : ℝ) * unitSphereArea (n + 2)) := by
  unfold newtonKernel
  rw [norm_heatPad]
  congr 2 <;> push_cast <;> ring

theorem newtonKernel_heatPad_four {n : ℕ} (w : Ambient n) :
    newtonKernel (n + 4) (heatPad 4 n w) =
      ‖w‖ ^ (-(n : ℝ) - 2) /
        (((n : ℝ) + 2) * unitSphereArea (n + 4)) := by
  unfold newtonKernel
  rw [norm_heatPad]
  congr 2 <;> push_cast <;> ring

/-- The padded-kernel coefficients are exactly twice the radial Newton Hessian
coefficients.  This is the Gamma-normalization cancellation behind the
directional heat-Hessian representation. -/
theorem padded_newton_coefficients_eq_two_hessian
    {n : ℕ} (hn : 3 ≤ n) (w u : Ambient n) (hw : w ≠ 0) :
    (-inner ℝ u u) * (4 * Real.pi * newtonKernel (n + 2) (heatPad 2 n w)) +
        (inner ℝ w u) ^ 2 *
          (8 * Real.pi ^ 2 * newtonKernel (n + 4) (heatPad 4 n w)) =
      2 * fderiv ℝ (fderiv ℝ (newtonKernel n)) w u u := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    linarith
  have hnp2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hhalf : 0 < (n : ℝ) / 2 := by positivity
  have harea : unitSphereArea n ≠ 0 := by
    unfold unitSphereArea
    exact div_ne_zero (by positivity) (Real.Gamma_pos_of_pos hhalf).ne'
  have harea2 := unitSphereArea_add_two (n := n) (by omega : 0 < n)
  have harea4 : unitSphereArea (n + 4) =
      (2 * Real.pi / ((n : ℝ) + 2)) * unitSphereArea (n + 2) := by
    convert unitSphereArea_add_two (n := n + 2) (by omega : 0 < n + 2) using 1 ;
      (push_cast; ring)
  rw [newtonKernel_heatPad_two, newtonKernel_heatPad_four, harea4, harea2,
    fderiv_fderiv_newtonKernel_apply_radial w u hw]
  field_simp [hn0, hn2, hnp2, harea, Real.pi_ne_zero]
  ring

/-- Off the pole, the positive-time integral of the directional heat Hessian
is exactly twice the directional Hessian of the Newton kernel. -/
theorem integral_gaussianHeatKernelHessian_apply_apply_eq_two_newtonHessian
    {n : ℕ} (hn : 3 ≤ n) (w u : Ambient n) (hw : w ≠ 0) :
    (∫ v : ℝ in Ioi 0, gaussianHeatKernelHessian v w u u) =
      2 * fderiv ℝ (fderiv ℝ (newtonKernel n)) w u u := by
  rw [integral_gaussianHeatKernelHessian_apply_apply_eq_padded_newton hn w u hw]
  exact padded_newton_coefficients_eq_two_hessian hn w u hw

end Codimension
