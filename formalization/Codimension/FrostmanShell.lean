module

public import Codimension.FixedSource
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

@[expose] public section

/-! Finite shell estimates for a Frostman measure. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Codimension

/-- The ball estimate carried by the Frostman definition. -/
theorem IsFrostman.ball_bound {n : ℕ} {s : ℝ} {μ : Measure (Ambient n)}
    (hμ : IsFrostman s μ) {x : Ambient n} {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal ((hμ.choose) * r ^ s) :=
  hμ.choose_spec.2 x r hr hr₁

/-- The same estimate at a dyadically reduced radius. -/
theorem IsFrostman.ball_bound_div_pow_two {n : ℕ} {s : ℝ} {μ : Measure (Ambient n)}
    (hμ : IsFrostman s μ) {x : Ambient n} {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (j : ℕ) :
    μ (Metric.ball x (r / (2 : ℝ) ^ j)) ≤
      ENNReal.ofReal (hμ.choose * (r / (2 : ℝ) ^ j) ^ s) := by
  apply hμ.ball_bound
  · exact div_pos hr (pow_pos (by norm_num) _)
  · exact (div_le_self (le_of_lt hr) (one_le_pow₀ (by norm_num))).trans hr₁

/-- Dyadic radii decrease with the shell index. -/
theorem div_pow_two_antitone {r : ℝ} (hr : 0 ≤ r) {i j : ℕ} (hij : i ≤ j) :
    r / (2 : ℝ) ^ j ≤ r / (2 : ℝ) ^ i := by
  apply div_le_div_of_nonneg_left hr
  · exact pow_pos (by norm_num) _
  · exact pow_le_pow_right₀ (by norm_num) hij

/-- Away from its pole the Newton kernel is bounded by the radial value at
any positive lower bound for the distance. -/
theorem newtonKernel_le_of_le_norm {n : ℕ} (hn : 3 ≤ n) {x : Ambient n} {a : ℝ}
    (ha : 0 < a) (hax : a ≤ ‖x‖) :
    newtonKernel n x ≤ a ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * unitSphereArea n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ : 0 < Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hden : 0 ≤ ((n : ℝ) - 2) * unitSphereArea n := by
    unfold unitSphereArea
    exact mul_nonneg (by linarith) (by positivity)
  unfold newtonKernel
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos ha hax (by linarith)) hden

/-- The standard dyadic annuli about a center. -/
noncomputable def dyadicShell {E : Type*} [PseudoMetricSpace E] (z : E) (r : ℝ) (j : ℕ) : Set E :=
  Metric.ball z (r / (2 : ℝ) ^ j) \ Metric.ball z (r / (2 : ℝ) ^ (j + 1))

theorem measurableSet_dyadicShell {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (z : E) (r : ℝ) (j : ℕ) :
    MeasurableSet (dyadicShell z r j) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

/-- Distinct dyadic annuli about the same center are disjoint. -/
theorem pairwiseDisjoint_dyadicShell {E : Type*} [PseudoMetricSpace E]
    (z : E) {r : ℝ} (hr : 0 ≤ r) :
    Set.PairwiseDisjoint Set.univ (dyadicShell z r) := by
  have hlt : ∀ i j : ℕ, i < j → Disjoint (dyadicShell z r i) (dyadicShell z r j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hradius : r / (2 : ℝ) ^ j ≤ r / (2 : ℝ) ^ (i + 1) :=
      div_pow_two_antitone hr (Nat.succ_le_iff.mpr hij)
    have hball : x ∈ Metric.ball z (r / (2 : ℝ) ^ (i + 1)) :=
      Metric.ball_subset_ball hradius hxj.1
    exact hxi.2 hball
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt' | hgt'
  · exact hlt i j hlt'
  · exact (hlt j i hgt').symm

/-- The dyadic open shells partition a punctured open ball.  A point on an
inner dyadic sphere is assigned to the preceding shell, so no sphere-nullness
assumption is needed. -/
theorem ball_subset_iUnion_dyadicShell_union_singleton {n : ℕ} (z : Ambient n)
    {r : ℝ} (_hr : 0 < r) :
    Metric.ball z r ⊆ (⋃ j, dyadicShell z r j) ∪ {z} := by
  intro x hx
  by_cases hzx : x = z
  · exact Or.inr (by simp [hzx])
  · left
    have hd : 0 < dist x z := dist_pos.mpr hzx
    have hdr : dist x z < r := by simpa only [Metric.mem_ball] using hx
    have hquot : 1 ≤ r / dist x z := by
      rw [le_div_iff₀ hd]
      simpa using (le_of_lt hdr)
    obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near hquot (by norm_num : (1 : ℝ) < 2)
    rcases hj₁.lt_or_eq with hj₁ | hj₁
    · refine Set.mem_iUnion.2 ⟨j, ?_⟩
      constructor
      · rw [Metric.mem_ball]
        rw [lt_div_iff₀ (pow_pos (by norm_num) _)]
        rw [lt_div_iff₀ hd] at hj₁
        simpa [dist_comm, mul_comm] using hj₁
      · rw [Metric.mem_ball]
        apply not_lt.mpr
        rw [div_le_iff₀ (pow_pos (by norm_num) _)]
        rw [div_lt_iff₀ hd] at hj₂
        exact le_of_lt (by simpa [dist_comm, mul_comm] using hj₂)
    · have hjne : j ≠ 0 := by
        intro hjzero
        subst j
        norm_num at hj₁
        have hrdzero : r = dist x z := by
          have h := hj₁.symm
          rw [div_eq_iff hd.ne'] at h
          simpa using h
        rw [hrdzero] at hdr
        linarith
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
      refine Set.mem_iUnion.2 ⟨k, ?_⟩
      have hrd : r = (2 : ℝ) ^ (k + 1) * dist x z := by
        have h := hj₁.symm
        rw [div_eq_iff hd.ne'] at h
        simpa using h
      constructor
      · rw [Metric.mem_ball]
        rw [lt_div_iff₀ (pow_pos (by norm_num) _)]
        have hpow : (2 : ℝ) ^ k < 2 ^ (k + 1) := by
          rw [pow_succ]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
        calc
          dist x z * 2 ^ k < dist x z * 2 ^ (k + 1) :=
            mul_lt_mul_of_pos_left hpow hd
          _ = r := by rw [hrd]; ring
      · rw [Metric.mem_ball]
        apply not_lt.mpr
        rw [div_le_iff₀ (pow_pos (by norm_num) _)]
        rw [hrd]
        simp [dist_comm, mul_comm]

/-- The Newton kernel has the expected radial supremum on a dyadic shell. -/
theorem newtonKernel_le_on_dyadicShell {n : ℕ} (hn : 3 ≤ n) (z : Ambient n)
    {r : ℝ} (hr : 0 < r) (j : ℕ) {x : Ambient n} (hx : x ∈ dyadicShell z r j) :
    newtonKernel n (x - z) ≤
      (r / (2 : ℝ) ^ (j + 1)) ^ (2 - (n : ℝ)) /
        (((n : ℝ) - 2) * unitSphereArea n) := by
  apply newtonKernel_le_of_le_norm hn
  · exact div_pos hr (pow_pos (by norm_num) _)
  · rw [← dist_eq_norm]
    exact not_lt.mp (by simpa only [Metric.mem_ball] using hx.2)

/-- A finite disjoint shell decomposition bounds a nonnegative kernel
integral by shell suprema times shell masses. -/
theorem lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : Finset β) (S : β → Set α) (f : α → ℝ≥0∞) (c : β → ℝ≥0∞)
    (hd : Set.PairwiseDisjoint (↑u) S) (hS : ∀ j ∈ u, MeasurableSet (S j))
    (hbound : ∀ j ∈ u, ∀ x ∈ S j, f x ≤ c j) :
    ∫⁻ x in ⋃ j ∈ u, S j, f x ∂μ ≤ ∑ j ∈ u, c j * μ (S j) := by
  rw [lintegral_biUnion_finset hd hS]
  gcongr with j hj
  calc
    ∫⁻ x in S j, f x ∂μ ≤ ∫⁻ _x in S j, c j ∂μ :=
      lintegral_mono_ae <| (ae_restrict_iff' (hS j hj)).mpr <|
        ae_of_all _ fun x hx => hbound j hj x hx
    _ = c j * μ (S j) := setLIntegral_const _ _

/-- Insert a Frostman upper bound for every shell contained in a ball about
the common center. This is the finite dyadic estimate before the tail sum. -/
theorem frostman_lintegral_biUnion_finset_le {n : ℕ} {s : ℝ}
    (μ : Measure (Ambient n)) (hμ : IsFrostman s μ) (z : Ambient n)
    (u : Finset ℕ) (S : ℕ → Set (Ambient n)) (f : Ambient n → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (r : ℕ → ℝ) (hd : Set.PairwiseDisjoint (↑u) S)
    (hS : ∀ j ∈ u, MeasurableSet (S j))
    (hbound : ∀ j ∈ u, ∀ x ∈ S j, f x ≤ c j)
    (hinside : ∀ j ∈ u, S j ⊆ Metric.ball z (r j))
    (hr : ∀ j ∈ u, 0 < r j) (hr₁ : ∀ j ∈ u, r j ≤ 1) :
    ∫⁻ x in ⋃ j ∈ u, S j, f x ∂μ ≤
      ∑ j ∈ u, c j * ENNReal.ofReal (hμ.choose * (r j) ^ s) := by
  calc
    _ ≤ ∑ j ∈ u, c j * μ (S j) :=
      lintegral_biUnion_finset_le μ u S f c hd hS hbound
    _ ≤ ∑ j ∈ u, c j * ENNReal.ofReal (hμ.choose * (r j) ^ s) := by
      gcongr with j hj
      exact (measure_mono (hinside j hj)).trans (hμ.ball_bound (hr j hj) (hr₁ j hj))

/-- The finite Frostman shell estimate specialized to the standard dyadic
annuli.  Kernel-specific work enters only through `hbound`. -/
theorem frostman_lintegral_dyadicShell_finset_le {n : ℕ} {s : ℝ}
    (μ : Measure (Ambient n)) (hμ : IsFrostman s μ) (z : Ambient n)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (u : Finset ℕ)
    (f : Ambient n → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (hbound : ∀ j ∈ u, ∀ x ∈ dyadicShell z r j, f x ≤ c j) :
    ∫⁻ x in ⋃ j ∈ u, dyadicShell z r j, f x ∂μ ≤
      ∑ j ∈ u, c j * ENNReal.ofReal (hμ.choose * (r / (2 : ℝ) ^ j) ^ s) := by
  apply frostman_lintegral_biUnion_finset_le μ hμ z u (dyadicShell z r) f c
  · intro i _ j _ hij
    exact pairwiseDisjoint_dyadicShell z (le_of_lt hr) (Set.mem_univ i) (Set.mem_univ j) hij
  · intro j _
    exact measurableSet_dyadicShell z r j
  · exact hbound
  · intro j _ x hx
    exact hx.1
  · intro j _
    exact div_pos hr (pow_pos (by norm_num) _)
  · intro j _
    exact (div_le_self (le_of_lt hr) (one_le_pow₀ (by norm_num))).trans hr₁

/-- Countably many shells admit the corresponding series estimate. -/
theorem frostman_lintegral_iUnion_le {n : ℕ} {s : ℝ}
    (μ : Measure (Ambient n)) (hμ : IsFrostman s μ) (z : Ambient n)
    (S : ℕ → Set (Ambient n)) (f : Ambient n → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (r : ℕ → ℝ) (hS : ∀ j, MeasurableSet (S j))
    (hbound : ∀ j, ∀ x ∈ S j, f x ≤ c j)
    (hinside : ∀ j, S j ⊆ Metric.ball z (r j))
    (hr : ∀ j, 0 < r j) (hr₁ : ∀ j, r j ≤ 1) :
    ∫⁻ x in ⋃ j, S j, f x ∂μ ≤
      ∑' j, c j * ENNReal.ofReal (hμ.choose * (r j) ^ s) := by
  calc
    _ ≤ ∑' j, ∫⁻ x in S j, f x ∂μ := lintegral_iUnion_le S f
    _ ≤ ∑' j, c j * μ (S j) := by
      apply tsum_le_tsum
      intro j
      calc
        ∫⁻ x in S j, f x ∂μ ≤ ∫⁻ _x in S j, c j ∂μ :=
          lintegral_mono_ae <| (ae_restrict_iff' (hS j)).mpr <|
            ae_of_all _ fun x hx => hbound j x hx
        _ = c j * μ (S j) := setLIntegral_const _ _
    _ ≤ _ := by
      apply tsum_le_tsum
      intro j
      change c j * μ (S j) ≤ c j * ENNReal.ofReal (hμ.choose * (r j) ^ s)
      exact mul_le_mul_of_nonneg_left
        ((measure_mono (hinside j)).trans (hμ.ball_bound (hr j) (hr₁ j))) bot_le

/-- Countably many standard dyadic shells centered at a Frostman point. -/
theorem frostman_lintegral_iUnion_dyadicShell_le {n : ℕ} {s : ℝ}
    (μ : Measure (Ambient n)) (hμ : IsFrostman s μ) (z : Ambient n)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (f : Ambient n → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (hbound : ∀ j, ∀ x ∈ dyadicShell z r j, f x ≤ c j) :
    ∫⁻ x in ⋃ j, dyadicShell z r j, f x ∂μ ≤
      ∑' j, c j * ENNReal.ofReal (hμ.choose * (r / (2 : ℝ) ^ j) ^ s) := by
  apply frostman_lintegral_iUnion_le μ hμ z (dyadicShell z r) f c
  · intro j
    exact measurableSet_dyadicShell z r j
  · exact hbound
  · intro j x hx
    exact hx.1
  · intro j
    exact div_pos hr (pow_pos (by norm_num) _)
  · intro j
    exact (div_le_self (le_of_lt hr) (one_le_pow₀ (by norm_num))).trans hr₁

/-- A negative radial power is bounded on a dyadic shell by its inner
radius.  At this point no global Frostman condition away from the chosen
center is involved. -/
theorem rpow_kernel_le_on_dyadicShell {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (z : Ambient n) {r : ℝ} (hr : 0 < r) (j : ℕ) {x : Ambient n}
    (hx : x ∈ dyadicShell z r j) :
    ENNReal.ofReal (‖x - z‖ ^ (-α)) ≤
      ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos
  · exact div_pos hr (pow_pos (by norm_num) _)
  · rw [← dist_eq_norm]
    exact not_lt.mp (by simpa only [Metric.mem_ball] using hx.2)
  · linarith

/-- The quantitative dyadic tail before its elementary geometric-series
simplification.  The hypotheses use only Frostman bounds for balls centered
at `z`, through `IsFrostman.ball_bound_div_pow_two`. -/
theorem frostman_lintegral_iUnion_dyadic_rpow_le {n : ℕ} {s α : ℝ}
    (μ : Measure (Ambient n)) (hμ : IsFrostman s μ) (z : Ambient n)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hα : 0 ≤ α) :
    ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ∑' j : ℕ,
        ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) *
          ENNReal.ofReal (hμ.choose * (r / (2 : ℝ) ^ j) ^ s) := by
  apply frostman_lintegral_iUnion_dyadicShell_le μ hμ z hr hr₁
  intro j x hx
  exact rpow_kernel_le_on_dyadicShell hα z hr j hx

/-- The ratio occurring after a dyadic Frostman shell estimate is strictly
less than one whenever the kernel exponent is below the Frostman exponent. -/
theorem ennreal_two_rpow_sub_lt_one {α s : ℝ} (hαs : α < s) :
    ENNReal.ofReal ((2 : ℝ) ^ (α - s)) < 1 := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

/-- The real coefficient of the `j`th dyadic shell.  This is the algebraic
normal form which exposes the geometric ratio in the Frostman tail. -/
theorem dyadic_rpow_shell_coefficient {r α s : ℝ} (hr : 0 < r) (j : ℕ) :
    (r / (2 : ℝ) ^ (j + 1)) ^ (-α) * (r / (2 : ℝ) ^ j) ^ s =
      r ^ (s - α) * (2 : ℝ) ^ α * ((2 : ℝ) ^ (α - s)) ^ j := by
  rw [Real.div_rpow hr.le (by positivity), Real.div_rpow hr.le (by positivity)]
  rw [Real.rpow_neg (by positivity)]
  rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_natCast (2 : ℝ) j]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (α - s)) j]
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hindex : (↑(j + 1) : ℝ) * (-α) = -(↑(1 + j) * α) := by
    push_cast
    ring
  rw [hindex]
  have hrpow : (r ^ α)⁻¹ * r ^ s = r ^ (-α + s) := by
    rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  have htwo : ((2 : ℝ) ^ (-(↑(1 + j) * α) : ℝ))⁻¹ * ((2 : ℝ) ^ (↑j * s : ℝ))⁻¹ =
      (2 : ℝ) ^ α * ((2 : ℝ) ^ (α - s)) ^ (j : ℝ) := by
    rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  calc
    (r ^ α)⁻¹ * (2 ^ (-(↑(1 + j) * α)))⁻¹ *
        (r ^ s * (2 ^ (↑j * s))⁻¹) =
        ((r ^ α)⁻¹ * r ^ s) * ((2 ^ (-(↑(1 + j) * α)))⁻¹ *
          (2 ^ (↑j * s))⁻¹) := by ring
    _ = _ := by
      rw [hrpow, htwo]
      rw [show -α + s = s - α by ring]
      ring

/-- The preceding coefficient identity after passing to `ℝ≥0∞`. -/
theorem ennreal_dyadic_rpow_frostman_coefficient {K r α s : ℝ}
    (hK : 0 ≤ K) (hr : 0 < r) (j : ℕ) :
    ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) *
        ENNReal.ofReal (K * (r / (2 : ℝ) ^ j) ^ s) =
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ α) *
        (ENNReal.ofReal ((2 : ℝ) ^ (α - s))) ^ j := by
  rw [← ENNReal.ofReal_mul
    (Real.rpow_nonneg (div_nonneg hr.le (pow_nonneg (by norm_num) _)) _)]
  rw [show (r / (2 : ℝ) ^ (j + 1)) ^ (-α) *
      (K * (r / (2 : ℝ) ^ j) ^ s) =
      K * ((r / (2 : ℝ) ^ (j + 1)) ^ (-α) * (r / (2 : ℝ) ^ j) ^ s) by ring]
  rw [dyadic_rpow_shell_coefficient hr]
  rw [show K * (r ^ (s - α) * (2 : ℝ) ^ α * ((2 : ℝ) ^ (α - s)) ^ j) =
      (K * r ^ (s - α) * (2 : ℝ) ^ α) * ((2 : ℝ) ^ (α - s)) ^ j by ring]
  rw [ENNReal.ofReal_mul]
  · rw [ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
  · positivity

/-- Closed form of the extended-nonnegative geometric series used for the
infinite shell tail. -/
theorem ennreal_tsum_mul_geometric (A q : ℝ≥0∞) :
    ∑' j : ℕ, A * q ^ j = A * (1 - q)⁻¹ := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Quantitative infinite dyadic Frostman tail for a negative radial power.
It is centered at one fixed `z`; no ball condition at other centers is used
in the summation argument.  Under `α < s`, the ratio is strictly below one by
`ennreal_two_rpow_sub_lt_one`. -/
theorem frostman_lintegral_iUnion_dyadic_rpow_geometric_le {n : ℕ} {s α : ℝ}
    (μ : Measure (Ambient n)) (hμ : IsFrostman s μ) (z : Ambient n)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hα : 0 ≤ α) :
    ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (hμ.choose * r ^ (s - α) * (2 : ℝ) ^ α) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (α - s)))⁻¹ := by
  calc
    _ ≤ ∑' j : ℕ,
        ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) *
          ENNReal.ofReal (hμ.choose * (r / (2 : ℝ) ^ j) ^ s) :=
      frostman_lintegral_iUnion_dyadic_rpow_le μ hμ z hr hr₁ hα
    _ = ∑' j : ℕ,
        ENNReal.ofReal (hμ.choose * r ^ (s - α) * (2 : ℝ) ^ α) *
          (ENNReal.ofReal ((2 : ℝ) ^ (α - s))) ^ j := by
      congr with j
      exact ennreal_dyadic_rpow_frostman_coefficient hμ.choose_spec.1 hr j
    _ = _ := ennreal_tsum_mul_geometric _ _

/-- Centered near-field Frostman power bound.  The estimate uses only the
Frostman ball bounds at the displayed center during the shell summation.
The pole contributes zero because the exponent is strictly negative. -/
theorem frostman_lintegral_ball_rpow_le {n : ℕ} {s α : ℝ}
    (μ : Measure (Ambient n)) (hμ : IsFrostman s μ) (z : Ambient n)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hα : 0 < α) :
    ∫⁻ x in Metric.ball z r, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (hμ.choose * r ^ (s - α) * (2 : ℝ) ^ α) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (α - s)))⁻¹ := by
  calc
    _ ≤ ∫⁻ x in (⋃ j, dyadicShell z r j) ∪ {z},
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_mono_set (ball_subset_iUnion_dyadicShell_union_singleton z hr)
    _ ≤ ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ +
        ∫⁻ x in {z}, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ := by
      rw [setLIntegral_eq_zero (measurableSet_singleton z)]
      · simp
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        simp [Real.zero_rpow (by linarith : -α ≠ 0)]
    _ ≤ _ := frostman_lintegral_iUnion_dyadic_rpow_geometric_le μ hμ z hr hr₁ hα.le

/-- The dyadic tail assuming only the Frostman estimate at the one displayed
center, and only at radii at most `r`. -/
theorem centered_lintegral_iUnion_dyadic_rpow_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r : ℝ} (hr : 0 < r)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α) :
    ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ∑' j : ℕ,
        ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) *
          ENNReal.ofReal (K * (r / (2 : ℝ) ^ j) ^ s) := by
  calc
    _ ≤ ∑' j, ∫⁻ x in dyadicShell z r j,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ,
        ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) * μ (dyadicShell z r j) := by
      apply tsum_le_tsum
      intro j
      calc
        ∫⁻ x in dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
            ∫⁻ _x in dyadicShell z r j,
              ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) ∂μ :=
          lintegral_mono_ae <| (ae_restrict_iff' (measurableSet_dyadicShell z r j)).mpr <|
            ae_of_all _ fun x hx => rpow_kernel_le_on_dyadicShell hα z hr j hx
        _ = _ := setLIntegral_const _ _
    _ ≤ _ := by
      apply tsum_le_tsum
      intro j
      have hmeasure : μ (dyadicShell z r j) ≤
          ENNReal.ofReal (K * (r / (2 : ℝ) ^ j) ^ s) := by
        calc
          μ (dyadicShell z r j) ≤ μ (Metric.ball z (r / (2 : ℝ) ^ j)) :=
            measure_mono (fun x hx => hx.1)
          _ ≤ _ := hcenter _ (div_pos hr (pow_pos (by norm_num) _))
            (div_le_self (le_of_lt hr) (one_le_pow₀ (by norm_num)))
      exact mul_le_mul_of_nonneg_left hmeasure bot_le

/-- Geometric closed form of the centered-only dyadic tail. -/
theorem centered_lintegral_iUnion_dyadic_rpow_geometric_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α) :
    ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ α) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (α - s)))⁻¹ := by
  calc
    _ ≤ ∑' j : ℕ,
        ENNReal.ofReal ((r / (2 : ℝ) ^ (j + 1)) ^ (-α)) *
          ENNReal.ofReal (K * (r / (2 : ℝ) ^ j) ^ s) :=
      centered_lintegral_iUnion_dyadic_rpow_le μ z hr hcenter hα
    _ = ∑' j : ℕ,
        ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ α) *
          (ENNReal.ofReal ((2 : ℝ) ^ (α - s))) ^ j := by
      congr with j
      exact ennreal_dyadic_rpow_frostman_coefficient hK hr j
    _ = _ := ennreal_tsum_mul_geometric _ _

/-- Centered near-field power estimate with no Frostman assumption away from
`z`. -/
theorem centered_lintegral_ball_rpow_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 < α) :
    ∫⁻ x in Metric.ball z r, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ α) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (α - s)))⁻¹ := by
  calc
    _ ≤ ∫⁻ x in (⋃ j, dyadicShell z r j) ∪ {z},
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_mono_set (ball_subset_iUnion_dyadicShell_union_singleton z hr)
    _ ≤ ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ +
        ∫⁻ x in {z}, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ j, dyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ := by
      rw [setLIntegral_eq_zero (measurableSet_singleton z)]
      · simp
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        simp [Real.zero_rpow (by linarith : -α ≠ 0)]
    _ ≤ _ := centered_lintegral_iUnion_dyadic_rpow_geometric_le μ z hr hK hcenter hα.le

/-- The centered power estimate is finite when the Frostman exponent is
strictly larger than the kernel exponent. -/
theorem centered_lintegral_ball_rpow_lt_top {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s))
    (hα : 0 < α) (hαs : α < s) :
    ∫⁻ x in Metric.ball z r, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ < ⊤ := by
  apply lt_of_le_of_lt (centered_lintegral_ball_rpow_le μ z hr hK hcenter hα)
  apply ENNReal.mul_lt_top
  · simp
  · apply ENNReal.inv_lt_top.mpr
    exact tsub_pos_iff_lt.mpr (ennreal_two_rpow_sub_lt_one hαs)

/-- Outward dyadic annuli, starting just outside the ball of radius `2r`. -/
noncomputable def outwardDyadicShell {E : Type*} [PseudoMetricSpace E]
    (z : E) (r : ℝ) (j : ℕ) : Set E :=
  Metric.ball z (r * (2 : ℝ) ^ (j + 2)) \ Metric.ball z (r * (2 : ℝ) ^ (j + 1))

theorem measurableSet_outwardDyadicShell {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (z : E) (r : ℝ) (j : ℕ) :
    MeasurableSet (outwardDyadicShell z r j) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

theorem pairwiseDisjoint_outwardDyadicShell {E : Type*} [PseudoMetricSpace E]
    (z : E) {r : ℝ} (hr : 0 ≤ r) :
    Set.PairwiseDisjoint Set.univ (outwardDyadicShell z r) := by
  have hlt : ∀ i j : ℕ, i < j →
      Disjoint (outwardDyadicShell z r i) (outwardDyadicShell z r j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hp : (2 : ℝ) ^ (i + 2) ≤ 2 ^ (j + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hradius : r * (2 : ℝ) ^ (i + 2) ≤ r * 2 ^ (j + 1) :=
      mul_le_mul_of_nonneg_left hp hr
    have hball : x ∈ Metric.ball z (r * (2 : ℝ) ^ (j + 1)) :=
      Metric.ball_subset_ball hradius hxi.1
    exact hxj.2 hball
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hij' | hij'
  · exact hlt i j hij'
  · exact (hlt j i hij').symm

/-- Negative radial powers are bounded on an outward shell by its inner
radius. -/
theorem rpow_kernel_le_on_outwardDyadicShell {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (z : Ambient n) {r : ℝ} (hr : 0 < r) (j : ℕ) {x : Ambient n}
    (hx : x ∈ outwardDyadicShell z r j) :
    ENNReal.ofReal (‖x - z‖ ^ (-α)) ≤
      ENNReal.ofReal ((r * (2 : ℝ) ^ (j + 1)) ^ (-α)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos
  · exact mul_pos hr (pow_pos (by norm_num) _)
  · rw [← dist_eq_norm]
    exact not_lt.mp (by simpa only [Metric.mem_ball] using hx.2)
  · linarith

/-- The real coefficient of an outward dyadic Frostman shell. -/
theorem outward_dyadic_rpow_shell_coefficient {r α s : ℝ} (hr : 0 < r) (j : ℕ) :
    (r * (2 : ℝ) ^ (j + 1)) ^ (-α) * (r * (2 : ℝ) ^ (j + 2)) ^ s =
      r ^ (s - α) * (2 : ℝ) ^ (2 * s - α) * ((2 : ℝ) ^ (s - α)) ^ j := by
  rw [Real.mul_rpow hr.le (pow_nonneg (by norm_num) _),
    Real.mul_rpow hr.le (pow_nonneg (by norm_num) _)]
  rw [Real.rpow_neg hr.le]
  rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_natCast (2 : ℝ) (j + 2)]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (s - α)) j]
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  rw [show (r ^ α)⁻¹ * 2 ^ (↑(j + 1) * -α) * (r ^ s * 2 ^ (↑(j + 2) * s)) =
      ((r ^ α)⁻¹ * r ^ s) * (2 ^ (↑(j + 1) * -α) * 2 ^ (↑(j + 2) * s)) by ring]
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  rw [show r ^ (s - α) * 2 ^ (2 * s - α) * 2 ^ ((s - α) * (j : ℝ)) =
      r ^ (s - α) * (2 ^ (2 * s - α) * 2 ^ ((s - α) * (j : ℝ))) by ring]
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
  congr 2 <;> push_cast <;> ring

/-- The outward shell coefficient after passing to `ℝ≥0∞`. -/
theorem ennreal_outward_dyadic_rpow_frostman_coefficient {K r α s : ℝ}
    (hK : 0 ≤ K) (hr : 0 < r) (j : ℕ) :
    ENNReal.ofReal ((r * (2 : ℝ) ^ (j + 1)) ^ (-α)) *
        ENNReal.ofReal (K * (r * (2 : ℝ) ^ (j + 2)) ^ s) =
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (s - α))) ^ j := by
  rw [← ENNReal.ofReal_mul
    (Real.rpow_nonneg (mul_nonneg hr.le (pow_nonneg (by norm_num) _)) _)]
  rw [show (r * (2 : ℝ) ^ (j + 1)) ^ (-α) *
      (K * (r * (2 : ℝ) ^ (j + 2)) ^ s) =
      K * ((r * (2 : ℝ) ^ (j + 1)) ^ (-α) * (r * (2 : ℝ) ^ (j + 2)) ^ s) by ring]
  rw [outward_dyadic_rpow_shell_coefficient hr]
  rw [show K * (r ^ (s - α) * (2 : ℝ) ^ (2 * s - α) *
      ((2 : ℝ) ^ (s - α)) ^ j) =
      (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) *
        ((2 : ℝ) ^ (s - α)) ^ j by ring]
  rw [ENNReal.ofReal_mul]
  · rw [ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
  · positivity

/-- Finite outward shell estimate using Frostman information only at the
fixed center and only up to the stated cutoff. -/
theorem centered_lintegral_outwardDyadicShell_finset_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r r₀ : ℝ} (hr : 0 < r)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α)
    (u : Finset ℕ) (hcut : ∀ j ∈ u, r * (2 : ℝ) ^ (j + 2) ≤ r₀) :
    ∫⁻ x in ⋃ j ∈ u, outwardDyadicShell z r j,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ∑ j ∈ u,
        ENNReal.ofReal ((r * (2 : ℝ) ^ (j + 1)) ^ (-α)) *
          ENNReal.ofReal (K * (r * (2 : ℝ) ^ (j + 2)) ^ s) := by
  have hdisjoint : Set.PairwiseDisjoint (↑u) (outwardDyadicShell z r) := by
    intro i _ j _ hij
    exact pairwiseDisjoint_outwardDyadicShell z hr.le (Set.mem_univ i)
      (Set.mem_univ j) hij
  rw [lintegral_biUnion_finset hdisjoint
    (fun j _ => measurableSet_outwardDyadicShell z r j)]
  calc
    ∑ j ∈ u, ∫⁻ x in outwardDyadicShell z r j,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ∑ j ∈ u, ENNReal.ofReal ((r * (2 : ℝ) ^ (j + 1)) ^ (-α)) *
        μ (outwardDyadicShell z r j) := by
      gcongr with j hj
      calc
        ∫⁻ x in outwardDyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
          ∫⁻ _x in outwardDyadicShell z r j,
            ENNReal.ofReal ((r * (2 : ℝ) ^ (j + 1)) ^ (-α)) ∂μ :=
          lintegral_mono_ae <| (ae_restrict_iff' (measurableSet_outwardDyadicShell z r j)).mpr <|
            ae_of_all _ fun x hx => rpow_kernel_le_on_outwardDyadicShell hα z hr j hx
        _ = _ := setLIntegral_const _ _
    _ ≤ _ := by
      gcongr with j hj
      calc
        μ (outwardDyadicShell z r j) ≤ μ (Metric.ball z (r * (2 : ℝ) ^ (j + 2))) :=
          measure_mono (fun x hx => hx.1)
        _ ≤ _ := hcenter _ (mul_pos hr (pow_pos (by norm_num) _)) (hcut j hj)

/-- Countable outward shells whose outer radii remain below a local cutoff.
The right side is the full geometric majorant; ineligible shells have been
replaced by the empty set before summing. -/
theorem centered_lintegral_iUnion_eligible_outwardDyadicShell_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r r₀ : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α) :
    ∫⁻ x in ⋃ j, if r * (2 : ℝ) ^ (j + 2) ≤ r₀ then outwardDyadicShell z r j else ∅,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (s - α)))⁻¹ := by
  calc
    _ ≤ ∑' j, ∫⁻ x in if r * (2 : ℝ) ^ (j + 2) ≤ r₀ then outwardDyadicShell z r j else ∅,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ,
        ENNReal.ofReal ((r * (2 : ℝ) ^ (j + 1)) ^ (-α)) *
          ENNReal.ofReal (K * (r * (2 : ℝ) ^ (j + 2)) ^ s) := by
      apply tsum_le_tsum
      intro j
      by_cases hj : r * (2 : ℝ) ^ (j + 2) ≤ r₀
      · simp only [hj]
        calc
          ∫⁻ x in outwardDyadicShell z r j, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
              ∫⁻ _x in outwardDyadicShell z r j,
                ENNReal.ofReal ((r * (2 : ℝ) ^ (j + 1)) ^ (-α)) ∂μ :=
            lintegral_mono_ae <|
              (ae_restrict_iff' (measurableSet_outwardDyadicShell z r j)).mpr <|
              ae_of_all _ fun x hx => rpow_kernel_le_on_outwardDyadicShell hα z hr j hx
          _ = _ := setLIntegral_const _ _
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left
            calc
              μ (outwardDyadicShell z r j) ≤ μ (Metric.ball z (r * (2 : ℝ) ^ (j + 2))) :=
                measure_mono (fun x hx => hx.1)
              _ ≤ _ := hcenter _ (mul_pos hr (pow_pos (by norm_num) _)) hj
            exact bot_le
      · simp [hj]
    _ = ∑' j : ℕ,
        ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (s - α))) ^ j := by
      congr with j
      exact ennreal_outward_dyadic_rpow_frostman_coefficient hK hr j
    _ = _ := ennreal_tsum_mul_geometric _ _

/-- The filled annulus to which the local outward-shell estimate applies. -/
noncomputable def outwardAnnulus {n : ℕ} (z : Ambient n) (r r₀ : ℝ) : Set (Ambient n) :=
  {x | 2 * r ≤ dist x z ∧ dist x z ≤ r₀ / 2}

/-- Every point in the filled annulus belongs to an eligible outward shell.
The proof uses the first dyadic radius strictly above the distance; the
preceding weak inequality assigns exact dyadic boundaries to the inner side
of one shell. -/
theorem outwardAnnulus_subset_iUnion_eligible_outwardDyadicShell {n : ℕ}
    (z : Ambient n) {r r₀ : ℝ} (hr : 0 < r) :
    outwardAnnulus z r r₀ ⊆
      ⋃ j, if r * (2 : ℝ) ^ (j + 2) ≤ r₀ then outwardDyadicShell z r j else ∅ := by
  intro x hx
  rcases hx with ⟨hlow, hupp⟩
  have hd : 0 < dist x z := lt_of_lt_of_le (by nlinarith [hr]) hlow
  have hratio : 1 ≤ dist x z / r := by
    rw [le_div_iff₀ hr]
    nlinarith
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  have hkpos : k ≠ 0 := by
    intro hkzero
    subst k
    norm_num at hk₂
    rw [div_lt_iff₀ hr] at hk₂
    linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
  refine Set.mem_iUnion.2 ⟨j, ?_⟩
  have houter : dist x z < r * (2 : ℝ) ^ (j + 2) := by
    rw [div_lt_iff₀ hr] at hk₂
    simpa [mul_comm] using hk₂
  have hinner : r * (2 : ℝ) ^ (j + 1) ≤ dist x z := by
    rw [le_div_iff₀ hr] at hk₁
    simpa [mul_comm] using hk₁
  have hcut : r * (2 : ℝ) ^ (j + 2) ≤ r₀ := by
    calc
      r * (2 : ℝ) ^ (j + 2) = 2 * (r * 2 ^ (j + 1)) := by
        rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
        ring
      _ ≤ 2 * dist x z := mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ ≤ r₀ := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at hupp
        linarith
  simp only [hcut, ↓reduceIte]
  constructor
  · simpa only [Metric.mem_ball] using houter
  · simpa only [Metric.mem_ball] using not_lt.mpr hinner

/-- Actual far-field power estimate on the filled annulus
`2r ≤ dist(x,z) ≤ r₀/2`, from local Frostman information at `z`. -/
theorem centered_lintegral_outwardAnnulus_rpow_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r r₀ : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α) :
    ∫⁻ x in outwardAnnulus z r r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (s - α)))⁻¹ := by
  calc
    _ ≤ ∫⁻ x in ⋃ j,
        if r * (2 : ℝ) ^ (j + 2) ≤ r₀ then outwardDyadicShell z r j else ∅,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_mono_set (outwardAnnulus_subset_iUnion_eligible_outwardDyadicShell z hr)
    _ ≤ _ := centered_lintegral_iUnion_eligible_outwardDyadicShell_le μ z hr hK hcenter hα

/-- The finite outer portion of a local ball, separated from the pole by
`r₀ / 2`. -/
noncomputable def outerLocalRegion {n : ℕ} (z : Ambient n) (r₀ : ℝ) : Set (Ambient n) :=
  Metric.ball z r₀ \ Metric.ball z (r₀ / 2)

/-- A total-mass bound for the portion of the local ball outside `r₀ / 2`.
Unlike the inner estimate, this needs no shell sum. -/
theorem centered_lintegral_outerLocalRegion_rpow_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α) :
    ∫⁻ x in outerLocalRegion z r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal ((r₀ / 2) ^ (-α)) * ENNReal.ofReal (K * r₀ ^ s) := by
  calc
    _ ≤ ∫⁻ _x in outerLocalRegion z r₀,
        ENNReal.ofReal ((r₀ / 2) ^ (-α)) ∂μ := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff'
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)).mpr
      exact ae_of_all _ fun x hx => by
        apply ENNReal.ofReal_le_ofReal
        apply Real.rpow_le_rpow_of_nonpos
        · exact div_pos hr₀ (by norm_num)
        · rw [← dist_eq_norm]
          exact not_lt.mp (by simpa [outerLocalRegion, Metric.mem_ball] using hx.2)
        · linarith
    _ = ENNReal.ofReal ((r₀ / 2) ^ (-α)) * μ (outerLocalRegion z r₀) :=
      setLIntegral_const _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      calc
        μ (outerLocalRegion z r₀) ≤ μ (Metric.ball z r₀) := measure_mono (fun x hx => hx.1)
        _ ≤ _ := hcenter r₀ hr₀ le_rfl
      exact bot_le

/-- The full local far region, split at radius `r₀ / 2`. -/
noncomputable def localFarRegion {n : ℕ} (z : Ambient n) (r r₀ : ℝ) : Set (Ambient n) :=
  Metric.ball z r₀ \ Metric.ball z (2 * r)

theorem localFarRegion_subset_outwardAnnulus_union_outerLocalRegion {n : ℕ}
    (z : Ambient n) {r r₀ : ℝ} (_hr : 0 < r) :
    localFarRegion z r r₀ ⊆ outwardAnnulus z r r₀ ∪ outerLocalRegion z r₀ := by
  intro x hx
  by_cases h : dist x z ≤ r₀ / 2
  · left
    constructor
    · exact not_lt.mp (by simpa [localFarRegion, Metric.mem_ball] using hx.2)
    · exact h
  · right
    constructor
    · exact hx.1
    · rw [Metric.mem_ball]
      exact not_lt.mpr (not_le.mp h).le

/-- Combined local far-field estimate: a geometric inner-annulus term plus
the elementary total-mass outer term. -/
theorem centered_lintegral_localFarRegion_rpow_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r r₀ : ℝ} (hr : 0 < r)
    (hr₀ : 0 < r₀) (hK : 0 ≤ K) (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α) :
    ∫⁻ x in localFarRegion z r r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (s - α)))⁻¹ +
        ENNReal.ofReal ((r₀ / 2) ^ (-α)) * ENNReal.ofReal (K * r₀ ^ s) := by
  calc
    _ ≤ ∫⁻ x in outwardAnnulus z r r₀ ∪ outerLocalRegion z r₀,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_mono_set (localFarRegion_subset_outwardAnnulus_union_outerLocalRegion z hr)
    _ ≤ ∫⁻ x in outwardAnnulus z r r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ +
        ∫⁻ x in outerLocalRegion z r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_union_le _ _ _
    _ ≤ _ := add_le_add
      (centered_lintegral_outwardAnnulus_rpow_le μ z hr hK hcenter hα)
      (centered_lintegral_outerLocalRegion_rpow_le μ z hr₀ hcenter hα)

/-- The portion of the global far field outside the local cutoff ball. -/
noncomputable def globalOuterRegion {n : ℕ} (z : Ambient n) (r₀ : ℝ) : Set (Ambient n) :=
  (Metric.ball z r₀)ᶜ

theorem lintegral_globalOuterRegion_rpow_le {n : ℕ} {α : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hα : 0 ≤ α) :
    ∫⁻ x in globalOuterRegion z r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (r₀ ^ (-α)) * μ Set.univ := by
  calc
    _ ≤ ∫⁻ _x in globalOuterRegion z r₀, ENNReal.ofReal (r₀ ^ (-α)) ∂μ := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).mpr
      exact ae_of_all _ fun x hx => by
        apply ENNReal.ofReal_le_ofReal
        apply Real.rpow_le_rpow_of_nonpos hr₀
        · rw [← dist_eq_norm]
          exact not_lt.mp (by simpa [globalOuterRegion, Metric.mem_ball] using hx)
        · linarith
    _ = ENNReal.ofReal (r₀ ^ (-α)) * μ (globalOuterRegion z r₀) := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ _)) bot_le

/-- All points outside `B(z,2r)` are either in the local far region or
outside the local cutoff ball, provided `2r ≤ r₀`. -/
theorem globalFar_subset_localFar_union_globalOuter {n : ℕ} (z : Ambient n)
    {r r₀ : ℝ} (_hrr₀ : 2 * r ≤ r₀) :
    (Metric.ball z (2 * r))ᶜ ⊆ localFarRegion z r r₀ ∪ globalOuterRegion z r₀ := by
  intro x hx
  by_cases h : x ∈ Metric.ball z r₀
  · left
    exact ⟨h, hx⟩
  · right
    exact h

/-- Global far-tail estimate before the elementary final absorption of its
two cutoff-scale constants. -/
theorem centered_lintegral_globalFar_rpow_le {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) {r r₀ : ℝ} (hr : 0 < r)
    (hr₀ : 0 < r₀) (hrr₀ : 2 * r ≤ r₀) (hK : 0 ≤ K)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) (hα : 0 ≤ α) :
    ∫⁻ x in (Metric.ball z (2 * r))ᶜ, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
      ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (s - α)))⁻¹ +
        ENNReal.ofReal ((r₀ / 2) ^ (-α)) * ENNReal.ofReal (K * r₀ ^ s) +
          ENNReal.ofReal (r₀ ^ (-α)) * μ Set.univ := by
  calc
    _ ≤ ∫⁻ x in localFarRegion z r r₀ ∪ globalOuterRegion z r₀,
        ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_mono_set (globalFar_subset_localFar_union_globalOuter z hrr₀)
    _ ≤ ∫⁻ x in localFarRegion z r r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ +
        ∫⁻ x in globalOuterRegion z r₀, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ :=
      lintegral_union_le _ _ _
    _ ≤ _ := add_le_add
      (centered_lintegral_localFarRegion_rpow_le μ z hr hr₀ hK hcenter hα)
      (lintegral_globalOuterRegion_rpow_le μ z hr₀ hα)

/-- The radial integral over the entire far field admits a uniform power
bound, using finite mass beyond the largest Frostman radius. -/
theorem exists_uniform_lintegral_globalFar_rpow_le_power {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K)
    (hα : 0 ≤ α) (hsα : s < α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : Ambient n,
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) →
      ∀ r : ℝ, 0 < r → r ≤ r₀ / 4 →
      ∫⁻ x in (Metric.ball z (2 * r))ᶜ, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
        C * ENNReal.ofReal (r ^ (s - α)) := by
  let I := (1 - ENNReal.ofReal ((2 : ℝ) ^ (s - α)))⁻¹
  let A := ENNReal.ofReal (K * (2 : ℝ) ^ (2 * s - α)) * I
  let B := ENNReal.ofReal ((r₀ / 2) ^ (-α)) * ENNReal.ofReal (K * r₀ ^ s)
  let D := ENNReal.ofReal (r₀ ^ (-α)) * μ univ
  let q := ENNReal.ofReal ((r₀ / 4) ^ (s - α))
  have hI : I ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ne_of_gt (tsub_pos_iff_lt.mpr (ennreal_two_rpow_sub_lt_one hsα)))
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  have hq : q ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))
  have hq' : q ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨A + (B + D) / q, ENNReal.add_ne_top.mpr
    ⟨hA, ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hB, hD⟩) hq⟩, fun z hcenter r hr hr' => ?_⟩
  have hsmall : 2 * r ≤ r₀ := by linarith
  let p := ENNReal.ofReal (r ^ (s - α))
  have hqp : q ≤ p := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hr hr' (sub_nonpos.mpr hsα.le))
  have hbase := centered_lintegral_globalFar_rpow_le μ z hr hr₀ hsmall hK hcenter hα
  have hfactor : ENNReal.ofReal (K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α)) * I = A * p := by
    dsimp only [A, p]
    rw [show K * r ^ (s - α) * (2 : ℝ) ^ (2 * s - α) =
      (K * (2 : ℝ) ^ (2 * s - α)) * r ^ (s - α) by ring,
      ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  change _ ≤ (A + (B + D) / q) * p
  calc
    _ ≤ (A * p + B) + D := by simpa only [hfactor, I, B, D] using hbase
    _ = A * p + ((B + D) / q) * q := by
      rw [ENNReal.div_mul_cancel hq hq', add_assoc]
    _ ≤ A * p + ((B + D) / q) * p := by gcongr
    _ = _ := (add_mul _ _ _).symm

theorem exists_centered_lintegral_globalFar_rpow_le_power {n : ℕ} {s α K : ℝ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (z : Ambient n)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s))
    (hα : 0 ≤ α) (hsα : s < α) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ / 4 →
      ∫⁻ x in (Metric.ball z (2 * r))ᶜ, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤
        C * ENNReal.ofReal (r ^ (s - α)) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_lintegral_globalFar_rpow_le_power μ hr₀ hK hα hsα
  exact ⟨C, hC, hb z hcenter⟩

/-- A positive centered Frostman exponent rules out an atom at the center. -/
theorem measure_singleton_eq_zero_of_centered_frostman {n : ℕ} {s K r₀ : ℝ}
    (μ : Measure (Ambient n)) (z : Ambient n) (hs : 0 < s) (hr₀ : 0 < r₀)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) :
    μ {z} = 0 := by
  have hc : Continuous (fun r : ℝ => ENNReal.ofReal (K * r ^ s)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (K * r ^ s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne', mul_zero, ENNReal.ofReal_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r₀ :=
    (show ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ Iio r₀ from Iio_mem_nhds hr₀).filter_mono nhdsWithin_le_nhds
  refine le_antisymm ?_ bot_le
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hsmall
  have hp : 0 < r := hr
  have hsingle : ({z} : Set (Ambient n)) ⊆ Metric.ball z r :=
    singleton_subset_iff.mpr (Metric.mem_ball_self hp)
  exact (measure_mono hsingle).trans (hcenter r hp (le_of_lt hsmall))

end Codimension
