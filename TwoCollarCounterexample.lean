module
public import Mathlib

@[expose] public section

/-!
# TwoCollarCounterexample — a gapped model in which the uniform two-collar inequality fails

Abstract model. Three independent stationary Gaussian AR(1) modes with coefficients
`1/6, 1/3, 1/2`, mode variances `A_l = d + Σ_k 1/(1 - λ_k λ_l)`, independent observation noise of
variance `d² + 3d`, observation `O_t` = sum of the modes plus noise, and the reading
`F = 19 O₀ - 126 O₋₁ + 180 O₋₂`.

* Stage A (exact arithmetic on the coefficients):
  `b_n = 3(1/6)^n - 3(1/3)^n + (1/2)^n`, `v_j = Σ_{n ≥ j} b_n²`;
  `b₁ = b₂ = 0`, closed form of `v_j` from six geometric series, `v₁ = v₂ = v₃ = 331/157080`,
  no `t ∈ (0,1)` with `v₂ + v₃ ≤ (t + t²) v₁`, and the decay `v_j ≤ (1/4)^j Var F`
  for every noise parameter `d ≥ 0`.
* Stage B (the predictor, computed at `d = 0` only): in any real Hilbert space carrying an
  orthonormal family of innovations `e : ℤ → H`, the backward moving-average model
  `O_t = Σ_k Σ_m λ_k^m e_{t+m}` has exactly the three-mode autocovariance `Σ_l A_l λ_l^h`
  (`inner_O_O`), the closed span of the future observations `{O_s : s ≥ j}` equals the closed
  span of the future innovations `{e_s : s ≥ j}` (`Kfut_eq_Efut`, the minimum-phase / Wold step,
  by telescoping inversion of `D(S) O_t = 3e_t - 2e_{t+1} + (11/36)e_{t+2}`), and the orthogonal
  projection of `F` onto it is `Σ_{n ≥ j} b_n e_n` with squared norm `v_j`
  (`predictor_variance`, every `j : ℕ`).  Also `‖F‖² = Var F` (`norm_F_sq`).  The `d > 0`
  case (a cubic minimum-phase factor) is not formalized here.
* Stage C (operator-norm form of the retention bound): if `K ≤ M` are closed subspaces and the
  projection onto `M` of the reading is the image under an isometry of `T^j g`, with
  `‖T‖ ≤ q` and `‖g‖ ≤ ‖F‖`, then `‖P_K F‖² ≤ q^{2j} ‖F‖²`.

Outside the kernel (modelling steps): that the Gaussian process (modes plus noise) is realised by
i.i.d. standard Gaussian innovations with the proved covariance (a Gaussian law is fixed by its
covariance), and that jointly Gaussian conditional expectation is the orthogonal projection onto
the closed linear span (Stage B); the Markov / independent-noise identity
`E[F | X_j, N_{≥j}] = (T*^j g)(X_j)` with `g = E[F | X₀]` (Stage C hypothesis).

Scope: the model shows that a spectral gap does not imply the uniform two-collar inequality for
every reading (the reading here is linear; its bounded sign is treated outside the kernel). It does not refute the restarted-budget hypothesis, and it is not a
lattice gauge theory.
-/

noncomputable section

set_option linter.unusedSectionVars false

open scoped InnerProductSpace
open Finset Filter Topology

namespace TwoCollar

/-! ## Stage A -/

/-- The innovation coefficients of the reading `F` against the future innovations. -/
def b (n : ℕ) : ℝ := 3 * (1/6 : ℝ) ^ n - 3 * (1/3 : ℝ) ^ n + (1/2 : ℝ) ^ n

/-- (A1) -/
theorem b_one : b 1 = 0 := by norm_num [b]

/-- (A1) -/
theorem b_two : b 2 = 0 := by norm_num [b]

/-- The future-only predictor variance `v_j = Σ_{n ≥ j} b_n²`. -/
def v (j : ℕ) : ℝ := ∑' n : ℕ, b (n + j) ^ 2

/-- Closed form of `v_j`, from the six product ratios `1/36, 1/9, 1/4, 1/18, 1/12, 1/6`. -/
def vClosed (j : ℕ) : ℝ :=
  9 * (36/35) * (1/36 : ℝ) ^ j + 9 * (9/8) * (1/9 : ℝ) ^ j + (4/3) * (1/4 : ℝ) ^ j
    - 18 * (18/17) * (1/18 : ℝ) ^ j + 6 * (12/11) * (1/12 : ℝ) ^ j - 6 * (6/5) * (1/6 : ℝ) ^ j

theorem b_sq (n : ℕ) :
    b n ^ 2 = 9 * (1/36 : ℝ) ^ n + 9 * (1/9 : ℝ) ^ n + (1/4 : ℝ) ^ n
      - 18 * (1/18 : ℝ) ^ n + 6 * (1/12 : ℝ) ^ n - 6 * (1/6 : ℝ) ^ n := by
  have e1 : (1/36 : ℝ) ^ n = (1/6 : ℝ) ^ n * (1/6 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have e2 : (1/9 : ℝ) ^ n = (1/3 : ℝ) ^ n * (1/3 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have e3 : (1/4 : ℝ) ^ n = (1/2 : ℝ) ^ n * (1/2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have e4 : (1/18 : ℝ) ^ n = (1/6 : ℝ) ^ n * (1/3 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have e5 : (1/12 : ℝ) ^ n = (1/6 : ℝ) ^ n * (1/2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have e6 : (1/6 : ℝ) ^ n = (1/3 : ℝ) ^ n * (1/2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [b]; linear_combination (-9) * e1 - 9 * e2 - e3 + 18 * e4 - 6 * e5 + 6 * e6

/-- The geometric tail `Σ_n r^(n+j) = r^j / (1 - r)`. -/
theorem hasSum_geom_tail {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (j : ℕ) :
    HasSum (fun n : ℕ => r ^ (n + j)) (r ^ j * (1 - r)⁻¹) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (r ^ j)
  have hf : (fun n : ℕ => r ^ (n + j)) = fun n => r ^ j * r ^ n := by
    funext n; rw [pow_add]; ring
  rw [hf]; exact this

/-- (A2) `v_j` is the sum of the six geometric tails. -/
theorem hasSum_v (j : ℕ) : HasSum (fun n : ℕ => b (n + j) ^ 2) (vClosed j) := by
  have h1 := (hasSum_geom_tail (r := 1/36) (by norm_num) (by norm_num) j).mul_left 9
  have h2 := (hasSum_geom_tail (r := 1/9) (by norm_num) (by norm_num) j).mul_left 9
  have h3 := hasSum_geom_tail (r := 1/4) (by norm_num) (by norm_num) j
  have h4 := (hasSum_geom_tail (r := 1/18) (by norm_num) (by norm_num) j).mul_left 18
  have h5 := (hasSum_geom_tail (r := 1/12) (by norm_num) (by norm_num) j).mul_left 6
  have h6 := (hasSum_geom_tail (r := 1/6) (by norm_num) (by norm_num) j).mul_left 6
  have key := ((((h1.add h2).add h3).sub h4).add h5).sub h6
  have hf : (fun n : ℕ => b (n + j) ^ 2) = fun n => 9 * (1/36 : ℝ) ^ (n + j)
      + 9 * (1/9 : ℝ) ^ (n + j) + (1/4 : ℝ) ^ (n + j) - 18 * (1/18 : ℝ) ^ (n + j)
      + 6 * (1/12 : ℝ) ^ (n + j) - 6 * (1/6 : ℝ) ^ (n + j) := by
    funext n; rw [b_sq]
  have hv : vClosed j = 9 * ((1/36 : ℝ) ^ j * (1 - 1/36)⁻¹) + 9 * ((1/9 : ℝ) ^ j * (1 - 1/9)⁻¹)
      + (1/4 : ℝ) ^ j * (1 - 1/4)⁻¹ - 18 * ((1/18 : ℝ) ^ j * (1 - 1/18)⁻¹)
      + 6 * ((1/12 : ℝ) ^ j * (1 - 1/12)⁻¹) - 6 * ((1/6 : ℝ) ^ j * (1 - 1/6)⁻¹) := by
    simp only [vClosed]; norm_num; ring
  rw [hf, hv]
  exact key

/-- (A2) closed form. -/
theorem v_eq (j : ℕ) : v j = vClosed j := (hasSum_v j).tsum_eq

theorem v_one : v 1 = 331 / 157080 := by rw [v_eq]; norm_num [vClosed]

theorem v_two : v 2 = 331 / 157080 := by rw [v_eq]; norm_num [vClosed]

theorem v_three : v 3 = 331 / 157080 := by rw [v_eq]; norm_num [vClosed]

theorem v_four : v 4 = 11329 / 8482320 := by rw [v_eq]; norm_num [vClosed]

/-- (A2) the plateau `v₁ = v₂ = v₃ = 331/157080`. -/
theorem v_plateau : v 1 = 331 / 157080 ∧ v 2 = 331 / 157080 ∧ v 3 = 331 / 157080 :=
  ⟨v_one, v_two, v_three⟩

/-- (A3) the uniform relative two-collar t-form fails: no `t ∈ (0,1)` satisfies
`v₂ + v₃ ≤ (t + t²) v₁`. -/
theorem no_two_collar_t : ¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v 2 + v 3 ≤ (t + t ^ 2) * v 1 := by
  rintro ⟨t, h0, h1, h⟩
  rw [v_one, v_two, v_three] at h
  nlinarith

/-! ### The gap side: `v_j ≤ (1/4)^j Var F` for every `d ≥ 0` -/

/-- The AR(1) coefficients. -/
def lam : Fin 3 → ℝ := ![1/6, 1/3, 1/2]

/-- The reading's lag coefficients: `F = 19 O₀ - 126 O₋₁ + 180 O₋₂`. -/
def coef : Fin 3 → ℝ := ![19, -126, 180]

/-- Mode variances `A_l = d + Σ_k 1/(1 - λ_k λ_l)`. -/
def modeVar (d : ℝ) (l : Fin 3) : ℝ := d + ∑ k : Fin 3, 1 / (1 - lam k * lam l)

/-- Observation-noise variance `d² + 3d`. -/
def noiseVar (d : ℝ) : ℝ := d ^ 2 + 3 * d

/-- Autocovariance of the observation at lag `h`: `Σ_l A_l λ_l^h + [h = 0] (d² + 3d)`. -/
def cov (d : ℝ) (h : ℕ) : ℝ :=
  (∑ l : Fin 3, modeVar d l * lam l ^ h) + if h = 0 then noiseVar d else 0

/-- `Var F = Σ_{i,i'} c_i c_{i'} r(|i - i'|)`. -/
def varF (d : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ i' : Fin 3, coef i * coef i' * cov d (Int.natAbs ((i : ℤ) - (i' : ℤ)))

theorem varF_eq (d : ℝ) : varF d = 48637 * d ^ 2 + 244334 * d + 51962849731 / 157080 := by
  simp [varF, cov, modeVar, noiseVar, Fin.sum_univ_three, lam, coef]
  norm_num
  ring

/-- (A4) the gap side, for every noise parameter `d ≥ 0`. -/
theorem v_le_quarter_pow_varF (d : ℝ) (hd : 0 ≤ d) (j : ℕ) :
    v j ≤ (1/4 : ℝ) ^ j * varF d := by
  rw [v_eq, varF_eq]
  set x := (1/4 : ℝ) ^ j with hx
  have hx0 : 0 ≤ x := by positivity
  have p1 : (1/36 : ℝ) ^ j = x * (1/9 : ℝ) ^ j := by rw [hx, ← mul_pow]; norm_num
  have p2 : (1/9 : ℝ) ^ j = x * (4/9 : ℝ) ^ j := by rw [hx, ← mul_pow]; norm_num
  have p4 : (1/18 : ℝ) ^ j = x * (2/9 : ℝ) ^ j := by rw [hx, ← mul_pow]; norm_num
  have p5 : (1/12 : ℝ) ^ j = x * (1/3 : ℝ) ^ j := by rw [hx, ← mul_pow]; norm_num
  have p6 : (1/6 : ℝ) ^ j = x * (2/3 : ℝ) ^ j := by rw [hx, ← mul_pow]; norm_num
  have a1 : (1/9 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a2 : (4/9 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a5 : (1/3 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a4 : 0 ≤ (2/9 : ℝ) ^ j := by positivity
  have a6 : 0 ≤ (2/3 : ℝ) ^ j := by positivity
  have hbound : vClosed j ≤ x * (251891 / 9240) := by
    simp only [vClosed]
    rw [p1, p2, p4, p5, p6]
    nlinarith [mul_le_mul_of_nonneg_left a1 hx0, mul_le_mul_of_nonneg_left a2 hx0,
      mul_le_mul_of_nonneg_left a5 hx0, mul_nonneg hx0 a4, mul_nonneg hx0 a6]
  have hV : (251891 / 9240 : ℝ) ≤ 48637 * d ^ 2 + 244334 * d + 51962849731 / 157080 := by
    nlinarith [sq_nonneg d]
  calc vClosed j ≤ x * (251891 / 9240) := hbound
    _ ≤ x * (48637 * d ^ 2 + 244334 * d + 51962849731 / 157080) :=
        mul_le_mul_of_nonneg_left hV hx0

/-! ## Stage B: the predictor (d = 0), in a real Hilbert space of innovations -/

section StageB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An AR(1) mode in backward innovation form, `X^r_t = Σ_{m ≥ 0} r^m e_{t+m}`. -/
def X (e : ℤ → H) (r : ℝ) (t : ℤ) : H := ∑' m : ℕ, r ^ m • e (t + m)

/-- Closed span of the future innovations `{e_s : s ≥ j}`. -/
abbrev Efut (e : ℤ → H) (j : ℤ) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range fun s : ℕ => e (j + s))).topologicalClosure

variable {e : ℤ → H}

theorem mem_of_hasSum {K : Submodule ℝ H} (hK : IsClosed (K : Set H)) {f : ℕ → H} {x : H}
    (hf : HasSum f x) (hmem : ∀ n, f n ∈ K) : x ∈ K :=
  hK.mem_of_tendsto hf.tendsto_sum_nat
    (Eventually.of_forall fun _ => K.sum_mem fun n _ => hmem n)

theorem summable_X (he : Orthonormal ℝ e) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℤ) :
    Summable fun m : ℕ => r ^ m • e (t + m) := by
  refine Summable.of_norm ?_
  have : (fun m : ℕ => ‖r ^ m • e (t + m)‖) = fun m => r ^ m := by
    funext m; rw [norm_smul, he.1, mul_one, Real.norm_eq_abs, abs_pow, abs_of_nonneg h0]
  rw [this]; exact summable_geometric_of_lt_one h0 h1

theorem X_succ (he : Orthonormal ℝ e) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℤ) :
    X e r t = e t + r • X e r (t + 1) := by
  rw [X, (summable_X he h0 h1 t).tsum_eq_zero_add, X,
    ← (summable_X he h0 h1 (t + 1)).tsum_const_smul]
  congr 1
  · simp
  · congr 1; funext m; rw [smul_smul, pow_succ, mul_comm]; congr 2; push_cast; ring

theorem X_shift (he : Orthonormal ℝ e) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℤ) (m : ℕ) :
    X e r t = ∑ n ∈ range m, r ^ n • e (t + n) + r ^ m • X e r (t + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, sum_range_succ, X_succ he h0 h1 (t + m)]
    have hidx : t + ((m : ℕ) : ℤ) + 1 = t + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, smul_add, smul_smul, ← pow_succ]; abel

theorem e_mem_Efut {j s : ℤ} (h : j ≤ s) : e s ∈ Efut e j := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨(s - j).toNat, ?_⟩
  simp only
  rw [Int.toNat_of_nonneg (by omega)]; congr 1; ring

theorem Efut_anti {j k : ℤ} (h : j ≤ k) : Efut e k ≤ Efut e j := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rw [Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  exact e_mem_Efut (by omega)

theorem X_mem_Efut (he : Orthonormal ℝ e) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℤ) :
    X e r t ∈ Efut e t :=
  mem_of_hasSum (Submodule.isClosed_topologicalClosure _) (summable_X he h0 h1 t).hasSum
    fun m => Submodule.smul_mem _ _ (e_mem_Efut (by omega))

/-- A past innovation is orthogonal to the closed future span. -/
theorem e_mem_orth (he : Orthonormal ℝ e) {n j : ℤ} (h : n < j) : e n ∈ (Efut e j)ᗮ := by
  have hle : Efut e j ≤ (ℝ ∙ e n)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact he.2 (by omega)
  rw [Submodule.mem_orthogonal]
  intro u hu
  have := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hle hu)
  rw [real_inner_comm]; exact this

theorem inner_e_eq_zero (he : Orthonormal ℝ e) {n j : ℤ} (h : n < j) {x : H}
    (hx : x ∈ Efut e j) : ⟪e n, x⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal' _ _).1 (e_mem_orth he h) x hx

theorem inner_e_X_self (he : Orthonormal ℝ e) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℤ) :
    ⟪e t, X e r t⟫_ℝ = 1 := by
  rw [X_succ he h0 h1 t, inner_add_right, real_inner_self_eq_norm_sq, he.1, real_inner_smul_right,
    inner_e_eq_zero he (lt_add_one t) (X_mem_Efut he h0 h1 _)]
  norm_num

theorem inner_e_X (he : Orthonormal ℝ e) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℤ) (m : ℕ) :
    ⟪e (t + m), X e r t⟫_ℝ = r ^ m := by
  rw [X_shift he h0 h1 t m, inner_add_right, inner_sum, sum_eq_zero, real_inner_smul_right,
    inner_e_X_self he h0 h1]
  · ring
  intro n hn
  rw [real_inner_smul_right, he.2 (by simp at hn; omega), mul_zero]

/-- Same-time cross-covariance of two modes: `⟪X^r_t, X^s_t⟫ = 1/(1 - rs)`. -/
theorem inner_X_X (he : Orthonormal ℝ e) {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (t : ℤ) : ⟪X e r t, X e s t⟫_ℝ = (1 - r * s)⁻¹ := by
  have h2 := (innerSL ℝ (X e s t)).hasSum (summable_X he hr0 hr1 t).hasSum
  have h3 : (fun m : ℕ => (innerSL ℝ (X e s t)) (r ^ m • e (t + m))) = fun m => (r * s) ^ m := by
    funext m
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, inner_e_X he hs0 hs1, mul_pow]
  rw [h3, innerSL_apply_apply] at h2
  rw [real_inner_comm]
  exact h2.unique (hasSum_geometric_of_lt_one (mul_nonneg hr0 hs0)
    (by nlinarith [mul_le_mul hr1.le hs1.le hs0 zero_le_one]))

/-- Lagged cross-covariance: `⟪X^r_t, X^s_{t+h}⟫ = r^h/(1 - rs)`. -/
theorem inner_X_X_lag (he : Orthonormal ℝ e) {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (t : ℤ) (h : ℕ) :
    ⟪X e r t, X e s (t + h)⟫_ℝ = r ^ h * (1 - r * s)⁻¹ := by
  rw [X_shift he hr0 hr1 t h, inner_add_left, sum_inner, sum_eq_zero, real_inner_smul_left,
    inner_X_X he hr0 hr1 hs0 hs1, zero_add]
  intro n hn
  rw [real_inner_smul_left, inner_e_eq_zero he (by simp at hn; omega) (X_mem_Efut he hs0 hs1 _),
    mul_zero]

/-! ### The three-mode model at `d = 0` -/

@[simp] theorem lam_zero : lam 0 = 1/6 := rfl
@[simp] theorem lam_one' : lam 1 = 1/3 := rfl
@[simp] theorem lam_two : lam 2 = 1/2 := rfl
@[simp] theorem coef_zero : coef 0 = 19 := rfl
@[simp] theorem coef_one : coef 1 = -126 := rfl
@[simp] theorem coef_two : coef 2 = 180 := rfl

theorem lam_nonneg (k : Fin 3) : 0 ≤ lam k := by fin_cases k <;> norm_num [lam]

theorem lam_lt_one (k : Fin 3) : lam k < 1 := by fin_cases k <;> norm_num [lam]

/-- Observation `O_t = X¹_t + X²_t + X³_t` (backward innovation form, `d = 0`). -/
def O (e : ℤ → H) (t : ℤ) : H := ∑ k : Fin 3, X e (lam k) t

/-- The reading `F = 19 O₀ - 126 O₋₁ + 180 O₋₂`. -/
def Fread (e : ℤ → H) : H := (19 : ℝ) • O e 0 - (126 : ℝ) • O e (-1) + (180 : ℝ) • O e (-2)

/-- Closed span of the future observations `{O_s : s ≥ j}`. -/
abbrev Kfut (e : ℤ → H) (j : ℤ) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range fun s : ℕ => O e (j + s))).topologicalClosure

/-- The collapsed weights `Σ_i c_i λ_k^i = (3, -3, 1)`. -/
def wt : Fin 3 → ℝ := ![3, -3, 1]

@[simp] theorem wt_zero : wt 0 = 3 := rfl
@[simp] theorem wt_one : wt 1 = -3 := rfl
@[simp] theorem wt_two : wt 2 = 1 := rfl

theorem wt_eq (k : Fin 3) : wt k = ∑ i : Fin 3, coef i * lam k ^ (i : ℕ) := by
  fin_cases k <;> simp [Fin.sum_univ_three, wt, lam, coef] <;> norm_num

theorem wt_sum_pow (n : ℕ) : ∑ k : Fin 3, wt k * lam k ^ n = b n := by
  simp [Fin.sum_univ_three, b]; ring

/-- The candidate predictor `G_j = Σ_k w_k λ_k^j X^k_j = Σ_{n ≥ j} b_n e_n`. -/
def G (e : ℤ → H) (j : ℕ) : H := ∑ k : Fin 3, (wt k * lam k ^ j) • X e (lam k) j

/-- (B, covariance) the backward moving-average model has exactly the three-mode covariance
`Σ_l A_l λ_l^h` (at `d = 0`). -/
theorem inner_O_O (he : Orthonormal ℝ e) (t : ℤ) (h : ℕ) :
    ⟪O e t, O e (t + h)⟫_ℝ = cov 0 h := by
  simp only [O, sum_inner, inner_sum,
    inner_X_X_lag he (lam_nonneg _) (lam_lt_one _) (lam_nonneg _) (lam_lt_one _)]
  simp only [cov, modeVar, noiseVar, Fin.sum_univ_three, lam]
  norm_num
  ring

theorem F_decomp (he : Orthonormal ℝ e) :
    Fread e = G e 0 + ((540 : ℝ) • e (-2) + (-198 : ℝ) • e (-1)) := by
  have h1 : ∀ k, X e (lam k) (-1) = e (-1) + lam k • X e (lam k) 0 := fun k => by
    have := X_succ he (lam_nonneg k) (lam_lt_one k) (-1); norm_num at this; exact this
  have h2 : ∀ k, X e (lam k) (-2) = e (-2) + lam k • X e (lam k) (-1) := fun k => by
    have := X_succ he (lam_nonneg k) (lam_lt_one k) (-2); norm_num at this; exact this
  simp only [Fread, O, G, h2, h1, Fin.sum_univ_three, lam_zero, lam_one', lam_two, wt_zero,
    wt_one, wt_two]
  norm_num
  module

theorem G_succ (he : Orthonormal ℝ e) (j : ℕ) : G e j = b j • e j + G e (j + 1) := by
  rw [← wt_sum_pow]
  simp only [G]
  have hc : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
  rw [hc]
  simp only [fun k => X_succ he (lam_nonneg k) (lam_lt_one k) (j : ℤ), Fin.sum_univ_three]
  module

theorem G_mem (he : Orthonormal ℝ e) (j : ℕ) : G e j ∈ Efut e j :=
  Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (X_mem_Efut he (lam_nonneg k) (lam_lt_one k) _)

theorem F_sub_G_mem (he : Orthonormal ℝ e) (j : ℕ) : Fread e - G e j ∈ (Efut e j)ᗮ := by
  induction j with
  | zero =>
    rw [F_decomp he, add_sub_cancel_left]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (e_mem_orth he (by norm_num)))
      (Submodule.smul_mem _ _ (e_mem_orth he (by norm_num)))
  | succ j ih =>
    have hle : (Efut e j)ᗮ ≤ (Efut e ((j + 1 : ℕ) : ℤ))ᗮ :=
      Submodule.orthogonal_le (Efut_anti (by push_cast; omega))
    have heq : Fread e - G e (j + 1) = (Fread e - G e j) + b j • e j := by
      rw [G_succ he j]; abel
    rw [heq]
    exact Submodule.add_mem _ (hle ih)
      (Submodule.smul_mem _ _ (e_mem_orth he (by push_cast; omega)))

theorem vClosed_abc (j : ℕ) :
    vClosed j = (324/35) * ((1/6 : ℝ) ^ j) ^ 2 + (81/8) * ((1/3 : ℝ) ^ j) ^ 2
      + (4/3) * ((1/2 : ℝ) ^ j) ^ 2 - (324/17) * ((1/6 : ℝ) ^ j * (1/3 : ℝ) ^ j)
      + (72/11) * ((1/6 : ℝ) ^ j * (1/2 : ℝ) ^ j) - (36/5) * ((1/3 : ℝ) ^ j * (1/2 : ℝ) ^ j) := by
  have e1 : (1/36 : ℝ) ^ j = ((1/6 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (1/9 : ℝ) ^ j = ((1/3 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e3 : (1/4 : ℝ) ^ j = ((1/2 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e4 : (1/18 : ℝ) ^ j = (1/6 : ℝ) ^ j * (1/3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have e5 : (1/12 : ℝ) ^ j = (1/6 : ℝ) ^ j * (1/2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have e6 : (1/6 : ℝ) ^ j = (1/3 : ℝ) ^ j * (1/2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  rw [vClosed]
  linear_combination (324/35) * e1 + (81/8) * e2 + (4/3) * e3 - (324/17) * e4 + (72/11) * e5
    - (36/5) * e6

theorem norm_G_sq (he : Orthonormal ℝ e) (j : ℕ) : ‖G e j‖ ^ 2 = v j := by
  rw [v_eq, vClosed_abc, ← real_inner_self_eq_norm_sq (G e j)]
  simp only [G, sum_inner, inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right,
    inner_X_X he (lam_nonneg _) (lam_lt_one _) (lam_nonneg _) (lam_lt_one _), Fin.sum_univ_three]
  simp only [lam_zero, lam_one', lam_two, wt_zero, wt_one, wt_two]
  norm_num
  ring

/-! ### The minimum-phase (Wold) step: the future observations span the future innovations -/

/-- Telescoping inversion of a first-order factor `1 - aS` with `0 ≤ a < 1`. -/
theorem mem_of_telescope {K : Submodule ℝ H} (hK : IsClosed (K : Set H)) (U : ℕ → H) (C : ℝ)
    (hU : ∀ n, ‖U n‖ ≤ C) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hstep : ∀ n, U n - a • U (n + 1) ∈ K) : U 0 ∈ K := by
  have hpart : ∀ N : ℕ, U 0 - a ^ N • U N ∈ K := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have : U 0 - a ^ (N + 1) • U (N + 1) = (U 0 - a ^ N • U N) + a ^ N • (U N - a • U (N + 1)) := by
        rw [smul_sub, smul_smul, ← pow_succ]; abel
      rw [this]; exact K.add_mem ih (K.smul_mem _ (hstep N))
  have hlim : Tendsto (fun N : ℕ => a ^ N • U N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const C)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha0 N)]
    exact mul_le_mul_of_nonneg_left (hU N) (pow_nonneg ha0 N)
  have ht : Tendsto (fun N : ℕ => U 0 - a ^ N • U N) atTop (𝓝 (U 0)) := by
    simpa using (tendsto_const_nhds (x := U 0)).sub hlim
  · simpa using hK.mem_of_tendsto ht (Eventually.of_forall hpart)

theorem O_mem_Kfut {j s : ℤ} (h : j ≤ s) : O e s ∈ Kfut e j := by
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨(s - j).toNat, ?_⟩
  simp only
  rw [Int.toNat_of_nonneg (by omega)]; congr 1; ring

theorem mode_diff (he : Orthonormal ℝ e) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℤ) :
    X e r t - X e r (t + 1) + (11/36 : ℝ) • X e r (t + 2) - (1/36 : ℝ) • X e r (t + 3)
      = e t + (r - 1) • e (t + 1) + (r ^ 2 - r + 11/36) • e (t + 2)
        + (r ^ 3 - r ^ 2 + 11/36 * r - 1/36) • X e r (t + 3) := by
  have a1 := X_succ he h0 h1 t
  have a2 := X_succ he h0 h1 (t + 1)
  have a3 := X_succ he h0 h1 (t + 2)
  rw [show t + 1 + 1 = t + 2 by ring] at a2
  rw [show t + 2 + 1 = t + 3 by ring] at a3
  rw [a1, a2, a3]
  module

/-- The finite-difference image `D(S) O_t = 3 e_t - 2 e_{t+1} + (11/36) e_{t+2}`,
`D(z) = (1 - z/6)(1 - z/3)(1 - z/2)`. -/
theorem Y_eq (he : Orthonormal ℝ e) (t : ℤ) :
    O e t - O e (t + 1) + (11/36 : ℝ) • O e (t + 2) - (1/36 : ℝ) • O e (t + 3)
      = (3 : ℝ) • e t - (2 : ℝ) • e (t + 1) + (11/36 : ℝ) • e (t + 2) := by
  have hk : ∀ k : Fin 3, X e (lam k) t - X e (lam k) (t + 1) + (11/36 : ℝ) • X e (lam k) (t + 2)
      - (1/36 : ℝ) • X e (lam k) (t + 3)
      = e t + (lam k - 1) • e (t + 1) + (lam k ^ 2 - lam k + 11/36) • e (t + 2) := by
    intro k
    rw [mode_diff he (lam_nonneg k) (lam_lt_one k)]
    have : lam k ^ 3 - lam k ^ 2 + 11/36 * lam k - 1/36 = 0 := by
      fin_cases k <;> norm_num [lam]
    rw [this, zero_smul, add_zero]
  simp only [O, Fin.sum_univ_three, lam_zero, lam_one', lam_two]
  have e0 := hk 0
  have e1 := hk 1
  have e2 := hk 2
  simp only [lam_zero, lam_one', lam_two] at e0 e1 e2
  norm_num at e0 e1 e2 ⊢
  linear_combination (norm := module) e0 + e1 + e2

theorem e_mem_Kfut (he : Orthonormal ℝ e) {j s : ℤ} (h : j ≤ s) : e s ∈ Kfut e j := by
  set K := Kfut e j
  have hK : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  set α : ℝ := 1/3 + Real.sqrt 3 / 18
  set β : ℝ := 1/3 - Real.sqrt 3 / 18
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : Real.sqrt 3 < 2 := by nlinarith
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α < 1 := by simp only [α]; linarith
  have hβ0 : 0 ≤ β := by simp only [β]; linarith
  have hβ1 : β < 1 := by simp only [β]; linarith
  have hsum : α + β = 2/3 := by simp only [α, β]; ring
  have hprod : α * β = 11/108 := by simp only [α, β]; nlinarith
  -- `D(S) O_t ∈ K` for `t ≥ j`
  have hY : ∀ t : ℤ, j ≤ t → (3 : ℝ) • e t - (2 : ℝ) • e (t + 1) + (11/36 : ℝ) • e (t + 2) ∈ K := by
    intro t ht
    rw [← Y_eq he t]
    refine K.sub_mem (K.add_mem (K.sub_mem (O_mem_Kfut ht) (O_mem_Kfut (by omega)))
      (K.smul_mem _ (O_mem_Kfut (by omega)))) (K.smul_mem _ (O_mem_Kfut (by omega)))
  -- first factor: `U_t = e_t - β e_{t+1} ∈ K`
  have hU : ∀ t : ℤ, j ≤ t → e t - β • e (t + 1) ∈ K := by
    intro t ht
    have := mem_of_telescope hK (fun n : ℕ => e (t + n) - β • e (t + n + 1)) (1 + β)
      (fun n => by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, he.1, he.1, Real.norm_eq_abs, abs_of_nonneg hβ0]; linarith)
      hα0 hα1 (fun n => by
        have hidx : t + ((n + 1 : ℕ) : ℤ) = t + n + 1 := by push_cast; ring
        have hidx2 : t + ↑n + 1 + 1 = t + n + 2 := by ring
        rw [hidx, hidx2]
        have hmem := K.smul_mem (1/3 : ℝ) (hY (t + n) (by omega))
        have hcalc : e (t + ↑n) - β • e (t + ↑n + 1) - α • (e (t + ↑n + 1) - β • e (t + ↑n + 2))
            = e (t + ↑n) - (α + β) • e (t + ↑n + 1) + (α * β) • e (t + ↑n + 2) := by module
        rw [hcalc, hsum, hprod]
        convert hmem using 1
        module)
    simpa using this
  -- second factor: `e_t ∈ K`
  have := mem_of_telescope hK (fun n : ℕ => e (s + n)) 1 (fun n => (he.1 _).le) hβ0 hβ1
    (fun n => by
      have hidx : s + ((n + 1 : ℕ) : ℤ) = s + n + 1 := by push_cast; ring
      rw [hidx]; exact hU (s + n) (by omega))
  simpa using this

/-- The Wold / minimum-phase step: future observations and future innovations have
the same closed span. -/
theorem Kfut_eq_Efut (he : Orthonormal ℝ e) (j : ℤ) : Kfut e j = Efut e j := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact Submodule.sum_mem _ fun k _ =>
      Efut_anti (by omega) (X_mem_Efut he (lam_nonneg k) (lam_lt_one k) _)
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact e_mem_Kfut he (by omega)

/-- (B) **The predictor.**  In any real Hilbert space with an orthonormal family of
innovations, the orthogonal projection of the reading `F` onto the closed span of the future
observations `{O_s : s ≥ j}` is `G_j = Σ_{n ≥ j} b_n e_n`, and its squared norm (the future-only
predictor variance) is `v_j = Σ_{n ≥ j} b_n²`. -/
theorem predictor_eq (he : Orthonormal ℝ e) (j : ℕ) :
    (Kfut e j).starProjection (Fread e) = G e j := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [Kfut_eq_Efut he]; exact G_mem he j
  · rw [Kfut_eq_Efut he]; exact F_sub_G_mem he j

theorem predictor_variance (he : Orthonormal ℝ e) (j : ℕ) :
    ‖(Kfut e j).starProjection (Fread e)‖ ^ 2 = v j := by
  rw [predictor_eq he j, norm_G_sq he j]

/-- The plateau, stated on the projections themselves. -/
theorem predictor_plateau (he : Orthonormal ℝ e) :
    ‖(Kfut e 1).starProjection (Fread e)‖ ^ 2 = 331 / 157080 ∧
    ‖(Kfut e 2).starProjection (Fread e)‖ ^ 2 = 331 / 157080 ∧
    ‖(Kfut e 3).starProjection (Fread e)‖ ^ 2 = 331 / 157080 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [v_one] using predictor_variance he 1
  · simpa [v_two] using predictor_variance he 2
  · simpa [v_three] using predictor_variance he 3

/-- `‖F‖² = Var F` in the model (`d = 0`). -/
theorem norm_F_sq (he : Orthonormal ℝ e) : ‖Fread e‖ ^ 2 = varF 0 := by
  have hR : (540 : ℝ) • e (-2) + (-198 : ℝ) • e (-1) ∈ (Efut e 0)ᗮ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (e_mem_orth he (by norm_num)))
      (Submodule.smul_mem _ _ (e_mem_orth he (by norm_num)))
  have h0 : ⟪G e 0, (540 : ℝ) • e (-2) + (-198 : ℝ) • e (-1)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).1 hR _ (G_mem he 0) |> fun h => by
      rw [real_inner_comm]; exact h
  rw [F_decomp he, norm_add_sq_real, h0, norm_G_sq he, v_eq, varF_eq,
    ← real_inner_self_eq_norm_sq ((540 : ℝ) • e (-2) + (-198 : ℝ) • e (-1))]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he.2 (show (-2 : ℤ) ≠ -1 by norm_num),
    he.2 (show (-1 : ℤ) ≠ -2 by norm_num)]
  norm_num [vClosed]
  rw [norm_smul, norm_smul, he.1, he.1]
  norm_num

end StageB

/-! ## Stage C: the retention bound, operator-norm form

Reading of the hypotheses (the modelling step that stays outside the kernel):
* `H = L²(Ω)` centred; `M₀ = L²(σ(X₀))`, `M = L²(σ(X_j, N_{≥j}))`, `K = L²(σ(O_{≥j})) ≤ M`
  (conditional expectations are these orthogonal projections, `MeasureTheory.condExpL2`);
* `L = L²₀(π)` the centred functions of the hidden state, `ι₀ f = f(X₀)`, `ι f = f(X_j)`
  (isometries by stationarity), `T` the centred transfer operator (adjoint as needed),
  `‖T‖ ≤ q`;
* `g = E[F | X₀]` (`hg`), and the Markov / independent-noise identity
  `E[F | X_j, N_{≥j}] = (T^j g)(X_j)` (`hmarkov`).
-/

section StageC

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

theorem norm_pow_apply_le (T : L →L[ℝ] L) {q : ℝ} (hq : 0 ≤ q) (hT : ‖T‖ ≤ q) (g : L) :
    ∀ j : ℕ, ‖(T ^ j) g‖ ≤ q ^ j * ‖g‖ := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change ‖T ((T ^ j) g)‖ ≤ _
    calc ‖T ((T ^ j) g)‖ ≤ ‖T‖ * ‖(T ^ j) g‖ := T.le_opNorm _
      _ ≤ q * (q ^ j * ‖g‖) := mul_le_mul hT ih (norm_nonneg _) hq
      _ = q ^ (j + 1) * ‖g‖ := by ring

/-- (C) **Retention bound.**  A centred past reading `F` whose projection onto the hidden-state-
plus-future-noise space at time `j` is `(T^j g)(X_j)`, with `g = E[F | X₀]` and centred transfer
norm `‖T‖ ≤ q`, keeps at most `q^{2j}` of its variance in the projection onto any smaller closed
subspace (the future observations). -/
theorem retention_bound (K M M₀ : Submodule ℝ H) [K.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] [M₀.HasOrthogonalProjection] (hKM : K ≤ M)
    (ι ι₀ : L →ₗᵢ[ℝ] H) (T : L →L[ℝ] L) {q : ℝ} (hq : 0 ≤ q) (hT : ‖T‖ ≤ q)
    (F : H) (g : L) (hg : ι₀ g = M₀.starProjection F) (j : ℕ)
    (hmarkov : M.starProjection F = ι ((T ^ j) g)) :
    ‖K.starProjection F‖ ^ 2 ≤ q ^ (2 * j) * ‖F‖ ^ 2 := by
  have h1 : K.starProjection F = K.starProjection (M.starProjection F) := by
    have := congrArg (fun P : H →L[ℝ] H => P F)
      (Submodule.starProjection_comp_starProjection_of_le hKM)
    simpa using this.symm
  have hgF : ‖g‖ ≤ ‖F‖ := by
    rw [← ι₀.norm_map g, hg]; exact M₀.norm_starProjection_apply_le F
  have hnorm : ‖K.starProjection F‖ ≤ q ^ j * ‖F‖ :=
    calc ‖K.starProjection F‖ = ‖K.starProjection (ι ((T ^ j) g))‖ := by rw [h1, hmarkov]
      _ ≤ ‖ι ((T ^ j) g)‖ := K.norm_starProjection_apply_le _
      _ = ‖(T ^ j) g‖ := ι.norm_map _
      _ ≤ q ^ j * ‖g‖ := norm_pow_apply_le T hq hT g j
      _ ≤ q ^ j * ‖F‖ := mul_le_mul_of_nonneg_left hgF (pow_nonneg hq j)
  calc ‖K.starProjection F‖ ^ 2 ≤ (q ^ j * ‖F‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = q ^ (2 * j) * ‖F‖ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm j 2]

end StageC

/-- Stage A bundled: `b₁ = b₂ = 0`, the plateau `v₁ = v₂ = v₃ = 331/157080`, failure of the
two-collar t-form, and the gap side `v_j ≤ (1/4)^j Var F` for every `d ≥ 0`. -/
theorem two_collar_counterexample :
    b 1 = 0 ∧ b 2 = 0 ∧
    (v 1 = 331 / 157080 ∧ v 2 = 331 / 157080 ∧ v 3 = 331 / 157080) ∧
    (¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v 2 + v 3 ≤ (t + t ^ 2) * v 1) ∧
    (∀ d : ℝ, 0 ≤ d → ∀ j : ℕ, v j ≤ (1/4 : ℝ) ^ j * varF d) :=
  ⟨b_one, b_two, v_plateau, no_two_collar_t, v_le_quarter_pow_varF⟩

end TwoCollar

#print axioms TwoCollar.two_collar_counterexample
#print axioms TwoCollar.predictor_variance
#print axioms TwoCollar.predictor_plateau
#print axioms TwoCollar.Kfut_eq_Efut
#print axioms TwoCollar.inner_O_O
#print axioms TwoCollar.norm_F_sq
#print axioms TwoCollar.retention_bound
