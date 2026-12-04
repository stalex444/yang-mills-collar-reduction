module
public import Mathlib

@[expose] public section
/-
# A Yang–Mills transfer-gap reduction: collar decay ⇒ operator-norm bound (compared statements)

Abstract Hilbert-space statements behind the reduction of a transfer-matrix gap to decay of
predictor variances across time collars, written for the stopped blocked law of a lattice
Yang–Mills construction (that application is a written argument, not formalized here). Nothing here constructs a gauge theory or proves a mass gap.

Common setting of statements 3–5, 7, 9 and 10 (statements 1, 2, 6 and 8 are their scalar
ingredients). `T` is a bounded self-adjoint operator (the transfer for one time step Δ (one
collar)) on a real or complex Hilbert space `H`, `W ⊆ H` is a set of trial words whose linear
span is dense, and, along a filter `l` of trial levels `i`, numbers `b w i n` converge to the even
correlations `Re ⟪w, T^(2n) w⟫`. The conclusion is `‖T‖ ≤ q` (and `‖T‖ < 1` where stated).
These six are proved through a dense-set step that is not compared here (README §3).

## The compared statements (twenty-six)

This file compares exactly these twenty-six statements.

1. `logConvex_geometric_bound` — an eventual geometric bound on a nonnegative log-convex sequence
   gives the sharp bound `b n ≤ b 0 · qⁿ` for all `n`.
2. `logConvex_geometric_limit` — the sharp bound passes to pointwise limits.
3. `norm_le_of_cofinal_trial_word_moments` — cofinal nonnegative log-convex trial moments with
   eventual rate `q²` on a densely spanning `W` give `‖T‖ ≤ q`.
4. `norm_le_of_cofinal_shell_losses` — squared predictor norms contracting by `q²` at every
   collar, compared with the trial moment at the full separation, give `‖T‖ ≤ q < 1`.
5. `norm_le_of_cofinal_finite_shell_losses` — the finite-window version: at separation `2n` only
   the first `n` collar losses, each at least a fraction `1 - q²`, are needed.
6. `finite_restarted_budget_geometric` — a restarted budget `∑_{j<k≤N} v k ≤ B v j` forces
   `v N ≤ (1+B) (B/(1+B))^N v 0`.
7. `norm_le_of_cofinal_restarted_budgets` — a common restarted budget `B > 0` on finite trial
   windows gives `‖T‖ ≤ √(B/(1+B)) < 1`.
8. `finite_two_collar_geometric` — `v (j+1) + v (j+2) ≤ (t + t²) v j` on a nonincreasing window
   forces `v N ≤ t^N · v 0 / t`.
9. `norm_le_of_cofinal_two_collar_budgets` — a common two-collar constant `t < 1` on finite
   trial windows gives `‖T‖ ≤ √t < 1`.
10. `norm_le_of_cofinal_full_future_budgets` — future-only predictors at the full separation:
    a moment bound `C √(v (2n))` and a restarted budget through `2n` give `‖T‖ ≤ √(B/(1+B))`.
11. `fixed_buffer_interlacing` — a rank-one boundary subtraction from a self-adjoint `A` with
    eigenvalues `1` and `s` annihilates `u` and keeps a witness `y ⊥ u` with Rayleigh quotient
    at least `s`.
12. `dense_buffer_ratio_floor` — every uniform normalized quadratic bound tested on a set dense in
    `u^⊥` is then at least `s / d`.
13. `two_collar_counterexample` — for the numbers `v j = Σ_{n ≥ j} b n²` (the future-only
    predictor variances of the model, by statement 15 at `d = 0`): `b₁ = b₂ = 0`,
    `v₁ = v₂ = v₃ = 331/157080`,
    no `t ∈ (0,1)` satisfies `v₂ + v₃ ≤ (t + t²) v₁`, and `v j ≤ (1/4)^j Var F` for every noise
    level `d ≥ 0`.
14. `inner_O_O` — the moving-average model built from orthonormal innovations has the
    three-mode autocovariance `cov 0 h`.
15. `predictor_variance` — the orthogonal projection of the reading onto the closed span of the
    future observations has squared norm `v j`.
16. `norm_F_sq` — `‖F‖² = Var F` in that model (`d = 0`).
17. `retention_bound` — operator-norm form of the retention bound `‖P_K F‖² ≤ q^(2j) ‖F‖²`.

Statements 18–26 are on a finite type `Ω` with nonnegative weights `p` (no normalisation) and
maps `c : Ω → ι` ("frozen data"), whose fibres are the conditioning cells; `W p c Y` is
`E Var(Y | c)` and `Pr p A = Σ p A`.

18. `A1_W_isLeast` — `W p c Y` is the least squared error `Σ p (Y − b ∘ c)²` over all `b`.
19. `A2_heatBath` — the same-cell independent redraw displaces `Y` by exactly `2 W`.
20. `A3_coupling_le` — every same-cell coupling with both marginals `p` displaces it by `≤ 4 W`.
21. `A4_collar` — on a refining chain `c_j`, with `Y_j = E[F | c_j]` and `v_j = E Y_j²`, for
    frozen data `C` finer than `c_{j+2}` and any event `G`: `W(p·1_G, C, Y_j) ≤ W(p, C, Y_j) ≤
    v_j − v_{j+2}`.
22. `B3_ratio` — every lower bound `κ` of the level-set ratios `W p h (1_A) / Pr p A`,
    `A = {u² ≥ a}`, satisfies `κ ≤ √(r (2 − r))`, `r = W p h u / Σ p u²`.
23. `B4_energy_floor` — a floor `κ > 0` on all tail-side threshold ratios about `m` gives
    `(1 − √(1 − κ²)) Σ p (Y − m)² ≤ W p h Y`.
24. `B4_two_collar` — under that floor at every `j` on a refining chain with centred `F`:
    `v_{j+1} + v_{j+2} ≤ (t + t²) v_j` with `t = (√(9 − 4η) − 1)/2 < 1`, `η = 1 − √(1 − κ²)`.
25. `B4_geometric` — hence `v_N ≤ t^N · (v_0 / t)` for every `N`.
26. `threshold_exists` — if `W p h Y ≤ ε Σ p (Y − m)²` with `ε ≤ 1`, some tail-side threshold
    of positive mass has ratio `≤ √(ε (2 − ε))`.
-/

namespace YMCollarReduction

open scoped InnerProductSpace
open Finset Filter Topology

/-! ## Statements 1–10: the reduction -/

/-- **(1)** -/
theorem logConvex_geometric_bound (b : ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hb : ∀ n, 0 ≤ b n)
    (hconv : ∀ n, b (n+1)^2 ≤ b n * b (n+2))
    (htail : ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, b n ≤ C * q^n) :
    ∀ n, b n ≤ b 0 * q^n := by
  sorry

/-- **(2)** -/
theorem logConvex_geometric_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (b : ι → ℕ → ℝ) (limit : ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hb : ∀ i n, 0 ≤ b i n)
    (hconv : ∀ i n, b i (n+1)^2 ≤ b i n * b i (n+2))
    (htail : ∀ i, ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, b i n ≤ C * q^n)
    (hlim : ∀ n, Filter.Tendsto (fun i => b i n) l (nhds (limit n))) :
    ∀ n, limit n ≤ limit 0 * q^n := by
  sorry

/-- **(3)** -/
theorem norm_le_of_cofinal_trial_word_moments {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ι : Type*} (l : Filter ι)
    (T : H →L[𝕜] H) (hT : IsSelfAdjoint T) (W : Set H)
    (hW : Dense (Submodule.span 𝕜 W : Set H)) {q : ℝ} (hq : 0 < q)
    (b : H → ι → ℕ → ℝ)
    (hlim : ∀ w ∈ W, ∀ n, Filter.Tendsto (fun i => b w i n) l
      (nhds (RCLike.re (inner 𝕜 w ((T^(2*n)) w)))))
    (hgood : ∀ w ∈ W, Filter.Frequently (fun i =>
      (∀ n, 0 ≤ b w i n) ∧
      (∀ n, (b w i (n+1))^2 ≤ b w i n * b w i (n+2)) ∧
      ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, b w i n ≤ C * q^(2*n)) l) :
    ‖T‖ ≤ q := by
  sorry

/-- **(4)** -/
theorem norm_le_of_cofinal_shell_losses {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ι : Type*} (l : Filter ι)
    (T : H →L[𝕜] H) (hT : IsSelfAdjoint T) (W : Set H)
    (hW : Dense (Submodule.span 𝕜 W : Set H)) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (b : H → ι → ℕ → ℝ)
    (hlim : ∀ w ∈ W, ∀ n, Filter.Tendsto (fun i => b w i n) l
      (nhds (RCLike.re (inner 𝕜 w ((T^(2*n)) w)))))
    (hgood : ∀ w ∈ W, Filter.Frequently (fun i =>
      (∀ n, 0 ≤ b w i n) ∧
      (∀ n, (b w i (n+1))^2 ≤ b w i n * b w i (n+2)) ∧
      ∃ v : ℕ → ℝ, (∀ j, 0 ≤ v j) ∧ (∀ j, v (j+1) ≤ q^2 * v j) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, b w i n ≤ C * Real.sqrt (v (2*n))) l) :
    ‖T‖ ≤ q ∧ ‖T‖ < 1 := by
  sorry

/-- **(5)** -/
theorem norm_le_of_cofinal_finite_shell_losses {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ι : Type*} (l : Filter ι)
    (T : H →L[𝕜] H) (hT : IsSelfAdjoint T) (W : Set H)
    (hW : Dense (Submodule.span 𝕜 W : Set H)) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] (b : H → ι → ℕ → ℝ)
    (hlim : ∀ w ∈ W, ∀ n, Filter.Tendsto (fun i => b w i n) l
      (nhds (RCLike.re (inner 𝕜 w ((T^(2*n)) w)))))
    (hfinite : ∀ w ∈ W, ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, Filter.Frequently (fun i =>
      ∃ M : ℕ → E i, ‖M 0‖^2 ≤ A ∧
      (∀ j < n, (1-q^2) * ‖M j‖^2 ≤ ‖M j‖^2 - ‖M (j+1)‖^2) ∧
      b w i n ≤ ‖M n‖^2) l) :
    ‖T‖ ≤ q ∧ ‖T‖ < 1 := by
  sorry

/-- **(6)** -/
theorem finite_restarted_budget_geometric (v : ℕ → ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbudget : ∀ j ≤ N, ∑ k ∈ Finset.Ico (j+1) (N+1), v k ≤ B * v j) :
    v N ≤ (1+B) * (B/(1+B))^N * v 0 := by
  sorry

/-- **(7)** -/
theorem norm_le_of_cofinal_restarted_budgets {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ι : Type*} (l : Filter ι)
    (T : H →L[𝕜] H) (hT : IsSelfAdjoint T) (W : Set H)
    (hW : Dense (Submodule.span 𝕜 W : Set H)) {B : ℝ} (hB : 0 < B)
    (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] (b : H → ι → ℕ → ℝ)
    (hlim : ∀ w ∈ W, ∀ n, Filter.Tendsto (fun i => b w i n) l
      (nhds (RCLike.re (inner 𝕜 w ((T^(2*n)) w)))))
    (hfinite : ∀ w ∈ W, ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, Filter.Frequently (fun i =>
      ∃ M : ℕ → E i, ‖M 0‖^2 ≤ A ∧
      (∀ j ≤ n, ∑ k ∈ Finset.Ico (j+1) (n+1), ‖M k‖^2 ≤ B * ‖M j‖^2) ∧
      b w i n ≤ ‖M n‖^2) l) :
    ‖T‖ ≤ Real.sqrt (B/(1+B)) ∧ ‖T‖ < 1 := by
  sorry

/-- **(8)** -/
theorem finite_two_collar_geometric (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (h0 : 0 ≤ v 0)
    (hmono : ∀ j < N, v (j+1) ≤ v j)
    (hpair : ∀ j, j+2 ≤ N → v (j+1) + v (j+2) ≤ (t+t^2) * v j) :
    v N ≤ t^N * (v 0 / t) := by
  sorry

/-- **(9)** -/
theorem norm_le_of_cofinal_two_collar_budgets {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ι : Type*} (l : Filter ι)
    (T : H →L[𝕜] H) (hT : IsSelfAdjoint T) (W : Set H)
    (hW : Dense (Submodule.span 𝕜 W : Set H)) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] (b : H → ι → ℕ → ℝ)
    (hlim : ∀ w ∈ W, ∀ n, Filter.Tendsto (fun i => b w i n) l
      (nhds (RCLike.re (inner 𝕜 w ((T^(2*n)) w)))))
    (hfinite : ∀ w ∈ W, ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, Filter.Frequently (fun i =>
      ∃ M : ℕ → E i, ‖M 0‖^2 ≤ A ∧
      (∀ j < n, ‖M (j+1)‖^2 ≤ ‖M j‖^2) ∧
      (∀ j, j+2 ≤ n → ‖M (j+1)‖^2 + ‖M (j+2)‖^2 ≤ (t+t^2) * ‖M j‖^2) ∧
      b w i n ≤ ‖M n‖^2) l) :
    ‖T‖ ≤ Real.sqrt t ∧ ‖T‖ < 1 := by
  sorry

/-- **(10)** -/
theorem norm_le_of_cofinal_full_future_budgets {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ι : Type*} (l : Filter ι)
    (T : H →L[𝕜] H) (hT : IsSelfAdjoint T) (W : Set H)
    (hW : Dense (Submodule.span 𝕜 W : Set H)) {B : ℝ} (hB : 0 < B)
    (b : H → ι → ℕ → ℝ)
    (hlim : ∀ w ∈ W, ∀ n, Filter.Tendsto (fun i => b w i n) l
      (nhds (RCLike.re (inner 𝕜 w ((T^(2*n)) w)))))
    (hfinite : ∀ w ∈ W, ∃ A ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ n : ℕ,
      Filter.Frequently (fun i => ∃ v : ℕ → ℝ, v 0 ≤ A ∧
        (∀ j ≤ 2*n, ∑ k ∈ Finset.Ico (j+1) (2*n+1), v k ≤ B * v j) ∧
        b w i n ≤ C * Real.sqrt (v (2*n))) l) :
    ‖T‖ ≤ Real.sqrt (B/(1+B)) ∧ ‖T‖ < 1 := by
  sorry

/-! ## Statements 11–12: fixed-buffer interlacing -/

/-- **(11)** -/
theorem fixed_buffer_interlacing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A)
    (v₀ v₁ u : H) (h₀ : ‖v₀‖ = 1) (h₁ : ‖v₁‖ = 1) (hu : ‖u‖ = 1)
    (horth : inner ℝ v₀ v₁ = 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA₀ : A v₀ = v₀) (hA₁ : A v₁ = s • v₁)
    (hd : 0 < inner ℝ u (A u)) (hd1 : inner ℝ u (A u) ≤ 1) :
    let d := inner ℝ u (A u)
    let S := A - d⁻¹ • InnerProductSpace.rankOne ℝ (A u) (A u)
    S u = 0 ∧ (∃ y : H, y ≠ 0 ∧ inner ℝ u y = 0 ∧ s * ‖y‖^2 ≤ inner ℝ y (S y)) ∧
      s / d ≤ ‖S‖ / d ∧ s ≤ s / d := by
  sorry

/-- **(12)** -/
theorem dense_buffer_ratio_floor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (u : H) {s d : ℝ} (hd : 0 < d)
    (witness : ∃ y : H, y ≠ 0 ∧ inner ℝ u y = 0 ∧ s * ‖y‖^2 ≤ inner ℝ y (S y))
    (D : Set H) (hD : ∀ y : H, inner ℝ u y = 0 → y ∈ closure D)
    {C : ℝ} (hC : ∀ x ∈ D, inner ℝ x (S x) ≤ C * d * ‖x‖^2) :
    s / d ≤ C := by
  sorry

/-! ## Statements 13–17: the two-collar counterexample -/

/-- The innovation coefficients of the reading against the future innovations. -/
noncomputable def b (n : ℕ) : ℝ := 3 * (1/6 : ℝ) ^ n - 3 * (1/3 : ℝ) ^ n + (1/2 : ℝ) ^ n

/-- The future-only predictor variance `v_j = Σ_{n ≥ j} b_n²`. -/
noncomputable def v (j : ℕ) : ℝ := ∑' n : ℕ, b (n + j) ^ 2

/-- The AR(1) coefficients. -/
noncomputable def lam : Fin 3 → ℝ := ![1/6, 1/3, 1/2]

/-- The reading's lag coefficients: `F = 19 O₀ - 126 O₋₁ + 180 O₋₂`. -/
noncomputable def coef : Fin 3 → ℝ := ![19, -126, 180]

/-- Mode variances `A_l = d + Σ_k 1/(1 - λ_k λ_l)`. -/
noncomputable def modeVar (d : ℝ) (l : Fin 3) : ℝ := d + ∑ k : Fin 3, 1 / (1 - lam k * lam l)

/-- Observation-noise variance `d² + 3d`. -/
noncomputable def noiseVar (d : ℝ) : ℝ := d ^ 2 + 3 * d

/-- Autocovariance of the observation at lag `h`: `Σ_l A_l λ_l^h + [h = 0] (d² + 3d)`. -/
noncomputable def cov (d : ℝ) (h : ℕ) : ℝ :=
  (∑ l : Fin 3, modeVar d l * lam l ^ h) + if h = 0 then noiseVar d else 0

/-- `Var F = Σ_{i,i'} c_i c_{i'} r(|i - i'|)`. -/
noncomputable def varF (d : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ i' : Fin 3, coef i * coef i' * cov d (Int.natAbs ((i : ℤ) - (i' : ℤ)))

/-- An AR(1) mode in backward innovation form, `X^r_t = Σ_{m ≥ 0} r^m e_{t+m}`. -/
noncomputable def X {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℤ → H) (r : ℝ) (t : ℤ) : H := ∑' m : ℕ, r ^ m • e (t + m)

/-- Observation `O_t = X¹_t + X²_t + X³_t` (backward innovation form, `d = 0`). -/
noncomputable def O {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℤ → H) (t : ℤ) : H := ∑ k : Fin 3, X e (lam k) t

/-- The reading `F = 19 O₀ - 126 O₋₁ + 180 O₋₂`. -/
noncomputable def Fread {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : ℤ → H) : H :=
  (19 : ℝ) • O e 0 - (126 : ℝ) • O e (-1) + (180 : ℝ) • O e (-2)

/-- Closed span of the future observations `{O_s : s ≥ j}`. -/
noncomputable abbrev Kfut {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : ℤ → H) (j : ℤ) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range fun s : ℕ => O e (j + s))).topologicalClosure

/-- **(13)** `b₁ = b₂ = 0`, the plateau `v₁ = v₂ = v₃ = 331/157080`, failure of the two-collar
inequality for every `t ∈ (0,1)`, and the decay `v_j ≤ (1/4)^j Var F` for every `d ≥ 0`. -/
theorem two_collar_counterexample :
    b 1 = 0 ∧ b 2 = 0 ∧
    (v 1 = 331 / 157080 ∧ v 2 = 331 / 157080 ∧ v 3 = 331 / 157080) ∧
    (¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v 2 + v 3 ≤ (t + t ^ 2) * v 1) ∧
    (∀ d : ℝ, 0 ≤ d → ∀ j : ℕ, v j ≤ (1/4 : ℝ) ^ j * varF d) := by
  sorry

/-- **(14)** The moving-average model has the three-mode autocovariance (at `d = 0`). -/
theorem inner_O_O {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : ℤ → H} (he : Orthonormal ℝ e) (t : ℤ) (h : ℕ) :
    ⟪O e t, O e (t + h)⟫_ℝ = cov 0 h := by
  sorry

/-- **(15)** The future-only predictor of the reading has squared norm `v j`. -/
theorem predictor_variance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e : ℤ → H} (he : Orthonormal ℝ e) (j : ℕ) :
    ‖(Kfut e j).starProjection (Fread e)‖ ^ 2 = v j := by
  sorry

/-- **(16)** `‖F‖² = Var F` in the model (`d = 0`). -/
theorem norm_F_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : ℤ → H} (he : Orthonormal ℝ e) : ‖Fread e‖ ^ 2 = varF 0 := by
  sorry

/-- **(17)** Retention bound, operator-norm form. -/
theorem retention_bound {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (K M M₀ : Submodule ℝ H) [K.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] [M₀.HasOrthogonalProjection] (hKM : K ≤ M)
    (ι ι₀ : L →ₗᵢ[ℝ] H) (T : L →L[ℝ] L) {q : ℝ} (hq : 0 ≤ q) (hT : ‖T‖ ≤ q)
    (F : H) (g : L) (hg : ι₀ g = M₀.starProjection F) (j : ℕ)
    (hmarkov : M.starProjection F = ι ((T ^ j) g)) :
    ‖K.starProjection F‖ ^ 2 ≤ q ^ (2 * j) * ‖F‖ ^ 2 := by
  sorry

/-! ## Statements 18–26: finite-space collar-move identities and the threshold lemma -/

/-- Mass of the cell `i` of the map `c`. -/
noncomputable def cellMass {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι]
    (p : Ω → ℝ) (c : Ω → ι) (i : ι) : ℝ :=
  ∑ ω, if c ω = i then p ω else 0

/-- Conditional mean of `Y` on the cell `i` of `c`. -/
noncomputable def condMean {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι]
    (p : Ω → ℝ) (c : Ω → ι) (Y : Ω → ℝ) (i : ι) : ℝ :=
  (∑ ω, if c ω = i then p ω * Y ω else 0) / cellMass p c i

/-- `W p c Y = E Var(Y | c)` (unnormalised weights). -/
noncomputable def W {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι]
    (p : Ω → ℝ) (c : Ω → ι) (Y : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (Y ω - condMean p c Y (c ω)) ^ 2

/-- `c` refines `h`: every cell of `c` lies in a cell of `h`. -/
def Refines {Ω : Type*} {ι : Type*} {κ : Type*} (c : Ω → ι) (h : Ω → κ) : Prop :=
  ∀ ω ω', c ω = c ω' → h ω = h ω'

/-- Upper threshold indicator `1{a ≤ g}`. -/
noncomputable def thr {Ω : Type*} (g : Ω → ℝ) (a : ℝ) : Ω → ℝ :=
  fun ω => if a ≤ g ω then 1 else 0

/-- Lower threshold indicator `1{g ≤ a}`. -/
noncomputable def thrLo {Ω : Type*} (g : Ω → ℝ) (a : ℝ) : Ω → ℝ :=
  fun ω => if g ω ≤ a then 1 else 0

/-- `Pr p A = Σ p A` (unnormalised). -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A : Ω → ℝ) : ℝ := ∑ ω, p ω * A ω

/-- `η(κ) = 1 − √(1 − κ²)`. -/
noncomputable def etaOf (κ : ℝ) : ℝ := 1 - Real.sqrt (1 - κ ^ 2)

/-- `t(η) = (√(9 − 4η) − 1)/2`, the positive root of `t + t² = 2 − η`. -/
noncomputable def tOf (η : ℝ) : ℝ := (Real.sqrt (9 - 4 * η) - 1) / 2

/-- `Y_j = E[F | c_j]`. -/
noncomputable def Yc {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι]
    (p : Ω → ℝ) (c : ℕ → Ω → ι) (F : Ω → ℝ) (j : ℕ) : Ω → ℝ :=
  fun ω => condMean p (c j) F (c j ω)

/-- `v_j = E Y_j²`. -/
noncomputable def vc {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι]
    (p : Ω → ℝ) (c : ℕ → Ω → ι) (F : Ω → ℝ) (j : ℕ) : ℝ :=
  ∑ ω, p ω * Yc p c F j ω ^ 2

/-- **(18)** `W` is the least squared error over predictors that are functions of the frozen
data. -/
theorem A1_W_isLeast {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {c : Ω → ι} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) :
    IsLeast (Set.range fun b : ι → ℝ => ∑ ω, p ω * (Y ω - b (c ω)) ^ 2) (W p c Y) := by
  sorry

/-- **(19)** The same-cell heat bath displaces `Y` by exactly `2W`. -/
theorem A2_heatBath {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {c : Ω → ι} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) :
    ∑ ω, ∑ ω', (if c ω = c ω' then p ω * p ω' / cellMass p c (c ω) else 0)
        * (Y ω - Y ω') ^ 2 = 2 * W p c Y := by
  sorry

/-- **(20)** Every same-cell coupling with both marginals `p` displaces `Y` by at most `4W`. -/
theorem A3_coupling_le {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {c : Ω → ι} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (π : Ω → Ω → ℝ)
    (hπ0 : ∀ ω ω', 0 ≤ π ω ω') (hsupp : ∀ ω ω', c ω ≠ c ω' → π ω ω' = 0)
    (hrow : ∀ ω, ∑ ω', π ω ω' = p ω) (hcol : ∀ ω', ∑ ω, π ω ω' = p ω') :
    ∑ ω, ∑ ω', π ω ω' * (Y ω - Y ω') ^ 2 ≤ 4 * W p c Y := by
  sorry

/-- **(21)** The collar-move chain `W_g ≤ E Var(Y_j | C) ≤ v_j − v_{j+2}`. -/
theorem A4_collar {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {κ' : Type*} [DecidableEq κ'] (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) (j : ℕ) {C : Ω → κ'}
    (hC : Refines C (c (j+2))) (G : Ω → Prop) [DecidablePred G] :
    W (fun ω => if G ω then p ω else 0) C (Yc p c F j) ≤ W p C (Yc p c F j) ∧
    W p C (Yc p c F j) ≤ vc p c F j - vc p c F (j+2) := by
  sorry

/-- **(22)** Every lower bound `κ` of the level-set ratios satisfies `κ ≤ √(r(2 − r))`. -/
theorem B3_ratio {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {h : Ω → ι} (hp : ∀ ω, 0 ≤ p ω) (u : Ω → ℝ) (hu : ∀ ω, 0 ≤ u ω)
    (hS : 0 < ∑ ω, p ω * u ω ^ 2) {κ : ℝ}
    (hκ : ∀ a > 0, 0 < Pr p (thr (fun ω => u ω ^ 2) a) →
      κ ≤ W p h (thr (fun ω => u ω ^ 2) a) / Pr p (thr (fun ω => u ω ^ 2) a)) :
    κ ≤ Real.sqrt (W p h u / (∑ ω, p ω * u ω ^ 2) * (2 - W p h u / ∑ ω, p ω * u ω ^ 2)) := by
  sorry

/-- **(23)** A floor `κ` on all tail-side threshold ratios gives `η(κ) E(Y − m)² ≤ E Var(Y | h)`. -/
theorem B4_energy_floor {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {h : Ω → ι} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (m : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hup : ∀ y, m < y → 0 < Pr p (thr Y y) → κ ≤ W p h (thr Y y) / Pr p (thr Y y))
    (hlo : ∀ y, y < m → 0 < Pr p (thrLo Y y) → κ ≤ W p h (thrLo Y y) / Pr p (thrLo Y y)) :
    etaOf κ * ∑ ω, p ω * (Y ω - m) ^ 2 ≤ W p h Y := by
  sorry

/-- **(24)** The two-collar inequality on a refining chain, with `t = tOf (etaOf κ) < 1`. -/
theorem B4_two_collar {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) (hF : ∑ ω, p ω * F ω = 0)
    (m : ℕ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hup : ∀ j y, m j < y → 0 < Pr p (thr (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thr (Yc p c F j) y) / Pr p (thr (Yc p c F j) y))
    (hlo : ∀ j y, y < m j → 0 < Pr p (thrLo (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thrLo (Yc p c F j) y) / Pr p (thrLo (Yc p c F j) y)) :
    (0 < etaOf κ ∧ etaOf κ ≤ 1) ∧
    ((Real.sqrt 5 - 1) / 2 ≤ tOf (etaOf κ) ∧ tOf (etaOf κ) < 1) ∧
    (∀ j, vc p c F (j+1) ≤ vc p c F j) ∧
    (∀ j, vc p c F (j+2) = vc p c F j - W p (c (j+2)) (Yc p c F j)) ∧
    (∀ j, etaOf κ * vc p c F j ≤ W p (c (j+2)) (Yc p c F j)) ∧
    (∀ j, vc p c F (j+1) + vc p c F (j+2) ≤ (tOf (etaOf κ) + tOf (etaOf κ) ^ 2) * vc p c F j) ∧
    0 ≤ vc p c F 0 := by
  sorry

/-- **(25)** The same hypotheses give `v_N ≤ t^N · (v_0 / t)` for every window `N`. -/
theorem B4_geometric {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) (hF : ∑ ω, p ω * F ω = 0)
    (m : ℕ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hup : ∀ j y, m j < y → 0 < Pr p (thr (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thr (Yc p c F j) y) / Pr p (thr (Yc p c F j) y))
    (hlo : ∀ j y, y < m j → 0 < Pr p (thrLo (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thrLo (Yc p c F j) y) / Pr p (thrLo (Yc p c F j) y)) (N : ℕ) :
    vc p c F N ≤ tOf (etaOf κ) ^ N * (vc p c F 0 / tOf (etaOf κ)) := by
  sorry

/-- **(26)** A small loss forces a near-predictable tail threshold: ratio `≤ √(ε(2 − ε))`. -/
theorem threshold_exists {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {h : Ω → ι} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (m : ℝ) {ε : ℝ}
    (hε1 : ε ≤ 1) (hpos : 0 < ∑ ω, p ω * (Y ω - m) ^ 2)
    (hloss : W p h Y ≤ ε * ∑ ω, p ω * (Y ω - m) ^ 2) :
    (∃ y, m < y ∧ 0 < Pr p (thr Y y) ∧
        W p h (thr Y y) / Pr p (thr Y y) ≤ Real.sqrt (ε * (2 - ε))) ∨
    (∃ y, y < m ∧ 0 < Pr p (thrLo Y y) ∧
        W p h (thrLo Y y) / Pr p (thrLo Y y) ≤ Real.sqrt (ε * (2 - ε))) := by
  sorry

end YMCollarReduction
