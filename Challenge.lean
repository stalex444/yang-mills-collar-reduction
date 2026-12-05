module
public import Mathlib

@[expose] public section
/-
# A Yang–Mills transfer-gap reduction: collar decay ⇒ operator-norm bound (compared statements)

Abstract Hilbert-space statements behind the reduction of a transfer-matrix gap to decay of
predictor variances across time collars, written for the stopped blocked law of a lattice
Yang–Mills construction (that application is a written argument, not formalized here). Nothing here constructs a gauge theory or proves a mass gap.

Common setting of statements 1–3, 5, 7 and 8 (statements 4 and 6 are their scalar
ingredients). `T` is a bounded self-adjoint operator (the transfer for one time step Δ (one
collar)) on a real or complex Hilbert space `H`, `W ⊆ H` is a set of trial words whose linear
span is dense, and, along a filter `l` of trial levels `i`, numbers `b w i n` converge to the even
correlations `Re ⟪w, T^(2n) w⟫`. The conclusion is `‖T‖ ≤ q` (and `‖T‖ < 1` where stated).
These six are proved through a dense-set step that is not compared here (README §3). Statement 1
is also proved through an elementary lemma on log-convex sequences that is proved in the proof
modules and not compared (README §10).

## The compared statements (sixteen)

This file compares exactly these sixteen statements.

1. `norm_le_of_cofinal_trial_word_moments` — cofinal nonnegative log-convex trial moments with
   eventual rate `q²` on a densely spanning `W` give `‖T‖ ≤ q`.
2. `norm_le_of_cofinal_shell_losses` — squared predictor norms contracting by `q²` at every
   collar, compared with the trial moment at the full separation, give `‖T‖ ≤ q < 1`.
3. `norm_le_of_cofinal_finite_shell_losses` — the finite-window version: at separation `2n` only
   the first `n` collar losses, each at least a fraction `1 - q²`, are needed.
4. `finite_restarted_budget_geometric` — a restarted budget `∑_{j<k≤N} v k ≤ B v j` forces
   `v N ≤ (1+B) (B/(1+B))^N v 0`.
5. `norm_le_of_cofinal_restarted_budgets` — a common restarted budget `B > 0` on finite trial
   windows gives `‖T‖ ≤ √(B/(1+B)) < 1`.
6. `finite_two_collar_geometric` — `v (j+1) + v (j+2) ≤ (t + t²) v j` on a nonincreasing window
   forces `v N ≤ t^N · v 0 / t`.
7. `norm_le_of_cofinal_two_collar_budgets` — a common two-collar constant `t < 1` on finite
   trial windows gives `‖T‖ ≤ √t < 1`.
8. `norm_le_of_cofinal_full_future_budgets` — future-only predictors at the full separation:
   a moment bound `C √(v (2n))` and a restarted budget through `2n` give `‖T‖ ≤ √(B/(1+B))`.
9. `two_collar_counterexample` — for the numbers `v j = Σ_{n ≥ j} b n²` (the future-only
   predictor variances of the model, by statement 11 at `d = 0`): `b₁ = b₂ = 0`,
   `v₁ = v₂ = v₃ = 331/157080`,
   no `t ∈ (0,1)` satisfies `v₂ + v₃ ≤ (t + t²) v₁`, and `v j ≤ (1/4)^j Var F` for every noise
   level `d ≥ 0`.
10. `inner_O_O` — the moving-average model built from orthonormal innovations has the
    three-mode autocovariance `cov 0 h`.
11. `predictor_variance` — the orthogonal projection of the reading onto the closed span of the
    future observations has squared norm `v j`.
12. `norm_F_sq` — `‖F‖² = Var F` in that model (`d = 0`).
13. `retention_bound` — operator-norm form of the retention bound `‖P_K F‖² ≤ q^(2j) ‖F‖²`.

Statements 14–16 are on a finite type `Ω` with nonnegative weights `p` (no normalisation) and
maps `c : Ω → ι` ("frozen data"), whose fibres are the conditioning cells; `W p c Y` is
`E Var(Y | c)` and `Pr p A = Σ p A`. Statements 15–16 rest on the classical level-set (Cheeger)
bound, which is proved in the proof modules and not compared (README §6.1(e)). Three standard
facts about conditional variance on finite spaces are also proved there and not compared
(README §10). So are the steps through which statement 15 is proved: along the chain the `v_j`
decrease, `v_{j+2} = v_j − W p c_{j+2} Y_j` (total variance), and the level-set bound's instance
`η v_j ≤ W p c_{j+2} Y_j` for each `Y_j` (README §6.1(d)–(e) and §10).

14. `A4_collar` — on a refining chain `c_j`, with `Y_j = E[F | c_j]` and `v_j = E Y_j²`, for
    frozen data `C` finer than `c_{j+2}` and any event `G`: `W(p·1_G, C, Y_j) ≤ W(p, C, Y_j) ≤
    v_j − v_{j+2}`.
15. `B4_two_collar` — on a refining chain `c_j` with centred `F`, if at every `j` all tail-side
    threshold ratios `W p c_{j+2} (1_A) / Pr p A` of `Y_j` about `m_j` (events `A` of positive
    mass) are at least `κ > 0`, then `v_{j+1} + v_{j+2} ≤ (t + t²) v_j` for every `j`, with
    `η = 1 − √(1 − κ²) ∈ (0, 1]` and `t = (√(9 − 4η) − 1)/2 ∈ [(√5 − 1)/2, 1)`.
16. `B4_geometric` — hence `v_N ≤ t^N · (v_0 / t)` for every `N`.
-/

namespace YMCollarReduction

open scoped InnerProductSpace
open Finset Filter Topology

/-! ## Statements 1–8: the reduction -/

/-- **(1)** -/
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

/-- **(2)** -/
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

/-- **(3)** -/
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

/-- **(4)** -/
theorem finite_restarted_budget_geometric (v : ℕ → ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbudget : ∀ j ≤ N, ∑ k ∈ Finset.Ico (j+1) (N+1), v k ≤ B * v j) :
    v N ≤ (1+B) * (B/(1+B))^N * v 0 := by
  sorry

/-- **(5)** -/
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

/-- **(6)** -/
theorem finite_two_collar_geometric (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (h0 : 0 ≤ v 0)
    (hmono : ∀ j < N, v (j+1) ≤ v j)
    (hpair : ∀ j, j+2 ≤ N → v (j+1) + v (j+2) ≤ (t+t^2) * v j) :
    v N ≤ t^N * (v 0 / t) := by
  sorry

/-- **(7)** -/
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

/-- **(8)** -/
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

/-! ## Statements 9–13: the two-collar counterexample -/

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

/-- **(9)** `b₁ = b₂ = 0`, the plateau `v₁ = v₂ = v₃ = 331/157080`, failure of the two-collar
inequality for every `t ∈ (0,1)`, and the decay `v_j ≤ (1/4)^j Var F` for every `d ≥ 0`. -/
theorem two_collar_counterexample :
    b 1 = 0 ∧ b 2 = 0 ∧
    (v 1 = 331 / 157080 ∧ v 2 = 331 / 157080 ∧ v 3 = 331 / 157080) ∧
    (¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v 2 + v 3 ≤ (t + t ^ 2) * v 1) ∧
    (∀ d : ℝ, 0 ≤ d → ∀ j : ℕ, v j ≤ (1/4 : ℝ) ^ j * varF d) := by
  sorry

/-- **(10)** The moving-average model has the three-mode autocovariance (at `d = 0`). -/
theorem inner_O_O {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : ℤ → H} (he : Orthonormal ℝ e) (t : ℤ) (h : ℕ) :
    ⟪O e t, O e (t + h)⟫_ℝ = cov 0 h := by
  sorry

/-- **(11)** The future-only predictor of the reading has squared norm `v j`. -/
theorem predictor_variance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e : ℤ → H} (he : Orthonormal ℝ e) (j : ℕ) :
    ‖(Kfut e j).starProjection (Fread e)‖ ^ 2 = v j := by
  sorry

/-- **(12)** `‖F‖² = Var F` in the model (`d = 0`). -/
theorem norm_F_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : ℤ → H} (he : Orthonormal ℝ e) : ‖Fread e‖ ^ 2 = varF 0 := by
  sorry

/-- **(13)** Retention bound, operator-norm form. -/
theorem retention_bound {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (K M M₀ : Submodule ℝ H) [K.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] [M₀.HasOrthogonalProjection] (hKM : K ≤ M)
    (ι ι₀ : L →ₗᵢ[ℝ] H) (T : L →L[ℝ] L) {q : ℝ} (hq : 0 ≤ q) (hT : ‖T‖ ≤ q)
    (F : H) (g : L) (hg : ι₀ g = M₀.starProjection F) (j : ℕ)
    (hmarkov : M.starProjection F = ι ((T ^ j) g)) :
    ‖K.starProjection F‖ ^ 2 ≤ q ^ (2 * j) * ‖F‖ ^ 2 := by
  sorry

/-! ## Statements 14–16: the collar-move chain and the two-collar inequality on finite spaces -/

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

/-- **(14)** The collar-move chain `W_g ≤ E Var(Y_j | C) ≤ v_j − v_{j+2}`. -/
theorem A4_collar {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι] {p : Ω → ℝ}
    {κ' : Type*} [DecidableEq κ'] (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) (j : ℕ) {C : Ω → κ'}
    (hC : Refines C (c (j+2))) (G : Ω → Prop) [DecidablePred G] :
    W (fun ω => if G ω then p ω else 0) C (Yc p c F j) ≤ W p C (Yc p c F j) ∧
    W p C (Yc p c F j) ≤ vc p c F j - vc p c F (j+2) := by
  sorry

/-- **(15)** The two-collar inequality on a refining chain, with `t = tOf (etaOf κ) < 1`. -/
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
    (∀ j, vc p c F (j+1) + vc p c F (j+2) ≤ (tOf (etaOf κ) + tOf (etaOf κ) ^ 2) * vc p c F j) := by
  sorry

/-- **(16)** The same hypotheses give `v_N ≤ t^N · (v_0 / t)` for every window `N`. -/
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

end YMCollarReduction
