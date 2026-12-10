module
public import Mathlib
public import CollarReduction
public import TwoCollarCounterexample

@[expose] public section
/-
Solution: proofs of the thirteen Challenge statements, transferred from the proof modules.

* `CollarReduction` — statements 1–8 (namespace `CollarReduction`).
* `TwoCollarCounterexample` — statements 9–13 (namespace `TwoCollar`).

The definitions of statements 9–13 are carried here verbatim from the Challenge; each is
definitionally equal to its counterpart in `TwoCollarCounterexample` (the private bridges below
are proved by `rfl`), so the transferred proofs close by `exact`.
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
  exact CollarReduction.norm_le_of_cofinal_trial_word_moments l T hT W hW hq b hlim hgood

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
  exact CollarReduction.norm_le_of_cofinal_shell_losses l T hT W hW hq hq1 b hlim hgood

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
  exact CollarReduction.norm_le_of_cofinal_finite_shell_losses l T hT W hW hq hq1 E b hlim hfinite

/-- **(4)** -/
theorem finite_restarted_budget_geometric (v : ℕ → ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbudget : ∀ j ≤ N, ∑ k ∈ Finset.Ico (j+1) (N+1), v k ≤ B * v j) :
    v N ≤ (1+B) * (B/(1+B))^N * v 0 := by
  exact CollarReduction.finite_restarted_budget_geometric v N hB hbudget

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
  exact CollarReduction.norm_le_of_cofinal_restarted_budgets l T hT W hW hB E b hlim hfinite

/-- **(6)** -/
theorem finite_two_collar_geometric (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (h0 : 0 ≤ v 0)
    (hmono : ∀ j < N, v (j+1) ≤ v j)
    (hpair : ∀ j, j+2 ≤ N → v (j+1) + v (j+2) ≤ (t+t^2) * v j) :
    v N ≤ t^N * (v 0 / t) := by
  exact CollarReduction.finite_two_collar_geometric v N ht ht1 h0 hmono hpair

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
  exact CollarReduction.norm_le_of_cofinal_two_collar_budgets l T hT W hW ht ht1 E b hlim hfinite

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
  exact CollarReduction.norm_le_of_cofinal_full_future_budgets l T hT W hW hB b hlim hfinite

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

/-! The Challenge definitions coincide with those of the proof module, definitionally. -/
private theorem b_eq : b = TwoCollar.b := rfl
private theorem v_eq' : v = TwoCollar.v := rfl
private theorem varF_eq' : varF = TwoCollar.varF := rfl
private theorem cov_eq : cov = TwoCollar.cov := rfl
private theorem X_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (X : (ℤ → H) → ℝ → ℤ → H) = TwoCollar.X := rfl
private theorem O_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (O : (ℤ → H) → ℤ → H) = TwoCollar.O := rfl
private theorem Fread_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (Fread : (ℤ → H) → H) = TwoCollar.Fread := rfl
private theorem Kfut_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (Kfut : (ℤ → H) → ℤ → Submodule ℝ H) = TwoCollar.Kfut := rfl

/-- **(9)** `b₁ = b₂ = 0`, the plateau `v₁ = v₂ = v₃ = 331/157080`, failure of the two-collar
inequality for every `t ∈ (0,1)`, and the decay `v_j ≤ (1/4)^j Var F` for every `d ≥ 0`. -/
theorem two_collar_counterexample :
    b 1 = 0 ∧ b 2 = 0 ∧
    (v 1 = 331 / 157080 ∧ v 2 = 331 / 157080 ∧ v 3 = 331 / 157080) ∧
    (¬ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v 2 + v 3 ≤ (t + t ^ 2) * v 1) ∧
    (∀ d : ℝ, 0 ≤ d → ∀ j : ℕ, v j ≤ (1/4 : ℝ) ^ j * varF d) := by
  exact TwoCollar.two_collar_counterexample

/-- **(10)** The moving-average model has the three-mode autocovariance (at `d = 0`). -/
theorem inner_O_O {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : ℤ → H} (he : Orthonormal ℝ e) (t : ℤ) (h : ℕ) :
    ⟪O e t, O e (t + h)⟫_ℝ = cov 0 h := by
  exact TwoCollar.inner_O_O he t h

/-- **(11)** The future-only predictor of the reading has squared norm `v j`. -/
theorem predictor_variance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e : ℤ → H} (he : Orthonormal ℝ e) (j : ℕ) :
    ‖(Kfut e j).starProjection (Fread e)‖ ^ 2 = v j := by
  exact TwoCollar.predictor_variance he j

/-- **(12)** `‖F‖² = Var F` in the model (`d = 0`). -/
theorem norm_F_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {e : ℤ → H} (he : Orthonormal ℝ e) : ‖Fread e‖ ^ 2 = varF 0 := by
  exact TwoCollar.norm_F_sq he

/-- **(13)** Retention bound, operator-norm form. -/
theorem retention_bound {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (K M M₀ : Submodule ℝ H) [K.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] [M₀.HasOrthogonalProjection] (hKM : K ≤ M)
    (ι ι₀ : L →ₗᵢ[ℝ] H) (T : L →L[ℝ] L) {q : ℝ} (hq : 0 ≤ q) (hT : ‖T‖ ≤ q)
    (F : H) (g : L) (hg : ι₀ g = M₀.starProjection F) (j : ℕ)
    (hmarkov : M.starProjection F = ι ((T ^ j) g)) :
    ‖K.starProjection F‖ ^ 2 ≤ q ^ (2 * j) * ‖F‖ ^ 2 := by
  exact TwoCollar.retention_bound K M M₀ hKM ι ι₀ T hq hT F g hg j hmarkov

end YMCollarReduction
