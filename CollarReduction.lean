module
public import Mathlib

@[expose] public section

/-!
# CollarReduction — operator-norm bounds for a self-adjoint transfer from collar decay

Abstract Hilbert-space statements. A bounded self-adjoint operator `T` (the transfer for one
time step) on a real or complex Hilbert space is bounded in norm by `q` as soon as suitable
trial data on a set with dense linear span decay geometrically at rate `q`. The trial data are
arbitrary sequences that converge, along a filter of trial levels, to the even correlations
`Re ⟪w, T^(2n) w⟫`. Nothing here constructs a lattice gauge theory: the predictors, collars and
trial levels of any application enter only through the hypotheses.

* `dense_even_moment_gap`, `dense_even_autocorrelation_gap` — a common geometric rate on a dense
  set bounds `‖T‖`.
* `logConvex_geometric_bound`, `logConvex_geometric_limit` — log-convexity turns an eventual
  geometric bound into a sharp one, stable under pointwise limits.
* `norm_le_of_cofinal_trial_word_moments` — cofinal trial moments on a densely spanning set.
* `norm_le_of_cofinal_shell_losses`, `norm_le_of_cofinal_finite_shell_losses` — relative loss of
  squared predictor norm at every collar.
* `finite_restarted_budget_geometric`, `norm_le_of_cofinal_restarted_budgets` — a restarted
  future budget `∑_{k>j} v k ≤ B v j`.
* `finite_two_collar_geometric`, `norm_le_of_cofinal_two_collar_budgets` — a two-collar bound
  `v (j+1) + v (j+2) ≤ (t + t²) v j`.
* `norm_le_of_cofinal_full_future_budgets` — future-only predictors at the full separation,
  through Cauchy–Schwarz.
* Auxiliary, not used by the reductions: `norm_sq_le_centered_of_orthogonal`,
  `integral_inv_le_kantorovich`, `planar_su3_trace_variance_bounds`,
  `no_selfadjoint_linear_retention_profile`.
-/

namespace CollarReduction

/-- A nonnegative log-convex sequence bounded by a fixed geometric rate
cannot have its first successive ratio greater than that rate. -/
private theorem first_ratio_le (a : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (h0 : 0 < a 0)
    (hconv : ∀ n, a (n+1)^2 ≤ a n * a (n+2))
    (C : ℝ) (hupper : ∀ n, a n ≤ C * q ^ n) :
    a 1 ≤ q * a 0 := by
  by_contra! hbad
  let r := a 1 / a 0
  have hqr : q < r := (lt_div_iff₀ h0).2 hbad
  have hr : 0 < r := hq.trans hqr
  have ratios : ∀ n, 0 < a n ∧ r * a n ≤ a (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simp [r, ne_of_gt h0]⟩
    | succ n ih =>
      obtain ⟨hn, hn'⟩ := ih
      have hn1 : 0 < a (n+1) := (mul_pos hr hn).trans_le hn'
      refine ⟨hn1, ?_⟩
      apply (le_of_mul_le_mul_left ?_ hn)
      calc
        a n * (r * a (n+1)) = (r * a n) * a (n+1) := by ring
        _ ≤ a (n+1) * a (n+1) := mul_le_mul_of_nonneg_right hn' hn1.le
        _ ≤ a n * a (n+2) := by simpa [pow_two] using hconv n
  have growth : ∀ n, r^n * a 0 ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        r^(n+1) * a 0 = r * (r^n * a 0) := by ring
        _ ≤ r * a n := mul_le_mul_of_nonneg_left ih hr.le
        _ ≤ a (n+1) := (ratios n).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / a 0) ((one_lt_div hq).2 hqr)
  have hlt := (div_lt_iff₀ h0).mp hn
  rw [div_pow, div_mul_eq_mul_div] at hlt
  exact (not_lt_of_ge ((growth n).trans (hupper n))) ((lt_div_iff₀ (pow_pos hq n)).mp hlt)

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A common geometric bound on even diagonal correlations on a dense set
gives an operator-norm bound for a bounded self-adjoint operator. The
prefactor may depend on the vector. In applications `H` is the invariant subspace orthogonal
to the vacuum. -/
theorem dense_even_moment_gap (T : H →L[𝕜] H) (hT : IsSelfAdjoint T)
    (D : Set H) (hD : Dense D) {q : ℝ} (hq : 0 < q)
    (moments : ∀ x ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖inner 𝕜 x ((T^(2*n)) x)‖ ≤ C * q ^ (2*n)) : ‖T‖ ≤ q := by
  apply T.opNorm_le_bound hq.le
  intro x
  refine hD.induction (P := fun v => ‖T v‖ ≤ q * ‖v‖) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) x
  intro v hv
  by_cases hz : v = 0
  · simp [hz]
  obtain ⟨C, hC, hM⟩ := moments v hv
  let a := fun n : ℕ => ‖(T^n) v‖
  have self_norm (z : H) : ‖inner 𝕜 z z‖ = ‖z‖^2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have square (n : ℕ) : ‖inner 𝕜 v ((T^(2*n)) v)‖ = a n ^ 2 := by
    rw [two_mul, pow_add]
    change ‖inner 𝕜 v ((T^n) ((T^n) v))‖ = _
    have heq : inner 𝕜 ((T^n) v) ((T^n) v) = inner 𝕜 v ((T^n) ((T^n) v)) :=
      (hT.pow n).isSymmetric v ((T^n) v)
    rw [← heq]
    exact self_norm _
  have hupper (n : ℕ) : a n ≤ Real.sqrt C * q ^ n := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq.le _))).mp
    rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, Nat.mul_comm n 2]
    exact (square n).symm.le.trans (hM n)
  have hconv (n : ℕ) : a (n+1)^2 ≤ a n * a (n+2) := by
    let z := (T^n) v
    have hcs := norm_inner_le_norm (𝕜 := 𝕜) z (T (T z))
    have heq : inner 𝕜 (T z) (T z) = inner 𝕜 z (T (T z)) := hT.isSymmetric z (T z)
    rw [← heq, self_norm] at hcs
    simpa only [a, z, pow_succ', mul_apply_eq_comp] using hcs
  have result := first_ratio_le a q hq (by simpa [a] using norm_pos_iff.mpr hz)
    hconv (Real.sqrt C) hupper
  simpa [a] using result

/-- The directly observable version uses only one-sided upper bounds on
the real part of the even autocorrelations. Self-adjointness makes each
even autocorrelation a squared norm. -/
theorem dense_even_autocorrelation_gap (T : H →L[𝕜] H) (hT : IsSelfAdjoint T)
    (D : Set H) (hD : Dense D) {q : ℝ} (hq : 0 < q)
    (moments : ∀ x ∈ D, ∃ C : ℝ, ∀ n : ℕ,
      RCLike.re (inner 𝕜 x ((T^(2*n)) x)) ≤ C * q ^ (2*n)) : ‖T‖ ≤ q := by
  apply dense_even_moment_gap T hT D hD hq
  intro x hx
  obtain ⟨C, hC⟩ := moments x hx
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  have heq : inner 𝕜 x ((T^(2*n)) x) = inner 𝕜 ((T^n) x) ((T^n) x) := by
    rw [two_mul, pow_add]
    exact ((hT.pow n).isSymmetric x ((T^n) x)).symm
  calc
    ‖inner 𝕜 x ((T^(2*n)) x)‖ = RCLike.re (inner 𝕜 x ((T^(2*n)) x)) := by
      rw [heq, inner_self_eq_norm_sq, inner_self_eq_norm_sq_to_K, norm_pow,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ ≤ C * q ^ (2*n) := hC n
    _ ≤ max C 0 * q ^ (2*n) := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq.le _)

#print axioms dense_even_moment_gap
#print axioms dense_even_autocorrelation_gap

/-- Any eventual geometric upper bound on a nonnegative log-convex sequence
implies the sharp bound with the initial term as its prefactor, even if
that initial term is zero. Neither the eventual constant nor the starting
time occurs in the conclusion. -/
theorem logConvex_geometric_bound (b : ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hb : ∀ n, 0 ≤ b n)
    (hconv : ∀ n, b (n+1)^2 ≤ b n * b (n+2))
    (htail : ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, b n ≤ C * q^n) :
    ∀ n, b n ≤ b 0 * q^n := by
  -- Enlarge the arbitrary tail constant to cover the finite prefix.
  obtain ⟨C, N, hN⟩ := htail
  have envelope : ∃ A : ℝ, ∀ n, b n ≤ A * q^n := by
    induction N generalizing C with
    | zero => exact ⟨C, fun n => hN n (Nat.zero_le n)⟩
    | succ k ih =>
      apply ih (C := max C (b k / q^k))
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hkn
      · exact (div_le_iff₀ (pow_pos hq _)).mp (le_max_right _ _)
      · exact (hN n hkn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg hq.le _))
  obtain ⟨A, hA⟩ := envelope
  -- Apply the first-ratio estimate at every shift. At a zero, log-convexity
  -- forces the next term to vanish as well.
  have step (k : ℕ) : b (k+1) ≤ q * b k := by
    rcases (hb k).eq_or_lt with hz | hp
    · have hzero := hconv k
      rw [← hz, zero_mul] at hzero
      rw [← hz, mul_zero]
      nlinarith [sq_nonneg (b (k+1))]
    · apply first_ratio_le (fun n => b (k+n)) q hq (by simpa using hp)
        (fun n => by simpa [Nat.add_assoc] using hconv (k+n)) (A*q^k)
      intro n
      simpa [pow_add, mul_assoc] using hA (k+n)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      b (n+1) ≤ q * b n := step n
      _ ≤ q * (b 0 * q^n) := mul_le_mul_of_nonneg_left ih hq.le
      _ = b 0 * q^(n+1) := by ring

/-- A common geometric rate survives pointwise limits of log-convex
sequences, even when their tail constants and cutoff times vary freely. -/
theorem logConvex_geometric_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (b : ι → ℕ → ℝ) (limit : ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (hb : ∀ i n, 0 ≤ b i n)
    (hconv : ∀ i n, b i (n+1)^2 ≤ b i n * b i (n+2))
    (htail : ∀ i, ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, b i n ≤ C * q^n)
    (hlim : ∀ n, Filter.Tendsto (fun i => b i n) l (nhds (limit n))) :
    ∀ n, limit n ≤ limit 0 * q^n := by
  intro n
  exact le_of_tendsto_of_tendsto' (hlim n) ((hlim 0).mul_const (q^n))
    (fun i => logConvex_geometric_bound (b i) hq (hb i) (hconv i) (htail i) n)

#print axioms logConvex_geometric_bound
#print axioms logConvex_geometric_limit

private theorem even_re_eq_norm_sq (T : H →L[𝕜] H) (hT : IsSelfAdjoint T)
    (v : H) (n : ℕ) :
    RCLike.re (inner 𝕜 v ((T^(2*n)) v)) = ‖(T^n) v‖^2 := by
  rw [two_mul, pow_add]
  have heq : inner 𝕜 v ((T^n) ((T^n) v)) = inner 𝕜 ((T^n) v) ((T^n) v) :=
    ((hT.pow n).isSymmetric v ((T^n) v)).symm
  exact (congrArg RCLike.re heq).trans (inner_self_eq_norm_sq _)

private theorem norm_le_of_word_power_bounds (T : H →L[𝕜] H) (hT : IsSelfAdjoint T)
    (W : Set H) (hW : Dense (Submodule.span 𝕜 W : Set H)) {q : ℝ} (hq : 0 < q)
    (word : ∀ w ∈ W, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(T^n) w‖ ≤ C * q^n) :
    ‖T‖ ≤ q := by
  -- The geometric estimate with an arbitrary nonnegative prefactor is stable
  -- under finite linear combinations by the triangle inequality.
  let good : H → Prop := fun x => ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(T^n) x‖ ≤ C * q^n
  have span_good {v : H} (hv : v ∈ Submodule.span 𝕜 W) : good v := by
    induction hv using Submodule.span_induction with
    | mem w hw => exact word w hw
    | zero => exact ⟨0, le_rfl, fun n => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, hA, hAx⟩ := hx
      obtain ⟨B, hB, hBy⟩ := hy
      refine ⟨A+B, add_nonneg hA hB, fun n => ?_⟩
      rw [map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hAx n) (hBy n))
    | smul c x _ hx =>
      obtain ⟨A, hA, hAx⟩ := hx
      refine ⟨‖c‖ * A, mul_nonneg (norm_nonneg _) hA, fun n => ?_⟩
      rw [map_smul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hAx n) (norm_nonneg _)
  apply dense_even_autocorrelation_gap T hT (Submodule.span 𝕜 W : Set H) hW hq
  intro v hv
  obtain ⟨C, hC, hvC⟩ := span_good hv
  refine ⟨C^2, fun n => ?_⟩
  rw [even_re_eq_norm_sq T hT]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (pow_nonneg hq.le _))).mpr (hvC n)
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm n 2] using hsq

/-- Trial autocorrelations tested on generators with dense *linear span*
suffice to bound a self-adjoint operator. For each generator,
arbitrarily late successful trial indices suffice; neither the geometric
prefactors, the starting times, nor the successful indices must be shared.
The trial index is arbitrary, and the moment labelled n measures 2*n ticks. -/
theorem norm_le_of_cofinal_trial_word_moments {ι : Type*} (l : Filter ι)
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
  have word (w : H) (hw : w ∈ W) (n : ℕ) : ‖(T^n) w‖ ≤ ‖w‖ * q^n := by
    have hgeometric : RCLike.re (inner 𝕜 w ((T^(2*n)) w)) ≤
        RCLike.re (inner 𝕜 w ((T^(2*0)) w)) * (q^2)^n := by
      apply le_of_tendsto_of_tendsto_of_frequently (hlim w hw n)
        ((hlim w hw 0).mul_const ((q^2)^n))
      apply (hgood w hw).mono
      rintro i ⟨hn, hc, C, N, htail⟩
      apply logConvex_geometric_bound _ (sq_pos_of_pos hq) hn hc _ n
      exact ⟨C, N, fun k hk => by simpa [pow_mul] using htail k hk⟩
    rw [even_re_eq_norm_sq T hT, even_re_eq_norm_sq T hT] at hgeometric
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg hq.le _))).mp
    simpa only [pow_zero, one_apply_eq_self, mul_pow, ← pow_mul, Nat.mul_comm n 2]
      using hgeometric
  exact norm_le_of_word_power_bounds T hT W hW hq
    (fun w hw => ⟨‖w‖, norm_nonneg _, word w hw⟩)

#print axioms norm_le_of_cofinal_trial_word_moments
/-- Iterate a squared-norm contraction only through the shells that fit. -/
private theorem shell_iterate_le (v : ℕ → ℝ) (q : ℝ) (k : ℕ)
    (hstep : ∀ j < k, v (j+1) ≤ q^2 * v j) :
    v k ≤ v 0 * (q^k)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      v (k+1) ≤ q^2 * v k := hstep k (Nat.lt_succ_self _)
      _ ≤ q^2 * (v 0 * (q^k)^2) := mul_le_mul_of_nonneg_left
        (ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self _)))) (sq_nonneg q)
      _ = v 0 * (q^(k+1))^2 := by rw [pow_succ]; ring

/-- A trial moment at separation 2*n ticks may be bounded by a constant
times the square root of the predictor variance after 2*n shells. On each
successful trial the squared norms contract at every tick by q². The
comparison constant, initial norm and time cutoff may all depend on the
trial and the word. This version requires arbitrarily many shells on each
successful trial; the finite-window version
`norm_le_of_cofinal_finite_shell_losses` has different quantifiers. -/
theorem norm_le_of_cofinal_shell_losses {ι : Type*} (l : Filter ι)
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
  suffices hn : ‖T‖ ≤ q from ⟨hn, hn.trans_lt hq1⟩
  apply norm_le_of_cofinal_trial_word_moments l T hT W hW hq b hlim
  intro w hw
  apply (hgood w hw).mono
  rintro i ⟨hb, hlc, v, hv, hstep, C, hC, N, htail⟩
  refine ⟨hb, hlc, C * Real.sqrt (v 0), N, ?_⟩
  intro n hn
  have hs := Real.sqrt_le_sqrt (shell_iterate_le v q (2*n) (fun j _ => hstep j))
  rw [Real.sqrt_mul (hv 0), Real.sqrt_sq (pow_nonneg hq.le _)] at hs
  exact (htail n hn).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hs hC)

/-- For finite periodic trials, only the first n predictor losses are
needed at the fixed moment of separation 2*n ticks. The loss condition is
a fraction of the incoming squared norm, and the reflected moment is at
most the squared norm after n shells. The initial squared norm has a bound
depending only on the word. Successful trials and their predictor spaces
can vary with n. An application to a lattice construction must supply the
stated loss and comparison for its centered trial observables, the ordered
moment limits, the dense span in the space orthogonal to the vacuum, and
shells of one common time step. -/
theorem norm_le_of_cofinal_finite_shell_losses {ι : Type*} (l : Filter ι)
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
  suffices hn : ‖T‖ ≤ q from ⟨hn, hn.trans_lt hq1⟩
  apply norm_le_of_word_power_bounds T hT W hW hq
  intro w hw
  obtain ⟨A, hA, hwin⟩ := hfinite w hw
  refine ⟨Real.sqrt A, Real.sqrt_nonneg A, fun n => ?_⟩
  have hmoment : RCLike.re (inner 𝕜 w ((T^(2*n)) w)) ≤ A * (q^n)^2 := by
    apply le_of_tendsto_of_tendsto_of_frequently (hlim w hw n) tendsto_const_nhds
    apply (hwin n).mono
    rintro i ⟨M, hstart, hloss, hcmp⟩
    have hstep (j : ℕ) (hj : j < n) : ‖M (j+1)‖^2 ≤ q^2 * ‖M j‖^2 := by
      linarith [hloss j hj]
    exact hcmp.trans ((shell_iterate_le (fun j => ‖M j‖^2) q n hstep).trans
      (mul_le_mul_of_nonneg_right hstart (sq_nonneg _)))
  rw [even_re_eq_norm_sq T hT] at hmoment
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq.le _))).mp
  simpa only [mul_pow, Real.sq_sqrt hA] using hmoment

#print axioms norm_le_of_cofinal_shell_losses
#print axioms norm_le_of_cofinal_finite_shell_losses

/-- On a finite window a common bound on the relative sum remaining after
each restart forces geometric decay of the last term. This includes a zero
budget and windows of length zero. -/
theorem finite_restarted_budget_geometric (v : ℕ → ℝ) (N : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbudget : ∀ j ≤ N, ∑ k ∈ Finset.Ico (j+1) (N+1), v k ≤ B * v j) :
    v N ≤ (1+B) * (B/(1+B))^N * v 0 := by
  let S (j : ℕ) := ∑ k ∈ Finset.Ico j (N+1), v k
  have split (j : ℕ) (hj : j ≤ N) : S j = v j + S (j+1) :=
    Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hj) v
  have hden : 0 < 1+B := by linarith
  have hr : 0 ≤ B/(1+B) := div_nonneg hB hden.le
  have step (j : ℕ) (hj : j ≤ N) : S (j+1) ≤ (B/(1+B)) * S j := by
    have hb : S (j+1) ≤ B * v j := hbudget j hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hden, split j hj]
    linarith
  have dec (k : ℕ) (hk : k ≤ N) : S k ≤ (B/(1+B))^k * S 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      calc
        S (k+1) ≤ (B/(1+B)) * S k := step k hk'
        _ ≤ (B/(1+B)) * ((B/(1+B))^k * S 0) := mul_le_mul_of_nonneg_left (ih hk') hr
        _ = (B/(1+B))^(k+1) * S 0 := by rw [pow_succ]; ring
  have start : S 0 ≤ (1+B) * v 0 := by
    have hb : S (0+1) ≤ B * v 0 := hbudget 0 (Nat.zero_le _)
    rw [split 0 (Nat.zero_le _)]
    linarith
  calc
    v N = S N := by simp [S, Nat.Ico_succ_singleton]
    _ ≤ (B/(1+B))^N * S 0 := dec N le_rfl
    _ ≤ (B/(1+B))^N * ((1+B) * v 0) := mul_le_mul_of_nonneg_left start (pow_nonneg hr _)
    _ = _ := by ring

/-- A common restarted budget on squared predictor norms implies a gap
when good finite trials are cofinal for each fixed word and separation.
Each word needs one bound on its initial squared norm. The reflected
moment at separation 2*n ticks is bounded above by the final squared
norm; one predictor shell has the width of one transfer step. -/
theorem norm_le_of_cofinal_restarted_budgets {ι : Type*} (l : Filter ι)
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
  have hden : 0 < 1+B := by linarith
  have hr : 0 < B/(1+B) := div_pos hB hden
  have hq : 0 < Real.sqrt (B/(1+B)) := Real.sqrt_pos.2 hr
  have hq1 : Real.sqrt (B/(1+B)) < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).2
    rw [one_pow, div_lt_iff₀ hden, one_mul]
    linarith
  suffices hn : ‖T‖ ≤ Real.sqrt (B/(1+B)) from ⟨hn, hn.trans_lt hq1⟩
  apply norm_le_of_word_power_bounds T hT W hW hq
  intro w hw
  obtain ⟨A, hA, hwin⟩ := hfinite w hw
  have hstart := mul_nonneg hden.le hA
  refine ⟨Real.sqrt ((1+B)*A), Real.sqrt_nonneg _, fun n => ?_⟩
  have hmoment : RCLike.re (inner 𝕜 w ((T^(2*n)) w)) ≤ ((1+B)*A) * (B/(1+B))^n := by
    apply le_of_tendsto_of_tendsto_of_frequently (hlim w hw n) tendsto_const_nhds
    apply (hwin n).mono
    rintro i ⟨M, hM, hb, hc⟩
    calc
      b w i n ≤ ‖M n‖^2 := hc
      _ ≤ (1+B) * (B/(1+B))^n * ‖M 0‖^2 :=
        finite_restarted_budget_geometric (fun j => ‖M j‖^2) n hB.le hb
      _ ≤ (1+B) * (B/(1+B))^n * A :=
        mul_le_mul_of_nonneg_left hM (mul_nonneg hden.le (pow_nonneg hr.le _))
      _ = _ := by ring
  rw [even_re_eq_norm_sq T hT] at hmoment
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq.le _))).mp
  rw [mul_pow, Real.sq_sqrt hstart, ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt hr.le]
  exact hmoment

#print axioms finite_restarted_budget_geometric
#print axioms norm_le_of_cofinal_restarted_budgets

/-- A bound on each successive pair of collars gives exponential decay
through any finite window. Monotonicity controls its two endpoints. -/
theorem finite_two_collar_geometric (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (h0 : 0 ≤ v 0)
    (hmono : ∀ j < N, v (j+1) ≤ v j)
    (hpair : ∀ j, j+2 ≤ N → v (j+1) + v (j+2) ≤ (t+t^2) * v j) :
    v N ≤ t^N * (v 0 / t) := by
  cases N with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (le_div_iff₀ ht).2 (by simpa using mul_le_mul_of_nonneg_left ht1 h0)
  | succ k =>
    let U (j : ℕ) := (1+t)*v j + v (j+1)
    have step (j : ℕ) (hj : j < k) : U (j+1) ≤ t * U j := by
      dsimp [U]
      linarith [hpair j (by omega)]
    have iter (j : ℕ) (hj : j ≤ k) : U j ≤ t^j * U 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        calc
          U (j+1) ≤ t * U j := step j (by omega)
          _ ≤ t * (t^j * U 0) := mul_le_mul_of_nonneg_left (ih (by omega)) ht.le
          _ = t^(j+1) * U 0 := by rw [pow_succ]; ring
    have first : U 0 ≤ (2+t) * v 0 := by
      dsimp [U]
      linarith [hmono 0 (Nat.zero_lt_succ k)]
    have last : (2+t) * v (k+1) ≤ U k := by
      dsimp [U]
      have h := mul_le_mul_of_nonneg_left (hmono k (Nat.lt_succ_self k)) (by linarith : 0 ≤ 1+t)
      linarith
    have bound : (2+t) * v (k+1) ≤ (2+t) * (t^k * v 0) := calc
      _ ≤ U k := last
      _ ≤ t^k * U 0 := iter k le_rfl
      _ ≤ t^k * ((2+t) * v 0) := mul_le_mul_of_nonneg_left first (pow_nonneg ht.le _)
      _ = _ := by ring
    calc
      v (k+1) ≤ t^k * v 0 := (le_of_mul_le_mul_left bound (by linarith : 0 < 2+t))
      _ = t^(k+1) * (v 0 / t) := by rw [pow_succ]; field_simp

/-- A cofinal local two-collar bound on nonincreasing squared predictor
norms suffices for a transfer rate of sqrt(t). The good finite trial may
depend on the word and the endpoint. Only the initial bound is uniform
in the endpoint and trial, separately for each word. -/
theorem norm_le_of_cofinal_two_collar_budgets {ι : Type*} (l : Filter ι)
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
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hq1 : Real.sqrt t < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using ht1)
  suffices hn : ‖T‖ ≤ Real.sqrt t from ⟨hn, hn.trans_lt hq1⟩
  apply norm_le_of_word_power_bounds T hT W hW hq
  intro w hw
  obtain ⟨A, hA, hwin⟩ := hfinite w hw
  refine ⟨Real.sqrt (A/t), Real.sqrt_nonneg _, fun n => ?_⟩
  have hmoment : RCLike.re (inner 𝕜 w ((T^(2*n)) w)) ≤ (A/t) * t^n := by
    apply le_of_tendsto_of_tendsto_of_frequently (hlim w hw n) tendsto_const_nhds
    apply (hwin n).mono
    rintro i ⟨M, hM, hmono, hpair, hc⟩
    calc
      b w i n ≤ ‖M n‖^2 := hc
      _ ≤ t^n * (‖M 0‖^2/t) :=
        finite_two_collar_geometric (fun j => ‖M j‖^2) n ht ht1.le (sq_nonneg _) hmono hpair
      _ ≤ t^n * (A/t) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM ht.le)
        (pow_nonneg ht.le _)
      _ = _ := mul_comm _ _
  rw [even_re_eq_norm_sq T hT] at hmoment
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq.le _))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hA ht.le), ← pow_mul, Nat.mul_comm n 2, pow_mul,
    Real.sq_sqrt ht.le]
  exact hmoment

#print axioms finite_two_collar_geometric
#print axioms norm_le_of_cofinal_two_collar_budgets

/-- Removing the component along a unit vector costs at most the angle
allowed by an orthogonality constraint. In a density-weighted L² space,
the intended vectors are e = 1 and v = 1/p. -/
theorem norm_sq_le_centered_of_orthogonal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e v g : F) (he : ‖e‖ = 1)
    (hev : inner ℝ e v = 1) (hgv : inner ℝ g v = 0) :
    ‖g‖^2 / ‖v‖^2 ≤ ‖g - (inner ℝ e g) • e‖^2 := by
  let a := inner ℝ e g
  let y := g - a • e
  have hge : inner ℝ g e = a := real_inner_comm e g
  have hve : inner ℝ v e = 1 := (real_inner_comm e v).trans hev
  have hy : inner ℝ y (v-e) = -a := by
    dsimp only [y]
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right,
      hgv, hge, hev, real_inner_self_eq_norm_sq, he]
    ring
  have hv : ‖v-e‖^2 = ‖v‖^2-1 := by rw [norm_sub_sq_real, he, hve]; ring
  have hy2 : ‖y‖^2 = ‖g‖^2 - a^2 := by
    dsimp only [y]
    rw [norm_sub_sq_real, real_inner_smul_right, hge, norm_smul, he, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  have hcs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (abs_real_inner_le_norm y (v-e))
  rw [sq_abs, hy, neg_sq, mul_pow, hv] at hcs
  have hnv : v ≠ 0 := by rintro rfl; simp at hev
  apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hnv))).2
  change ‖g‖^2 ≤ ‖y‖^2 * ‖v‖^2
  linarith

open MeasureTheory in
/-- Averaging the chord bound for the reciprocal and using mean one gives
the Kantorovich bound for a scalar probability density on [m,M]. -/
theorem integral_inv_le_kantorovich {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : X → ℝ) {m M : ℝ} (hm : 0 < m)
    (hM : 0 < M) (hp : Integrable p μ) (hinv : Integrable (fun x => (p x)⁻¹) μ)
    (hmean : ∫ x, p x ∂μ = 1) (hb : ∀ᵐ x ∂μ, m ≤ p x ∧ p x ≤ M) :
    ∫ x, (p x)⁻¹ ∂μ ≤ (m+M)^2/(4*m*M) := by
  have h := integral_mono_ae (hinv.const_mul (m*M)) ((integrable_const (m+M)).sub hp) (by
    filter_upwards [hb] with x hx
    change (m*M)*(p x)⁻¹ ≤ m+M-p x
    rw [← div_eq_mul_inv, div_le_iff₀ (hm.trans_le hx.1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)])
  change (∫ x, (m*M)*(p x)⁻¹ ∂μ) ≤ ∫ x, (m+M)-p x ∂μ at h
  rw [integral_const_mul, integral_sub (integrable_const _) hp, hmean] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  apply (le_div_iff₀ (by positivity : 0 < 4*m*M)).2
  nlinarith [sq_nonneg (m+M-2)]

#print axioms norm_sq_le_centered_of_orthogonal
#print axioms integral_inv_le_kantorovich

/-- Three polynomial inequalities on the open unit interval. They arise as
bounds for the variance of the complex SU(3) fundamental trace and of its two
real components on the planar heat-kernel measure (R and I are twice the
component variances, so R+I = 2V); that interpretation is not formalized. -/
theorem planar_su3_trace_variance_bounds {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    let V (y : ℝ) := 1 - 9*y^8 + 8*y^9
    let R (y : ℝ) := 1 + 3*y^4 - 18*y^8 + 8*y^9 + 6*y^10
    let I (y : ℝ) := 1 - 3*y^4 + 8*y^9 - 6*y^10
    (0 < V x ∧ 4*x^8*V x < V (x^2)) ∧
    (0 < R x ∧ 4*x^8*R x < R (x^2)) ∧
    (0 < I x ∧ 8*x^8*I x < I (x^2)) := by
  intro V R I
  have hd : 0 < 1-x := sub_pos.mpr hx1
  have hr : 0 < R x := by
    have h : R x = (1-x)^2 * (1 + 2*x + 3*x^2 + 4*x^3 + 8*x^4 + 12*x^5 +
        16*x^6 + 20*x^7 + 6*x^8) := by dsimp [R]; ring
    rw [h]; positivity
  have hi : 0 < I x := by
    have h : I x = (1-x)^3 * (1 + 3*x + 6*x^2 + 10*x^3 + 12*x^4 + 12*x^5 +
        10*x^6 + 6*x^7) := by dsimp [I]; ring
    rw [h]; positivity
  have hrd : 4*x^8*R x < R (x^2) := by
    apply sub_pos.mp
    have h : R (x^2) - 4*x^8*R x = (1-x)^3 * (1 + 3*x + 6*x^2 + 10*x^3 +
        15*x^4 + 21*x^5 + 28*x^6 + 36*x^7 + 44*x^8 + 52*x^9 + 60*x^10 +
        68*x^11 + 64*x^12 + 24*x^13 + (1-x)*(24*x^13 + 44*x^14 +
        24*x^15 + 6*x^16)) := by dsimp [R]; ring
    rw [h]; positivity
  have hid : 8*x^8*I x < I (x^2) := by
    apply sub_pos.mp
    have h : I (x^2) - 8*x^8*I x = (1-x)^4 * (1 + 4*x + 10*x^2 + 20*x^3 +
        35*x^4 + 56*x^5 + 84*x^6 + 120*x^7 + 154*x^8 + 176*x^9 + 176*x^10 +
        144*x^11 + 94*x^12 + 6*x^13 + (1-x)*(34*x^13 + 30*x^14 +
        6*x^15)) := by dsimp [I]; ring
    rw [h]; positivity
  have split (y : ℝ) : R y + I y = 2*V y := by dsimp [R, I, V]; ring
  refine ⟨⟨by linarith [split x], ?_⟩, ⟨hr, hrd⟩, hi, hid⟩
  have hsum := congrArg (fun z : ℝ => (4*x^8)*z) (split x)
  have hextra : 0 < x^8*I x := mul_pos (pow_pos hx _) hi
  linarith [split (x^2)]

#print axioms planar_su3_trace_variance_bounds

/-- A future-only estimate at the full separation of a reflected pair uses the
norm of the endpoint predictor via Cauchy--Schwarz. The restarted variance
budget need only hold through that finite endpoint. A and C are uniform in
the trial and separation for each word. One collar is one step of T. -/
theorem norm_le_of_cofinal_full_future_budgets {ι : Type*} (l : Filter ι)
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
  let t := B/(1+B)
  have ht : 0 < t := div_pos hB (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith : 0 < 1+B)).2 (by linarith)
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  suffices hop : ‖T‖ ≤ Real.sqrt t from
    ⟨hop, hop.trans_lt ((Real.sqrt_lt' zero_lt_one).2 (by simpa using ht1))⟩
  apply norm_le_of_word_power_bounds T hT W hW hq
  intro w hw
  obtain ⟨A, hA, C, hC, hwin⟩ := hfinite w hw
  let D := C * Real.sqrt ((1+B)*A)
  have hD : 0 ≤ D := mul_nonneg hC (Real.sqrt_nonneg _)
  refine ⟨Real.sqrt D, Real.sqrt_nonneg _, fun n => ?_⟩
  have hm : RCLike.re (inner 𝕜 w ((T^(2*n)) w)) ≤ D * t^n := by
    apply le_of_tendsto_of_tendsto_of_frequently (hlim w hw n) tendsto_const_nhds
    apply (hwin n).mono
    rintro i ⟨v, hv, hb, hc⟩
    have hend : v (2*n) ≤ ((1+B)*A) * (t^n)^2 := by
      calc
        v (2*n) ≤ (1+B)*t^(2*n)*v 0 := finite_restarted_budget_geometric v (2*n) hB.le hb
        _ ≤ (1+B)*t^(2*n)*A := mul_le_mul_of_nonneg_left hv
          (mul_nonneg (by linarith) (pow_nonneg ht.le _))
        _ = _ := by rw [Nat.mul_comm 2 n, pow_mul]; ring
    have hs := Real.sqrt_le_sqrt hend
    rw [Real.sqrt_mul (mul_nonneg (by linarith) hA), Real.sqrt_sq (pow_nonneg ht.le _)] at hs
    exact hc.trans (by simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left hs hC)
  rw [even_re_eq_norm_sq T hT] at hm
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq.le _))).mp
  have hpow : (Real.sqrt t ^ n)^2 = t^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt ht.le]
  rwa [mul_pow, Real.sq_sqrt hD, hpow]

/-- Squared retentions 1, 1-d, 1-2d with d > 0 (linear loss) cannot be the
first three squared norms of a unit vector under a self-adjoint operator:
log-convexity of the squared norms fails by d². -/
theorem no_selfadjoint_linear_retention_profile (T : H →L[𝕜] H) (hT : IsSelfAdjoint T)
    (w : H) (hw : ‖w‖ = 1) {d : ℝ} (hd : 0 < d)
    (hfirst : ‖T w‖^2 = 1-d) : ‖T (T w)‖^2 ≠ 1-2*d := by
  intro hsecond
  have hcs := norm_inner_le_norm (𝕜 := 𝕜) w (T (T w))
  have heq : inner 𝕜 (T w) (T w) = inner 𝕜 w (T (T w)) := hT.isSymmetric w (T w)
  rw [← heq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), hw, one_mul] at hcs
  have hs := (sq_le_sq₀ (sq_nonneg ‖T w‖) (norm_nonneg _)).2 hcs
  rw [hfirst, hsecond] at hs
  nlinarith [sq_pos_of_pos hd]

#print axioms norm_le_of_cofinal_full_future_budgets
#print axioms no_selfadjoint_linear_retention_profile
end CollarReduction
