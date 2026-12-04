module
public import Mathlib
public import CollarReduction

@[expose] public section

/-!
# FiniteThreshold — finite-space collar-move identities and the level-set threshold lemma

Model.  `Ω` is a finite type, `p : Ω → ℝ` a family of NONNEGATIVE weights (no
normalisation is assumed: every statement below is homogeneous in `p`, so the
good-sector quantity `W_g` is the instance with weights `p · 1_G`).  A map
`c : Ω → ι` is the "frozen data"; its fibres are the conditioning cells.

* `cellMass p c i`      = Σ_{c ω = i} p ω
* `condMean p c Y i`    = (Σ_{c ω = i} p ω Y ω) / cellMass p c i
  (Lean's `x / 0 = 0` convention on null cells; nothing depends on it, because
  a null cell carries zero weight in every sum below).
* `W p c Y`             = Σ_ω p ω (Y ω − condMean p c Y (c ω))²  = E Var(Y | c).
* `K p c ω ω'`          = [c ω = c ω'] p ω p ω' / cellMass p c (c ω), the
  heat-bath (same-fibre independent replica) kernel.

Nothing here uses measure theory: all objects are finite sums.
-/

open Finset

namespace FiniteThreshold

variable {Ω : Type*} [Fintype Ω] {ι : Type*} [DecidableEq ι]

/-- Mass of the cell `i` of the map `c`. -/
noncomputable def cellMass (p : Ω → ℝ) (c : Ω → ι) (i : ι) : ℝ :=
  ∑ ω, if c ω = i then p ω else 0

/-- Conditional mean of `Y` on the cell `i` of `c`. -/
noncomputable def condMean (p : Ω → ℝ) (c : Ω → ι) (Y : Ω → ℝ) (i : ι) : ℝ :=
  (∑ ω, if c ω = i then p ω * Y ω else 0) / cellMass p c i

/-- `W p c Y = E Var(Y | c)` (unnormalised weights). -/
noncomputable def W (p : Ω → ℝ) (c : Ω → ι) (Y : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (Y ω - condMean p c Y (c ω)) ^ 2

/-- Heat-bath kernel: draw `ω'` from the same cell as `ω`, independently. -/
noncomputable def K (p : Ω → ℝ) (c : Ω → ι) (ω ω' : Ω) : ℝ :=
  if c ω = c ω' then p ω * p ω' / cellMass p c (c ω) else 0

/-- `f` is constant on the cells of `c` (i.e. `f` is a function of the frozen data). -/
def CellMeasurable (c : Ω → ι) (f : Ω → ℝ) : Prop :=
  ∀ ω ω', c ω = c ω' → f ω = f ω'

/-- `c` refines `h`: every cell of `c` lies in a cell of `h` (`h` is coarser,
`h` factors through `c`). -/
def Refines {κ : Type*} (c : Ω → ι) (h : Ω → κ) : Prop :=
  ∀ ω ω', c ω = c ω' → h ω = h ω'

section basic

variable {p : Ω → ℝ} {c : Ω → ι}

lemma cellMass_nonneg (hp : ∀ ω, 0 ≤ p ω) (i : ι) : 0 ≤ cellMass p c i :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hp ω]

lemma le_cellMass (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) : p ω ≤ cellMass p c (c ω) := by
  have := Finset.single_le_sum (f := fun ω' => if c ω' = c ω then p ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [hp ω']) (Finset.mem_univ ω)
  simpa [cellMass] using this

lemma mul_div_cellMass_self (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) :
    p ω / cellMass p c (c ω) * cellMass p c (c ω) = p ω := by
  by_cases h : cellMass p c (c ω) = 0
  · have : p ω = 0 := le_antisymm (h ▸ le_cellMass hp ω) (hp ω)
    simp [this]
  · field_simp

lemma K_nonneg (hp : ∀ ω, 0 ≤ p ω) (ω ω' : Ω) : 0 ≤ K p c ω ω' := by
  unfold K
  split_ifs
  · exact div_nonneg (mul_nonneg (hp ω) (hp ω')) (cellMass_nonneg hp _)
  · exact le_rfl

lemma K_eq_zero_or (ω ω' : Ω) : K p c ω ω' = 0 ∨ c ω = c ω' := by
  unfold K
  by_cases h : c ω = c ω'
  · exact Or.inr h
  · exact Or.inl (ite_eq_right h)

lemma K_symm (ω ω' : Ω) : K p c ω ω' = K p c ω' ω := by
  unfold K
  by_cases h : c ω = c ω'
  · rw [ite_eq_left h, ite_eq_left h.symm, h, mul_comm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `Σ_{ω'} K ω ω' F ω' = p ω · E[F | c](ω)`. -/
lemma K_mul_sum (F : Ω → ℝ) (ω : Ω) :
    ∑ ω', K p c ω ω' * F ω' = p ω * condMean p c F (c ω) := by
  unfold K condMean
  have : ∀ ω', (if c ω = c ω' then p ω * p ω' / cellMass p c (c ω) else 0) * F ω'
      = p ω / cellMass p c (c ω) * (if c ω' = c ω then p ω' * F ω' else 0) := by
    intro ω'
    by_cases h : c ω = c ω'
    · rw [ite_eq_left h, ite_eq_left h.symm]; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  rw [Finset.sum_congr rfl fun ω' _ => this ω', ← Finset.mul_sum]
  ring

/-- Row sums of the heat-bath kernel are the weights. -/
lemma K_row (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) : ∑ ω', K p c ω ω' = p ω := by
  have h := K_mul_sum (p := p) (c := c) (fun _ => 1) ω
  simp only [mul_one] at h
  rw [h]
  unfold condMean
  have : (∑ ω', if c ω' = c ω then p ω' * 1 else 0) = cellMass p c (c ω) := by
    simp [cellMass]
  rw [this]
  by_cases h0 : cellMass p c (c ω) = 0
  · have : p ω = 0 := le_antisymm (h0 ▸ le_cellMass hp ω) (hp ω)
    simp [this]
  · rw [div_self h0, mul_one]

/-- Column sums of the heat-bath kernel are the weights. -/
lemma K_col (hp : ∀ ω, 0 ≤ p ω) (ω' : Ω) : ∑ ω, K p c ω ω' = p ω' := by
  rw [Finset.sum_congr rfl fun ω _ => K_symm (p := p) (c := c) ω ω']
  exact K_row hp ω'

lemma K_mul_cell {g : Ω → ℝ} (hg : CellMeasurable c g) (ω ω' : Ω) :
    K p c ω ω' * g ω' = K p c ω ω' * g ω := by
  rcases K_eq_zero_or (p := p) (c := c) ω ω' with h | h
  · simp [h]
  · rw [hg ω ω' h]

lemma cellMeasurable_condMean (F : Ω → ℝ) :
    CellMeasurable c (fun ω => condMean p c F (c ω)) := by
  intro ω ω' h; simp only [h]

omit [Fintype Ω] [DecidableEq ι] in
lemma cellMeasurable_comp (b : ι → ℝ) : CellMeasurable c (fun ω => b (c ω)) := by
  intro ω ω' h; simp only [h]

/-- Orthogonality / tower property: for any `c`-measurable `g`,
`E[E[F|c] · g] = E[F · g]`. -/
theorem sum_condMean_mul (hp : ∀ ω, 0 ≤ p ω) (F : Ω → ℝ) {g : Ω → ℝ}
    (hg : CellMeasurable c g) :
    ∑ ω, p ω * condMean p c F (c ω) * g ω = ∑ ω, p ω * F ω * g ω := by
  calc
    ∑ ω, p ω * condMean p c F (c ω) * g ω
        = ∑ ω, ∑ ω', K p c ω ω' * (F ω' * g ω') := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← K_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [mul_comm (F ω') (g ω'), ← mul_assoc, K_mul_cell hg ω ω']
          ring
    _ = ∑ ω', ∑ ω, K p c ω ω' * (F ω' * g ω') := Finset.sum_comm
    _ = ∑ ω', p ω' * F ω' * g ω' := by
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [← Finset.sum_mul, K_col hp ω']
          ring

lemma W_nonneg (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) : 0 ≤ W p c Y :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)

/-- Pythagoras for the conditional mean: for every `c`-measurable predictor `f`,
`E(Y − f)² = W + E(E[Y|c] − f)²`. -/
theorem sum_sq_sub_eq (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) {f : Ω → ℝ}
    (hf : CellMeasurable c f) :
    ∑ ω, p ω * (Y ω - f ω) ^ 2
      = W p c Y + ∑ ω, p ω * (condMean p c Y (c ω) - f ω) ^ 2 := by
  set m : Ω → ℝ := fun ω => condMean p c Y (c ω) with hm
  have hg : CellMeasurable c (fun ω => m ω - f ω) := by
    intro ω ω' h
    simp only [hm, h, hf ω ω' h]
  have horth := sum_condMean_mul hp Y hg
  have expand : ∀ ω, p ω * (Y ω - f ω) ^ 2
      = p ω * (Y ω - m ω) ^ 2 + p ω * (m ω - f ω) ^ 2
        + 2 * (p ω * Y ω * (m ω - f ω) - p ω * condMean p c Y (c ω) * (m ω - f ω)) := by
    intro ω; simp only [hm]; ring
  rw [Finset.sum_congr rfl fun ω _ => expand ω, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, horth]
  simp only [W, hm, sub_self, mul_zero, add_zero]

/-- `W` is at most the error of any `c`-measurable predictor. -/
theorem W_le (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) {f : Ω → ℝ} (hf : CellMeasurable c f) :
    W p c Y ≤ ∑ ω, p ω * (Y ω - f ω) ^ 2 := by
  rw [sum_sq_sub_eq hp Y hf]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))

end basic

/-! ## Part A (the collar-move reduction) -/

section targetA

variable {p : Ω → ℝ} {c : Ω → ι}

/-- **A1.** `W = E Var(Y|c)` is the least squared error over all predictors
`b ∘ c` that are functions of the frozen data, attained at `b = condMean`. -/
theorem A1_W_isLeast (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) :
    IsLeast (Set.range fun b : ι → ℝ => ∑ ω, p ω * (Y ω - b (c ω)) ^ 2) (W p c Y) := by
  refine ⟨⟨condMean p c Y, rfl⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact W_le hp Y (cellMeasurable_comp b)

/-- **A1** (expansion form): `E(Y − b∘c)² = W + E(m∘c − b∘c)²`. -/
theorem A1_expansion (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (b : ι → ℝ) :
    ∑ ω, p ω * (Y ω - b (c ω)) ^ 2
      = W p c Y + ∑ ω, p ω * (condMean p c Y (c ω) - b (c ω)) ^ 2 :=
  sum_sq_sub_eq hp Y (cellMeasurable_comp b)

/-- Kernel form of the heat-bath identity. -/
theorem heatBath_K (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) :
    ∑ ω, ∑ ω', K p c ω ω' * (Y ω - Y ω') ^ 2 = 2 * W p c Y := by
  set m : Ω → ℝ := fun ω => condMean p c Y (c ω) with hm
  have point : ∀ ω ω', K p c ω ω' * (Y ω - Y ω') ^ 2
      = K p c ω ω' * (Y ω - m ω) ^ 2 + K p c ω ω' * (Y ω' - m ω') ^ 2
        - 2 * (Y ω - m ω) * (K p c ω ω' * Y ω' - K p c ω ω' * m ω) := by
    intro ω ω'
    rcases K_eq_zero_or (p := p) (c := c) ω ω' with h | h
    · simp [h]
    · have : m ω' = m ω := by simp only [hm, h]
      rw [this]; ring
  have cross : ∀ ω, ∑ ω', (K p c ω ω' * Y ω' - K p c ω ω' * m ω) = 0 := by
    intro ω
    rw [Finset.sum_sub_distrib, K_mul_sum, ← Finset.sum_mul, K_row hp]
    simp only [hm]; ring
  have t1 : ∑ ω, ∑ ω', K p c ω ω' * (Y ω - m ω) ^ 2 = W p c Y := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_mul, K_row hp]
  have t2 : ∑ ω, ∑ ω', K p c ω ω' * (Y ω' - m ω') ^ 2 = W p c Y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [← Finset.sum_mul, K_col hp]
  have t3 : ∑ ω, ∑ ω', 2 * (Y ω - m ω) * (K p c ω ω' * Y ω' - K p c ω ω' * m ω) = 0 := by
    refine Finset.sum_eq_zero fun ω _ => ?_
    rw [← Finset.mul_sum, cross ω, mul_zero]
  simp_rw [point, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [t1, t2, t3]; ring

/-- **A2 (heat bath).** Redrawing `ω'` independently from the cell of `ω`
displaces `Y` by exactly `2W`:
`Σ_{ω,ω' same cell} p ω p ω' / P(c ω) · (Y ω − Y ω')² = 2W`. -/
theorem A2_heatBath (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) :
    ∑ ω, ∑ ω', (if c ω = c ω' then p ω * p ω' / cellMass p c (c ω) else 0)
        * (Y ω - Y ω') ^ 2 = 2 * W p c Y :=
  heatBath_K hp Y

/-- **A3 (any same-cell coupling).** Every coupling `π` of `p` with itself that
is supported on same-cell pairs displaces `Y` by at most `4W`. -/
theorem A3_coupling_le (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (π : Ω → Ω → ℝ)
    (hπ0 : ∀ ω ω', 0 ≤ π ω ω') (hsupp : ∀ ω ω', c ω ≠ c ω' → π ω ω' = 0)
    (hrow : ∀ ω, ∑ ω', π ω ω' = p ω) (hcol : ∀ ω', ∑ ω, π ω ω' = p ω') :
    ∑ ω, ∑ ω', π ω ω' * (Y ω - Y ω') ^ 2 ≤ 4 * W p c Y := by
  have _ := hp
  set m : Ω → ℝ := fun ω => condMean p c Y (c ω) with hm
  have point : ∀ ω ω', π ω ω' * (Y ω - Y ω') ^ 2
      ≤ 2 * (π ω ω' * (Y ω - m ω) ^ 2) + 2 * (π ω ω' * (Y ω' - m ω') ^ 2) := by
    intro ω ω'
    by_cases h : c ω = c ω'
    · have : m ω' = m ω := by simp only [hm, h]
      rw [this]
      have key : (Y ω - Y ω') ^ 2 ≤ 2 * (Y ω - m ω) ^ 2 + 2 * (Y ω' - m ω) ^ 2 := by
        nlinarith [sq_nonneg (Y ω + Y ω' - 2 * m ω)]
      nlinarith [mul_le_mul_of_nonneg_left key (hπ0 ω ω')]
    · simp [hsupp ω ω' h]
  have t1 : ∑ ω, ∑ ω', π ω ω' * (Y ω - m ω) ^ 2 = W p c Y := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_mul, hrow]
  have t2 : ∑ ω, ∑ ω', π ω ω' * (Y ω' - m ω') ^ 2 = W p c Y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [← Finset.sum_mul, hcol]
  calc
    ∑ ω, ∑ ω', π ω ω' * (Y ω - Y ω') ^ 2
        ≤ ∑ ω, ∑ ω', (2 * (π ω ω' * (Y ω - m ω) ^ 2) + 2 * (π ω ω' * (Y ω' - m ω') ^ 2)) :=
          Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => point ω ω'
    _ = 4 * W p c Y := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [t1, t2]; ring

/-- Shrinking the weights pointwise cannot increase `W`. -/
theorem W_mono_weights {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hqp : ∀ ω, q ω ≤ p ω)
    (Y : Ω → ℝ) : W q c Y ≤ W p c Y := by
  calc
    W q c Y ≤ ∑ ω, q ω * (Y ω - condMean p c Y (c ω)) ^ 2 :=
      W_le hq Y (cellMeasurable_condMean (p := p) Y)
    _ ≤ W p c Y :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hqp ω) (sq_nonneg _)

/-- Coarsening the frozen data cannot decrease `W`. -/
theorem W_le_of_refines {κ : Type*} [DecidableEq κ] {h : Ω → κ} (hp : ∀ ω, 0 ≤ p ω)
    (hch : Refines c h) (Y : Ω → ℝ) : W p c Y ≤ W p h Y := by
  apply W_le hp Y
  intro ω ω' e
  simp only [hch ω ω' e]

/-- **A4 (the collar-move chain).** The good-sector quantity `W_g` (weights `p · 1_G`)
is at most `E Var(Y | c)`, which is at most `E Var(Y | h)` for any `h` coarser
than `c`. -/
theorem A4_chain {κ : Type*} [DecidableEq κ] {h : Ω → κ} (hp : ∀ ω, 0 ≤ p ω)
    (G : Ω → Prop) [DecidablePred G] (hch : Refines c h) (Y : Ω → ℝ) :
    W (fun ω => if G ω then p ω else 0) c Y ≤ W p c Y ∧ W p c Y ≤ W p h Y := by
  refine ⟨W_mono_weights (fun ω => ?_) (fun ω => ?_) Y, W_le_of_refines hp hch Y⟩
  · split_ifs
    · exact hp ω
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hp ω

end targetA

/-! ## Part B (the level-set threshold lemma, the `√(ε(2−ε))` branch)

`h : Ω → ι` is the coarser frozen data `H`; `𝓔(f) := E Var(f | H) = W p h f`;
the replica `Y'` given `H` is the heat-bath kernel `K p h` of A2. -/

section targetB

variable {p : Ω → ℝ} {h : Ω → ι}

/-- Upper threshold indicator `1{a ≤ g}`. -/
noncomputable def thr (g : Ω → ℝ) (a : ℝ) : Ω → ℝ := fun ω => if a ≤ g ω then 1 else 0

/-- Lower threshold indicator `1{g ≤ a}`. -/
noncomputable def thrLo (g : Ω → ℝ) (a : ℝ) : Ω → ℝ := fun ω => if g ω ≤ a then 1 else 0

/-- Weight of an event, given by its indicator. -/
noncomputable def Pr (p : Ω → ℝ) (A : Ω → ℝ) : ℝ := ∑ ω, p ω * A ω

omit [DecidableEq ι] in
lemma Pr_thr_nonneg (hp : ∀ ω, 0 ≤ p ω) (g : Ω → ℝ) (a : ℝ) : 0 ≤ Pr p (thr g a) :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (by unfold thr; split_ifs <;> norm_num)

omit [DecidableEq ι] in
lemma Pr_thrLo_nonneg (hp : ∀ ω, 0 ≤ p ω) (g : Ω → ℝ) (a : ℝ) : 0 ≤ Pr p (thrLo g a) :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (by unfold thrLo; split_ifs <;> norm_num)

/-- The threshold quantity: for an indicator `A` (`A² = A`),
`Q(A) := 𝓔(1_A) = E[p_A (1 − p_A)]`, `p_A = E[1_A | H]`. -/
theorem Q_eq (hp : ∀ ω, 0 ≤ p ω) (A : Ω → ℝ) (hA : ∀ ω, A ω ^ 2 = A ω) :
    W p h A = ∑ ω, p ω * (condMean p h A (h ω) * (1 - condMean p h A (h ω))) := by
  have h1 := sum_condMean_mul hp A (cellMeasurable_condMean (p := p) (c := h) A)
  have h2 := sum_condMean_mul hp A (c := h) (g := fun _ => 1) (fun _ _ _ => rfl)
  have hexp : W p h A = ∑ ω, p ω * A ω * 1 - 2 * ∑ ω, p ω * A ω * condMean p h A (h ω)
      + ∑ ω, p ω * condMean p h A (h ω) * condMean p h A (h ω) := by
    unfold W
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have := hA ω
    linear_combination (p ω) * this
  rw [hexp, ← h1, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

/-- Dirichlet-form expression of `𝓔` (A2 rearranged). -/
lemma W_eq_half_K (hp : ∀ ω, 0 ≤ p ω) (f : Ω → ℝ) :
    W p h f = (1/2) * ∑ ω, ∑ ω', K p h ω ω' * (f ω - f ω') ^ 2 := by
  rw [heatBath_K hp]; ring

lemma sq_pos_neg_parts (x y : ℝ) :
    (max x 0 - max y 0) ^ 2 + (max (-x) 0 - max (-y) 0) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.2 hx),
      max_eq_right (neg_nonpos.2 hy)]; nlinarith
  · rw [max_eq_left hx, max_eq_right hy, max_eq_right (neg_nonpos.2 hx),
      max_eq_left (neg_nonneg.2 hy)]; nlinarith
  · rw [max_eq_right hx, max_eq_left hy, max_eq_left (neg_nonneg.2 hx),
      max_eq_right (neg_nonpos.2 hy)]; nlinarith
  · rw [max_eq_right hx, max_eq_right hy, max_eq_left (neg_nonneg.2 hx),
      max_eq_left (neg_nonneg.2 hy)]; nlinarith

/-- **B1 (sign split).** For any real `m`, with `u⁺ = (Y − m)₊`, `u⁻ = (m − Y)₊`:
`𝓔(u⁺) + 𝓔(u⁻) ≤ 𝓔(Y)`. -/
theorem B1_sign_split (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (m : ℝ) :
    W p h (fun ω => max (Y ω - m) 0) + W p h (fun ω => max (m - Y ω) 0) ≤ W p h Y := by
  rw [W_eq_half_K hp, W_eq_half_K hp, W_eq_half_K hp Y, ← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro ω _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω' _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (K_nonneg hp ω ω')
  have key := sq_pos_neg_parts (Y ω - m) (Y ω' - m)
  rw [neg_sub, neg_sub] at key
  calc _ ≤ (Y ω - m - (Y ω' - m)) ^ 2 := key
    _ = (Y ω - Y ω') ^ 2 := by ring

/-- **B0 (mediant step).** If `𝓔⁺ + 𝓔⁻ ≤ ε (S⁺ + S⁻)` with all quantities
nonnegative and `S⁺ + S⁻ > 0`, some side with positive second moment has
ratio `r± = 𝓔±/S± ≤ ε`. -/
theorem B0_mediant {Ep Em Sp Sm ε : ℝ} (hEp : 0 ≤ Ep) (hEm : 0 ≤ Em) (hSp : 0 ≤ Sp)
    (hSm : 0 ≤ Sm) (hS : 0 < Sp + Sm) (hE : Ep + Em ≤ ε * (Sp + Sm)) :
    (0 < Sp ∧ Ep / Sp ≤ ε) ∨ (0 < Sm ∧ Em / Sm ≤ ε) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rcases hSp.lt_or_eq with hp' | hp'
  · have a := (lt_div_iff₀ hp').1 (h1 hp')
    rcases hSm.lt_or_eq with hm' | hm'
    · have b := (lt_div_iff₀ hm').1 (h2 hm')
      nlinarith
    · subst hm'; nlinarith
  · subst hp'
    have hm' : 0 < Sm := by linarith
    have b := (lt_div_iff₀ hm').1 (h2 hm')
    nlinarith

/-! ### B2: layer cake on a finite space.  A *grid* for `g` is a list of
levels `s 0 < s 1 < … < s n` containing every value of `g` (the sorted values
of `g`, together with `0`, form one: `exists_grid`).  The thresholds are the
level sets `{g ≥ s (k+1)}`, the gaps `s (k+1) − s k`. -/

lemma grid_lt {n : ℕ} {s : ℕ → ℝ} (hs : ∀ k < n, s k < s (k+1)) {a b : ℕ}
    (hab : a < b) (hb : b ≤ n) : s a < s b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | heq
    · exact (ih hlt (by omega)).trans (hs b (by omega))
    · subst heq; exact hs a (by omega)

lemma grid_le_iff {n : ℕ} {s : ℕ → ℝ} (hs : ∀ k < n, s k < s (k+1)) {k i : ℕ}
    (hk : k + 1 ≤ n) (hi : i ≤ n) : s (k+1) ≤ s i ↔ k + 1 ≤ i := by
  constructor
  · intro hle
    by_contra hc
    push Not at hc
    exact absurd hle (not_le.2 (grid_lt hs hc hk))
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (grid_lt hs hlt hi).le
    · rw [heq]

lemma grid_mono {n : ℕ} {s : ℕ → ℝ} (hs : ∀ k < n, s k < s (k+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : s i ≤ s j := by
  rcases hij.lt_or_eq with hlt | heq
  · exact (grid_lt hs hlt hj).le
  · rw [heq]

/-- Pointwise layer cake: `s i − s 0 = Σ_k gap_k · 1{s i ≥ s (k+1)}`. -/
lemma layer_point {n : ℕ} {s : ℕ → ℝ} (hs : ∀ k < n, s k < s (k+1)) {i : ℕ} (hi : i ≤ n) :
    ∑ k ∈ range n, (s (k+1) - s k) * (if s (k+1) ≤ s i then (1:ℝ) else 0) = s i - s 0 := by
  have hpt : ∀ k ∈ range n, (s (k+1) - s k) * (if s (k+1) ≤ s i then (1:ℝ) else 0)
      = if k < i then s (k+1) - s k else 0 := by
    intro k hk
    rw [mem_range] at hk
    by_cases hki : k < i
    · rw [ite_eq_left ((grid_le_iff hs (by omega) hi).2 hki), ite_eq_left hki, mul_one]
    · rw [ite_eq_right (fun hh => hki ((grid_le_iff hs (by omega) hi).1 hh)), ite_eq_right hki, mul_zero]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  have hfil : (range n).filter (fun k => k < i) = range i := by
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hfil, Finset.sum_range_sub]

/-- Pointwise coarea: `|s i − s j| = Σ_k gap_k · (1{s i ≥ s(k+1)} − 1{s j ≥ s(k+1)})²`. -/
lemma layer_pair {n : ℕ} {s : ℕ → ℝ} (hs : ∀ k < n, s k < s (k+1)) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ range n, (s (k+1) - s k) *
      ((if s (k+1) ≤ s i then (1:ℝ) else 0) - (if s (k+1) ≤ s j then (1:ℝ) else 0)) ^ 2
      = |s i - s j| := by
  have main : ∀ a b : ℕ, a ≤ b → b ≤ n →
      ∑ k ∈ range n, (s (k+1) - s k) *
        ((if s (k+1) ≤ s a then (1:ℝ) else 0) - (if s (k+1) ≤ s b then (1:ℝ) else 0)) ^ 2
        = s b - s a := by
    intro a b hab hb
    have hsab : s a ≤ s b := grid_mono hs hab hb
    have hpt : ∀ k ∈ range n, (s (k+1) - s k) *
        ((if s (k+1) ≤ s a then (1:ℝ) else 0) - (if s (k+1) ≤ s b then (1:ℝ) else 0)) ^ 2
        = (s (k+1) - s k) * (if s (k+1) ≤ s b then (1:ℝ) else 0)
          - (s (k+1) - s k) * (if s (k+1) ≤ s a then (1:ℝ) else 0) := by
      intro k _
      by_cases h1 : s (k+1) ≤ s a
      · rw [ite_eq_left h1, ite_eq_left (h1.trans hsab)]; ring
      · rw [ite_eq_right h1]
        by_cases h2 : s (k+1) ≤ s b
        · rw [ite_eq_left h2]; ring
        · rw [ite_eq_right h2]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, layer_point hs hb, layer_point hs (hab.trans hb)]
    ring
  rcases le_total i j with hij | hij
  · rw [main i j hij hj, abs_of_nonpos (by linarith [grid_mono hs hij hj])]; ring
  · rw [abs_of_nonneg (by linarith [grid_mono hs hij hi]), ← main j i hij hi]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- The sorted values of a nonnegative `g`, together with `0`, form a grid. -/
theorem exists_grid (g : Ω → ℝ) (hg : ∀ ω, 0 ≤ g ω) :
    ∃ (n : ℕ) (s : ℕ → ℝ), s 0 = 0 ∧ (∀ k < n, s k < s (k+1)) ∧
      ∀ ω, ∃ k ≤ n, g ω = s k := by
  classical
  set T : Finset ℝ := insert 0 (Finset.univ.image g) with hTdef
  have hT : 0 < T.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  have hn : T.card = (T.card - 1) + 1 := by omega
  set n := T.card - 1
  set e := T.orderEmbOfFin hn
  refine ⟨n, fun k => if hk : k < n + 1 then e ⟨k, hk⟩ else 0, ?_, ?_, ?_⟩
  · simp only [dite_eq_left (Nat.succ_pos n)]
    rw [Finset.orderEmbOfFin_zero hn (Nat.succ_pos n)]
    apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    apply Finset.le_min'
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact le_rfl
    · obtain ⟨ω, _, rfl⟩ := Finset.mem_image.1 hy
      exact hg ω
  · intro k hk
    simp only [dite_eq_left (by omega : k < n + 1), dite_eq_left (by omega : k + 1 < n + 1)]
    exact e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
  · intro ω
    have hmem : g ω ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      simp [hTdef]
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i.val, by omega, ?_⟩
    simp only [dite_eq_left i.isLt]
    exact hi.symm

/-- **B2 (mass form of the layer cake).** `Σ_k gap_k · Pr(g ≥ s(k+1)) = E(g − s 0)`;
with `s 0 = 0` this is `E g`. -/
theorem B2_layer_mass {g : Ω → ℝ} {n : ℕ} {s : ℕ → ℝ} (hs : ∀ k < n, s k < s (k+1))
    (hv : ∀ ω, ∃ k ≤ n, g ω = s k) :
    ∑ k ∈ range n, (s (k+1) - s k) * Pr p (thr g (s (k+1))) = ∑ ω, p ω * (g ω - s 0) := by
  unfold Pr thr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  obtain ⟨i, hi, hgi⟩ := hv ω
  rw [hgi, ← layer_point hs hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **B2 (threshold form of the layer cake / coarea).** With `Q(A) = 𝓔(1_A)`,
`Σ_k gap_k · Q(g ≥ s(k+1)) = ½ E|g − g'|`, `g'` the replica of `g` given `H`. -/
theorem B2_layer_cake (hp : ∀ ω, 0 ≤ p ω) {g : Ω → ℝ} {n : ℕ} {s : ℕ → ℝ}
    (hs : ∀ k < n, s k < s (k+1)) (hv : ∀ ω, ∃ k ≤ n, g ω = s k) :
    ∑ k ∈ range n, (s (k+1) - s k) * W p h (thr g (s (k+1)))
      = (1/2) * ∑ ω, ∑ ω', K p h ω ω' * |g ω - g ω'| := by
  have hpt : ∀ ω ω', K p h ω ω' * |g ω - g ω'|
      = ∑ k ∈ range n, (s (k+1) - s k) *
          (K p h ω ω' * (thr g (s (k+1)) ω - thr g (s (k+1)) ω') ^ 2) := by
    intro ω ω'
    obtain ⟨i, hi, hgi⟩ := hv ω
    obtain ⟨j, hj, hgj⟩ := hv ω'
    rw [hgi, hgj, ← layer_pair hs hi hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [thr, hgi, hgj]
    ring
  simp_rw [W_eq_half_K hp, hpt]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### B3: the Cauchy–Schwarz bound `R ≤ √(r(2 − r))`. -/

/-- Cauchy–Schwarz core: for `u ≥ 0`, `S = E u²`, `𝓔 = 𝓔(u)`:
`(½ E|u² − u'²|)² ≤ 𝓔 (2S − 𝓔)`. -/
theorem B3_cauchySchwarz (hp : ∀ ω, 0 ≤ p ω) (u : Ω → ℝ) (hu : ∀ ω, 0 ≤ u ω) :
    ((1/2) * ∑ ω, ∑ ω', K p h ω ω' * |u ω ^ 2 - u ω' ^ 2|) ^ 2
      ≤ W p h u * (2 * ∑ ω, p ω * u ω ^ 2 - W p h u) := by
  set S := ∑ ω, p ω * u ω ^ 2 with hS
  set E := W p h u with hE
  -- the two second moments of the replica pair
  have hminus : ∑ ω, ∑ ω', K p h ω ω' * (u ω - u ω') ^ 2 = 2 * E := heatBath_K hp u
  have hrow : ∑ ω, ∑ ω', K p h ω ω' * u ω ^ 2 = S := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_mul, K_row hp]
  have hcol : ∑ ω, ∑ ω', K p h ω ω' * u ω' ^ 2 = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [← Finset.sum_mul, K_col hp]
  have hplus : ∑ ω, ∑ ω', K p h ω ω' * (u ω + u ω') ^ 2 = 4 * S - 2 * E := by
    have : ∀ ω ω', K p h ω ω' * (u ω + u ω') ^ 2
        = 2 * (K p h ω ω' * u ω ^ 2) + 2 * (K p h ω ω' * u ω' ^ 2)
          - K p h ω ω' * (u ω - u ω') ^ 2 := by intro ω ω'; ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrow, hcol, hminus]; ring
  -- Cauchy–Schwarz over the pair space
  have hcs : (∑ ω, ∑ ω', K p h ω ω' * |u ω ^ 2 - u ω' ^ 2|) ^ 2
      ≤ (∑ ω, ∑ ω', K p h ω ω' * (u ω - u ω') ^ 2) *
        (∑ ω, ∑ ω', K p h ω ω' * (u ω + u ω') ^ 2) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x _; exact mul_nonneg (K_nonneg hp _ _) (sq_nonneg _)
    · intro x _; exact mul_nonneg (K_nonneg hp _ _) (sq_nonneg _)
    · intro x _
      have hfac : |u x.1 ^ 2 - u x.2 ^ 2| = |u x.1 - u x.2| * (u x.1 + u x.2) := by
        rw [show u x.1 ^ 2 - u x.2 ^ 2 = (u x.1 - u x.2) * (u x.1 + u x.2) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hu x.1) (hu x.2))]
      rw [hfac]
      apply le_of_eq
      have : |u x.1 - u x.2| ^ 2 = (u x.1 - u x.2) ^ 2 := sq_abs _
      linear_combination (K p h x.1 x.2 ^ 2 * (u x.1 + u x.2) ^ 2) * this
  rw [hminus, hplus] at hcs
  nlinarith [hcs]

/-- From the ratio form of the threshold hypothesis to the product form. -/
lemma ratio_to_mul (hp : ∀ ω, 0 ≤ p ω) {κ : ℝ} {A : Ω → ℝ} (hA : 0 ≤ Pr p A)
    (hκ : 0 < Pr p A → κ ≤ W p h A / Pr p A) : κ * Pr p A ≤ W p h A := by
  rcases hA.lt_or_eq with hpos | hzero
  · exact (le_div_iff₀ hpos).1 (hκ hpos)
  · rw [← hzero, mul_zero]; exact W_nonneg hp A

/-- **B3 (product form).** If every level set `{u² ≥ a}`, `a > 0`, has
`Q ≥ κ · Pr`, then `(κ S)² ≤ 𝓔 (2S − 𝓔)`. -/
theorem B3_threshold (hp : ∀ ω, 0 ≤ p ω) (u : Ω → ℝ) (hu : ∀ ω, 0 ≤ u ω) {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ a > 0, κ * Pr p (thr (fun ω => u ω ^ 2) a) ≤ W p h (thr (fun ω => u ω ^ 2) a)) :
    (κ * ∑ ω, p ω * u ω ^ 2) ^ 2 ≤ W p h u * (2 * ∑ ω, p ω * u ω ^ 2 - W p h u) := by
  obtain ⟨n, s, hs0, hs, hv⟩ := exists_grid (fun ω => u ω ^ 2) (fun ω => sq_nonneg _)
  have hmass := B2_layer_mass (p := p) hs hv
  have hcake := B2_layer_cake (p := p) (h := h) hp hs hv
  simp only [hs0, sub_zero] at hmass
  have hlow : κ * ∑ ω, p ω * u ω ^ 2
      ≤ (1/2) * ∑ ω, ∑ ω', K p h ω ω' * |u ω ^ 2 - u ω' ^ 2| := by
    rw [← hmass, ← hcake, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    have hgap : 0 ≤ s (k+1) - s k := by linarith [hs k hk]
    have hpos : 0 < s (k+1) := by rw [← hs0]; exact grid_lt hs (Nat.succ_pos k) (by omega)
    calc κ * ((s (k+1) - s k) * Pr p (thr (fun ω => u ω ^ 2) (s (k+1))))
        = (s (k+1) - s k) * (κ * Pr p (thr (fun ω => u ω ^ 2) (s (k+1)))) := by ring
      _ ≤ (s (k+1) - s k) * W p h (thr (fun ω => u ω ^ 2) (s (k+1))) :=
          mul_le_mul_of_nonneg_left (hκ _ hpos) hgap
  have hS0 : 0 ≤ κ * ∑ ω, p ω * u ω ^ 2 :=
    mul_nonneg hκ0 (Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))
  exact (pow_le_pow_left₀ hS0 hlow 2).trans (B3_cauchySchwarz hp u hu)

/-- **B3 (ratio form).** Every lower bound `κ` of the threshold ratios
`Q(A)/Pr(A)` over the level sets `A = {u² ≥ a}` (`a > 0`, `Pr A > 0`) satisfies
`κ ≤ √(r(2 − r))`, `r = 𝓔(u)/E u²`; i.e. the infimum `R ≤ √(r(2−r))`. -/
theorem B3_ratio (hp : ∀ ω, 0 ≤ p ω) (u : Ω → ℝ) (hu : ∀ ω, 0 ≤ u ω)
    (hS : 0 < ∑ ω, p ω * u ω ^ 2) {κ : ℝ}
    (hκ : ∀ a > 0, 0 < Pr p (thr (fun ω => u ω ^ 2) a) →
      κ ≤ W p h (thr (fun ω => u ω ^ 2) a) / Pr p (thr (fun ω => u ω ^ 2) a)) :
    κ ≤ Real.sqrt (W p h u / (∑ ω, p ω * u ω ^ 2) * (2 - W p h u / ∑ ω, p ω * u ω ^ 2)) := by
  rcases lt_or_ge κ 0 with hneg | hκ0
  · exact hneg.le.trans (Real.sqrt_nonneg _)
  have hmul : ∀ a > 0, κ * Pr p (thr (fun ω => u ω ^ 2) a) ≤ W p h (thr (fun ω => u ω ^ 2) a) :=
    fun a ha => ratio_to_mul hp (Pr_thr_nonneg hp _ a) (hκ a ha)
  have key := B3_threshold hp u hu hκ0 hmul
  set S := ∑ ω, p ω * u ω ^ 2
  set E := W p h u
  apply le_trans (le_abs_self κ)
  apply Real.abs_le_sqrt
  have hS2 : 0 < S ^ 2 := by positivity
  have : E / S * (2 - E / S) = E * (2 * S - E) / S ^ 2 := by field_simp
  rw [this, le_div_iff₀ hS2]
  nlinarith [key]

/-- **B3 (attained form).** On a finite space the infimum is attained: if
`E u² > 0` there is a level set `A = {u² ≥ a}`, `a > 0`, `Pr A > 0`, with
`Q(A)/Pr(A) ≤ √(r(2 − r))`. -/
theorem B3_exists (hp : ∀ ω, 0 ≤ p ω) (u : Ω → ℝ) (hu : ∀ ω, 0 ≤ u ω)
    (hS : 0 < ∑ ω, p ω * u ω ^ 2) :
    ∃ a > 0, 0 < Pr p (thr (fun ω => u ω ^ 2) a) ∧
      W p h (thr (fun ω => u ω ^ 2) a) / Pr p (thr (fun ω => u ω ^ 2) a)
        ≤ Real.sqrt (W p h u / (∑ ω, p ω * u ω ^ 2) * (2 - W p h u / ∑ ω, p ω * u ω ^ 2)) := by
  set S := ∑ ω, p ω * u ω ^ 2 with hSdef
  set E := W p h u with hEdef
  set B := Real.sqrt (E / S * (2 - E / S)) with hBdef
  by_contra hc
  push Not at hc
  obtain ⟨n, s, hs0, hs, hv⟩ := exists_grid (fun ω => u ω ^ 2) (fun ω => sq_nonneg _)
  have hmass := B2_layer_mass (p := p) hs hv
  have hcake := B2_layer_cake (p := p) (h := h) hp hs hv
  simp only [hs0, sub_zero] at hmass
  set A : ℕ → Ω → ℝ := fun k => thr (fun ω => u ω ^ 2) (s (k+1)) with hAdef
  have hgap : ∀ k ∈ range n, 0 < s (k+1) - s k := fun k hk => by
    rw [mem_range] at hk; linarith [hs k hk]
  have hlev : ∀ k ∈ range n, 0 < s (k+1) := fun k hk => by
    rw [mem_range] at hk; rw [← hs0]; exact grid_lt hs (Nat.succ_pos k) (by omega)
  -- each layer satisfies B · Pr ≤ Q, strictly when Pr > 0
  have hle : ∀ k ∈ range n, (s (k+1) - s k) * (B * Pr p (A k)) ≤ (s (k+1) - s k) * W p h (A k) := by
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (hgap k hk).le
    rcases (Pr_thr_nonneg hp (fun ω => u ω ^ 2) (s (k+1))).lt_or_eq with hpos | hzero
    · exact ((lt_div_iff₀ hpos).1 (hc _ (hlev k hk) hpos)).le
    · have : Pr p (A k) = 0 := hzero.symm
      rw [this, mul_zero]; exact W_nonneg hp _
  have hexists : ∃ k ∈ range n, 0 < (s (k+1) - s k) * Pr p (A k) := by
    apply Finset.exists_lt_of_sum_lt
    simp only [Finset.sum_const_zero]
    rw [hmass]; exact hS
  obtain ⟨k0, hk0, hk0pos⟩ := hexists
  have hPr0 : 0 < Pr p (A k0) := pos_of_mul_pos_right hk0pos (hgap k0 hk0).le
  have hlt : ∃ k ∈ range n, (s (k+1) - s k) * (B * Pr p (A k)) < (s (k+1) - s k) * W p h (A k) :=
    ⟨k0, hk0, mul_lt_mul_of_pos_left ((lt_div_iff₀ hPr0).1 (hc _ (hlev k0 hk0) hPr0)) (hgap k0 hk0)⟩
  have hstrict := Finset.sum_lt_sum hle hlt
  have hleft : ∑ k ∈ range n, (s (k+1) - s k) * (B * Pr p (A k)) = B * S := by
    rw [hSdef, ← hmass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hleft, hcake] at hstrict
  -- but ½ E|g − g'| ≤ B S by B3_cauchySchwarz
  have hcs := B3_cauchySchwarz (h := h) hp u hu
  rw [← hSdef, ← hEdef] at hcs
  have hBS : (1/2) * ∑ ω, ∑ ω', K p h ω ω' * |u ω ^ 2 - u ω' ^ 2| ≤ B * S := by
    have hBS' : B * S = Real.sqrt (E * (2 * S - E)) := by
      have : E * (2 * S - E) = S ^ 2 * (E / S * (2 - E / S)) := by field_simp
      rw [this, Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS.le, hBdef]; ring
    rw [hBS']
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  linarith

/-! ### B4: the energy floor and the two-collar inequality -/

/-- `η(κ) = 1 − √(1 − κ²)`. -/
noncomputable def etaOf (κ : ℝ) : ℝ := 1 - Real.sqrt (1 - κ ^ 2)

/-- `t(η) = (√(9 − 4η) − 1)/2`, the positive root of `t + t² = 2 − η`. -/
noncomputable def tOf (η : ℝ) : ℝ := (Real.sqrt (9 - 4 * η) - 1) / 2

lemma sq_max_ge_iff (t a : ℝ) (ha : 0 < a) : a ≤ (max t 0) ^ 2 ↔ Real.sqrt a ≤ t := by
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  constructor
  · intro hh
    have h1 : Real.sqrt a ≤ max t 0 := Real.sqrt_le_iff.2 ⟨h0, hh⟩
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 hsa)
  · intro hh
    exact (Real.sqrt_le_iff.1 (hh.trans (le_max_left t 0))).2

omit [Fintype Ω] [DecidableEq ι] in
lemma thr_sq_pos_part (Y : Ω → ℝ) (m a : ℝ) (ha : 0 < a) :
    thr (fun ω => (max (Y ω - m) 0) ^ 2) a = thr Y (m + Real.sqrt a) := by
  funext ω
  unfold thr
  have hiff : a ≤ (max (Y ω - m) 0) ^ 2 ↔ m + Real.sqrt a ≤ Y ω := by
    rw [sq_max_ge_iff _ _ ha]; constructor <;> intro hh <;> linarith
  by_cases hω : m + Real.sqrt a ≤ Y ω
  · rw [ite_eq_left (hiff.2 hω), ite_eq_left hω]
  · rw [ite_eq_right (fun hh => hω (hiff.1 hh)), ite_eq_right hω]

omit [Fintype Ω] [DecidableEq ι] in
lemma thr_sq_neg_part (Y : Ω → ℝ) (m a : ℝ) (ha : 0 < a) :
    thr (fun ω => (max (m - Y ω) 0) ^ 2) a = thrLo Y (m - Real.sqrt a) := by
  funext ω
  unfold thr thrLo
  have hiff : a ≤ (max (m - Y ω) 0) ^ 2 ↔ Y ω ≤ m - Real.sqrt a := by
    rw [sq_max_ge_iff _ _ ha]; constructor <;> intro hh <;> linarith
  by_cases hω : Y ω ≤ m - Real.sqrt a
  · rw [ite_eq_left (hiff.2 hω), ite_eq_left hω]
  · rw [ite_eq_right (fun hh => hω (hiff.1 hh)), ite_eq_right hω]

/-- One side of B4: if every upper threshold `{Y ≥ y}`, `y > m`, has ratio
`≥ κ`, then `𝓔(u⁺) ≥ η(κ) E(u⁺)²`. -/
theorem B4_side (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (m : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hup : ∀ y, m < y → 0 < Pr p (thr Y y) → κ ≤ W p h (thr Y y) / Pr p (thr Y y)) :
    etaOf κ * ∑ ω, p ω * (max (Y ω - m) 0) ^ 2 ≤ W p h (fun ω => max (Y ω - m) 0) := by
  set u : Ω → ℝ := fun ω => max (Y ω - m) 0 with hudef
  have hu : ∀ ω, 0 ≤ u ω := fun ω => le_max_right _ _
  set S := ∑ ω, p ω * u ω ^ 2 with hSdef
  set E := W p h u with hEdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hmul : ∀ a > 0, κ * Pr p (thr (fun ω => u ω ^ 2) a) ≤ W p h (thr (fun ω => u ω ^ 2) a) := by
    intro a ha
    have heq : thr (fun ω => u ω ^ 2) a = thr Y (m + Real.sqrt a) := thr_sq_pos_part Y m a ha
    rw [heq]
    exact ratio_to_mul hp (Pr_thr_nonneg hp Y _) (hup _ (by linarith [Real.sqrt_pos.2 ha]))
  have key := B3_threshold hp u hu hκ.le hmul
  rw [← hSdef, ← hEdef] at key
  have h1 : (S - E) ^ 2 ≤ S ^ 2 * (1 - κ ^ 2) := by nlinarith [key]
  have h2 : S - E ≤ S * Real.sqrt (1 - κ ^ 2) := by
    calc S - E ≤ |S - E| := le_abs_self _
      _ = Real.sqrt ((S - E) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (S ^ 2 * (1 - κ ^ 2)) := Real.sqrt_le_sqrt h1
      _ = S * Real.sqrt (1 - κ ^ 2) := by rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS0]
  unfold etaOf
  nlinarith [h2]

/-- **B4 (energy floor).** If every tail-side threshold — upper sets
`{Y ≥ y}`, `y > m`, and lower sets `{Y ≤ y}`, `y < m` — of positive mass has
ratio `Q(A)/Pr(A) ≥ κ > 0`, then `𝓔(Y) ≥ (1 − √(1 − κ²)) · E(Y − m)²`.
(Valid for every real `m`; the intended instance is a median.) -/
theorem B4_energy_floor (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (m : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hup : ∀ y, m < y → 0 < Pr p (thr Y y) → κ ≤ W p h (thr Y y) / Pr p (thr Y y))
    (hlo : ∀ y, y < m → 0 < Pr p (thrLo Y y) → κ ≤ W p h (thrLo Y y) / Pr p (thrLo Y y)) :
    etaOf κ * ∑ ω, p ω * (Y ω - m) ^ 2 ≤ W p h Y := by
  have hplus := B4_side hp Y m hκ hup
  have hminus := B4_side (h := h) hp (fun ω => -Y ω) (-m) hκ (by
    intro y hy hpos
    have heq : thr (fun ω => -Y ω) y = thrLo Y (-y) := by
      funext ω; simp only [thr, thrLo, le_neg]
    rw [heq] at hpos ⊢
    exact hlo (-y) (by linarith) hpos)
  simp only [neg_sub_neg] at hminus
  have hsplit := B1_sign_split (h := h) hp Y m
  have hpt : ∀ ω, p ω * (Y ω - m) ^ 2
      = p ω * (max (Y ω - m) 0) ^ 2 + p ω * (max (m - Y ω) 0) ^ 2 := by
    intro ω
    rcases le_total 0 (Y ω - m) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  rw [Finset.sum_congr rfl fun ω _ => hpt ω, Finset.sum_add_distrib, mul_add]
  linarith

/-- `Y_j = E[F | c_j]`. -/
noncomputable def Yc (p : Ω → ℝ) (c : ℕ → Ω → ι) (F : Ω → ℝ) (j : ℕ) : Ω → ℝ :=
  fun ω => condMean p (c j) F (c j ω)

/-- `v_j = E Y_j²`. -/
noncomputable def vc (p : Ω → ℝ) (c : ℕ → Ω → ι) (F : Ω → ℝ) (j : ℕ) : ℝ :=
  ∑ ω, p ω * Yc p c F j ω ^ 2

/-- Tower property: for `d` coarser than `c`, `E[E[F|c] | d] = E[F | d]`. -/
theorem tower {c d : Ω → ι} (hp : ∀ ω, 0 ≤ p ω) (hcd : Refines c d) (F : Ω → ℝ) (ω : Ω) :
    condMean p d (fun ω => condMean p c F (c ω)) (d ω) = condMean p d F (d ω) := by
  have hg : CellMeasurable c (fun ω' => if d ω' = d ω then (1:ℝ) else 0) := by
    intro a b hab; simp only [hcd a b hab]
  have horth := sum_condMean_mul hp F hg
  show (∑ ω', if d ω' = d ω then p ω' * condMean p c F (c ω') else 0) / cellMass p d (d ω)
      = (∑ ω', if d ω' = d ω then p ω' * F ω' else 0) / cellMass p d (d ω)
  congr 1
  have e1 : ∀ ω', (if d ω' = d ω then p ω' * condMean p c F (c ω') else 0)
      = p ω' * condMean p c F (c ω') * (if d ω' = d ω then (1:ℝ) else 0) := by
    intro ω'; split_ifs <;> ring
  have e2 : ∀ ω', (if d ω' = d ω then p ω' * F ω' else 0)
      = p ω' * F ω' * (if d ω' = d ω then (1:ℝ) else 0) := by
    intro ω'; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun ω' _ => e1 ω', Finset.sum_congr rfl fun ω' _ => e2 ω', horth]

omit [Fintype Ω] [DecidableEq ι] in
lemma refines_chain (c : ℕ → Ω → ι) (hchain : ∀ j, Refines (c j) (c (j+1))) (j d : ℕ) :
    Refines (c j) (c (j + d)) := by
  induction d with
  | zero => intro a b hab; exact hab
  | succ d ih => intro a b hab; exact hchain (j + d) a b (ih a b hab)

/-- Pythagoras along the chain: for `j ≤ k`, `v_j = E Var(Y_j | c_k) + v_k`. -/
theorem chain_pythagoras (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    vc p c F j = W p (c k) (Yc p c F j) + vc p c F k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hr := refines_chain c hchain j d
  have htow : ∀ ω, condMean p (c (j + d)) (Yc p c F j) (c (j + d) ω) = Yc p c F (j + d) ω :=
    fun ω => tower hp hr F ω
  have hzero : CellMeasurable (c (j + d)) (fun _ => (0:ℝ)) := fun _ _ _ => rfl
  have hpy := sum_sq_sub_eq hp (Yc p c F j) hzero
  simp only [sub_zero, htow] at hpy
  exact hpy

/-- `E Y_j = E F`. -/
theorem chain_mean (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι) (F : Ω → ℝ) (j : ℕ) :
    ∑ ω, p ω * Yc p c F j ω = ∑ ω, p ω * F ω := by
  have hone : CellMeasurable (c j) (fun _ => (1:ℝ)) := fun _ _ _ => rfl
  have := sum_condMean_mul hp F hone
  simpa [Yc] using this

/-- **A4 along the chain (the collar-move chain).** For frozen data `C`
finer than `H = c_{j+2}` and any good event `G`:
`W_g = E[1_G (Y_j − E_{p·1_G}[Y_j|C])²] ≤ E Var(Y_j | C) ≤ E Var(Y_j | c_{j+2}) = v_j − v_{j+2}`. -/
theorem A4_collar {κ' : Type*} [DecidableEq κ'] (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) (j : ℕ) {C : Ω → κ'}
    (hC : Refines C (c (j+2))) (G : Ω → Prop) [DecidablePred G] :
    W (fun ω => if G ω then p ω else 0) C (Yc p c F j) ≤ W p C (Yc p c F j) ∧
    W p C (Yc p c F j) ≤ vc p c F j - vc p c F (j+2) := by
  obtain ⟨h1, h2⟩ := A4_chain hp G hC (Yc p c F j)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [chain_pythagoras hp c hchain F (Nat.le_add_right j 2)]
  ring

lemma etaOf_pos {κ : ℝ} (hκ : 0 < κ) : 0 < etaOf κ := by
  unfold etaOf
  have : Real.sqrt (1 - κ ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  linarith

lemma etaOf_le_one (κ : ℝ) : etaOf κ ≤ 1 := by
  unfold etaOf; linarith [Real.sqrt_nonneg (1 - κ ^ 2)]

lemma tOf_bounds {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    (Real.sqrt 5 - 1) / 2 ≤ tOf η ∧ tOf η < 1 := by
  unfold tOf
  constructor
  · have : Real.sqrt 5 ≤ Real.sqrt (9 - 4 * η) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · have : Real.sqrt (9 - 4 * η) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith

lemma tOf_pos {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : 0 < tOf η := by
  have h5 : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [(tOf_bounds h0 h1).1]

lemma tOf_add_sq {η : ℝ} (h1 : η ≤ 1) : tOf η + tOf η ^ 2 = 2 - η := by
  unfold tOf
  have hr : Real.sqrt (9 - 4 * η) ^ 2 = 9 - 4 * η := Real.sq_sqrt (by linarith)
  linear_combination (1/4) * hr

/-- **B4 (the two-collar inequality, pluggable form).** A chain of successively
coarser frozen data `c₀, c₁, …` (`c_{j+1}` factors through `c_j`), `F` centred,
`Y_j = E[F|c_j]`, `v_j = E Y_j²`.  If at every `j` every tail-side threshold of
`Y_j` (about `m j`) has ratio `≥ κ > 0` with respect to `H = c_{j+2}`, then, with
`η = 1 − √(1 − κ²) ∈ (0,1]` and `t = (√(9 − 4η) − 1)/2 ∈ [(√5−1)/2, 1)`:
`v_{j+1} ≤ v_j`, `v_{j+2} = v_j − E Var(Y_j | c_{j+2})`, `E Var(Y_j | c_{j+2}) ≥ η v_j`,
`v_{j+1} + v_{j+2} ≤ (t + t²) v_j`, and `0 ≤ v_0` — exactly the hypotheses
of `CollarReduction.finite_two_collar_geometric`. -/
theorem B4_two_collar (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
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
  have hη0 := etaOf_pos hκ
  have hη1 := etaOf_le_one κ
  have hmono : ∀ j, vc p c F (j+1) ≤ vc p c F j := by
    intro j
    rw [chain_pythagoras hp c hchain F (Nat.le_succ j)]
    linarith [W_nonneg (c := c (j+1)) hp (Yc p c F j)]
  have htwo : ∀ j, vc p c F (j+2) = vc p c F j - W p (c (j+2)) (Yc p c F j) := by
    intro j
    rw [chain_pythagoras hp c hchain F (Nat.le_add_right j 2)]
    ring
  have hfloor : ∀ j, etaOf κ * vc p c F j ≤ W p (c (j+2)) (Yc p c F j) := by
    intro j
    have hE := B4_energy_floor (h := c (j+2)) hp (Yc p c F j) (m j) hκ (hup j) (hlo j)
    have hcent : ∑ ω, p ω * Yc p c F j ω = 0 := by rw [chain_mean hp c F j, hF]
    have hexp : ∑ ω, p ω * (Yc p c F j ω - m j) ^ 2
        = vc p c F j - 2 * m j * ∑ ω, p ω * Yc p c F j ω + m j ^ 2 * ∑ ω, p ω := by
      unfold vc
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring
    have hp1 : 0 ≤ ∑ ω, p ω := Finset.sum_nonneg fun ω _ => hp ω
    rw [hexp, hcent] at hE
    have : etaOf κ * vc p c F j ≤ etaOf κ * (vc p c F j - 2 * m j * 0 + m j ^ 2 * ∑ ω, p ω) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (m j)]) hη0.le
    linarith
  refine ⟨⟨hη0, hη1⟩, tOf_bounds hη0 hη1, hmono, htwo, hfloor, ?_, ?_⟩
  · intro j
    rw [tOf_add_sq hη1]
    have := hmono j
    have := htwo j
    have := hfloor j
    nlinarith
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)

/-- **B4, plugged into `finite_two_collar_geometric`.** Under the hypotheses of
`B4_two_collar`, for every window `N`, `v_N ≤ t^N · (v_0 / t)`. -/
theorem B4_geometric (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) (hF : ∑ ω, p ω * F ω = 0)
    (m : ℕ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hup : ∀ j y, m j < y → 0 < Pr p (thr (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thr (Yc p c F j) y) / Pr p (thr (Yc p c F j) y))
    (hlo : ∀ j y, y < m j → 0 < Pr p (thrLo (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thrLo (Yc p c F j) y) / Pr p (thrLo (Yc p c F j) y)) (N : ℕ) :
    vc p c F N ≤ tOf (etaOf κ) ^ N * (vc p c F 0 / tOf (etaOf κ)) := by
  obtain ⟨⟨hη0, hη1⟩, ⟨_, ht1⟩, hmono, _, _, hpair, h0⟩ :=
    B4_two_collar hp c hchain F hF m hκ hup hlo
  exact CollarReduction.finite_two_collar_geometric (vc p c F) N (tOf_pos hη0 hη1) ht1.le h0
    (fun j _ => hmono j) (fun j _ => hpair j)

/-- `m` is a median of `Y` under the weights `p`. -/
def IsMedian (p : Ω → ℝ) (Y : Ω → ℝ) (m : ℝ) : Prop :=
  (∑ ω, p ω) / 2 ≤ Pr p (thr Y m) ∧ (∑ ω, p ω) / 2 ≤ Pr p (thrLo Y m)

/-- **B4, median-centred statement** (the median-centred form).  The median hypothesis
is recorded for fidelity; `B4_geometric` shows it is not needed. -/
theorem B4_geometric_median (hp : ∀ ω, 0 ≤ p ω) (c : ℕ → Ω → ι)
    (hchain : ∀ j, Refines (c j) (c (j+1))) (F : Ω → ℝ) (hF : ∑ ω, p ω * F ω = 0)
    (m : ℕ → ℝ) (_hmed : ∀ j, IsMedian p (Yc p c F j) (m j)) {κ : ℝ} (hκ : 0 < κ)
    (hup : ∀ j y, m j < y → 0 < Pr p (thr (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thr (Yc p c F j) y) / Pr p (thr (Yc p c F j) y))
    (hlo : ∀ j y, y < m j → 0 < Pr p (thrLo (Yc p c F j) y) →
      κ ≤ W p (c (j+2)) (thrLo (Yc p c F j) y) / Pr p (thrLo (Yc p c F j) y)) (N : ℕ) :
    vc p c F N ≤ tOf (etaOf κ) ^ N * (vc p c F 0 / tOf (etaOf κ)) :=
  B4_geometric hp c hchain F hF m hκ hup hlo N

/-- **Threshold lemma (a), the `√(ε(2−ε))` branch, finite form.** If the loss
`𝓔(Y) ≤ ε · E(Y − m)²` with `ε ≤ 1` and `E(Y − m)² > 0`, some tail-side
threshold of positive mass — an upper set `{Y ≥ y}`, `y > m`, or a lower set
`{Y ≤ y}`, `y < m` — has `Q(A)/Pr(A) ≤ √(ε(2 − ε))`. (B1 + B0 + B3.) -/
theorem threshold_exists (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → ℝ) (m : ℝ) {ε : ℝ}
    (hε1 : ε ≤ 1) (hpos : 0 < ∑ ω, p ω * (Y ω - m) ^ 2)
    (hloss : W p h Y ≤ ε * ∑ ω, p ω * (Y ω - m) ^ 2) :
    (∃ y, m < y ∧ 0 < Pr p (thr Y y) ∧
        W p h (thr Y y) / Pr p (thr Y y) ≤ Real.sqrt (ε * (2 - ε))) ∨
    (∃ y, y < m ∧ 0 < Pr p (thrLo Y y) ∧
        W p h (thrLo Y y) / Pr p (thrLo Y y) ≤ Real.sqrt (ε * (2 - ε))) := by
  set up : Ω → ℝ := fun ω => max (Y ω - m) 0 with hupdef
  set um : Ω → ℝ := fun ω => max (m - Y ω) 0 with humdef
  have hpt : ∀ ω, p ω * (Y ω - m) ^ 2 = p ω * up ω ^ 2 + p ω * um ω ^ 2 := by
    intro ω
    simp only [hupdef, humdef]
    rcases le_total 0 (Y ω - m) with h1 | h1
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  have hsum : ∑ ω, p ω * (Y ω - m) ^ 2 = ∑ ω, p ω * up ω ^ 2 + ∑ ω, p ω * um ω ^ 2 := by
    rw [Finset.sum_congr rfl fun ω _ => hpt ω, Finset.sum_add_distrib]
  have hsplit : W p h up + W p h um ≤ W p h Y := B1_sign_split hp Y m
  have hSp : 0 ≤ ∑ ω, p ω * up ω ^ 2 := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hSm : 0 ≤ ∑ ω, p ω * um ω ^ 2 := Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hmono : ∀ {r : ℝ}, 0 ≤ r → r ≤ ε →
      Real.sqrt (r * (2 - r)) ≤ Real.sqrt (ε * (2 - ε)) := by
    intro r hr0 hr
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (by linarith : (0:ℝ) ≤ 2 - ε - r)]
  rcases B0_mediant (ε := ε) (W_nonneg (c := h) hp up) (W_nonneg (c := h) hp um) hSp hSm (by rw [← hsum]; exact hpos)
      (by rw [← hsum]; linarith) with ⟨hS, hr⟩ | ⟨hS, hr⟩
  · left
    obtain ⟨a, ha, hPr, hrat⟩ := B3_exists (h := h) hp up (fun ω => le_max_right _ _) hS
    have heq : thr (fun ω => up ω ^ 2) a = thr Y (m + Real.sqrt a) := thr_sq_pos_part Y m a ha
    rw [heq] at hPr hrat
    refine ⟨m + Real.sqrt a, by linarith [Real.sqrt_pos.2 ha], hPr, hrat.trans (hmono ?_ hr)⟩
    exact div_nonneg (W_nonneg hp up) hS.le
  · right
    obtain ⟨a, ha, hPr, hrat⟩ := B3_exists (h := h) hp um (fun ω => le_max_right _ _) hS
    have heq : thr (fun ω => um ω ^ 2) a = thrLo Y (m - Real.sqrt a) := thr_sq_neg_part Y m a ha
    rw [heq] at hPr hrat
    refine ⟨m - Real.sqrt a, by linarith [Real.sqrt_pos.2 ha], hPr, hrat.trans (hmono ?_ hr)⟩
    exact div_nonneg (W_nonneg hp um) hS.le

end targetB

end FiniteThreshold

#print axioms FiniteThreshold.A1_W_isLeast
#print axioms FiniteThreshold.A1_expansion
#print axioms FiniteThreshold.A2_heatBath
#print axioms FiniteThreshold.A3_coupling_le
#print axioms FiniteThreshold.A4_chain
#print axioms FiniteThreshold.A4_collar
#print axioms FiniteThreshold.Q_eq
#print axioms FiniteThreshold.B0_mediant
#print axioms FiniteThreshold.B1_sign_split
#print axioms FiniteThreshold.exists_grid
#print axioms FiniteThreshold.B2_layer_mass
#print axioms FiniteThreshold.B2_layer_cake
#print axioms FiniteThreshold.B3_cauchySchwarz
#print axioms FiniteThreshold.B3_threshold
#print axioms FiniteThreshold.B3_ratio
#print axioms FiniteThreshold.B3_exists
#print axioms FiniteThreshold.B4_energy_floor
#print axioms FiniteThreshold.chain_pythagoras
#print axioms FiniteThreshold.B4_two_collar
#print axioms FiniteThreshold.B4_geometric
#print axioms FiniteThreshold.B4_geometric_median
#print axioms FiniteThreshold.threshold_exists
