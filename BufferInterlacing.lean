module
public import Mathlib

@[expose] public section

/-!
# BufferInterlacing — a rank-one boundary subtraction keeps a witness to the second mode

Abstract Hilbert-space statements. Subtracting from a self-adjoint `A` the rank-one operator
built from `A u` (normalized by `d = ⟪u, A u⟫`) annihilates `u`, but leaves a nonzero vector
orthogonal to `u` whose Rayleigh quotient is still at least the second eigenvalue `s`. Hence
every uniform upper bound for the normalized quadratic form, tested on a set dense in the
orthogonal complement of `u`, is at least `s / d`.
-/

namespace CollarReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One linear constraint leaves a vector in the span of two orthonormal
eigenvectors whose Rayleigh quotient is at least the smaller eigenvalue. -/
theorem two_mode_rayleigh_witness (A : H →L[ℝ] H) (v₀ v₁ z : H)
    (h₀ : ‖v₀‖ = 1) (h₁ : ‖v₁‖ = 1) (horth : inner ℝ v₀ v₁ = 0)
    {s : ℝ} (hs : s ≤ 1) (hA₀ : A v₀ = v₀) (hA₁ : A v₁ = s • v₁) :
    ∃ x : H, x ≠ 0 ∧ inner ℝ z x = 0 ∧ s * ‖x‖^2 ≤ inner ℝ x (A x) := by
  by_cases hz : inner ℝ z v₀ = 0
  · exact ⟨v₀, fun h => by simp [h] at h₀, hz, by simpa [hA₀, real_inner_self_eq_norm_sq, h₀]⟩
  let a := inner ℝ z v₁
  let b := -inner ℝ z v₀
  let x := a • v₀ + b • v₁
  have h10 : inner ℝ v₁ v₀ = 0 := (real_inner_comm v₀ v₁).trans horth
  have h₀x : inner ℝ x v₀ = a := by simp [x, inner_add_left, real_inner_smul_left, h₀, h10]
  have h₁x : inner ℝ x v₁ = b := by simp [x, inner_add_left, real_inner_smul_left, horth, h₁]
  have hnorm : ‖x‖^2 = a^2+b^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 3; change a • v₀ + b • v₁
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₀x, h₁x]
    ring
  refine ⟨x, ?_, ?_, ?_⟩
  · intro h
    simp [h, b, hz] at h₁x
  · simp [x, a, b, inner_add_right, real_inner_smul_right, mul_comm]
  · have hAx : A x = a • v₀ + b • (s • v₁) := by simp [x, hA₀, hA₁]
    rw [hAx, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h₀x, h₁x, hnorm]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg a)]

/-- Fixed-buffer rank-one interlacing. The centered witness is orthogonal
to the boundary vector u. The final comparison uses the explicit upper
bound d ≤ 1 on its Rayleigh quotient. -/
theorem fixed_buffer_interlacing [CompleteSpace H] (A : H →L[ℝ] H) (hA : IsSelfAdjoint A)
    (v₀ v₁ u : H) (h₀ : ‖v₀‖ = 1) (h₁ : ‖v₁‖ = 1) (hu : ‖u‖ = 1)
    (horth : inner ℝ v₀ v₁ = 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hA₀ : A v₀ = v₀) (hA₁ : A v₁ = s • v₁)
    (hd : 0 < inner ℝ u (A u)) (hd1 : inner ℝ u (A u) ≤ 1) :
    let d := inner ℝ u (A u)
    let S := A - d⁻¹ • InnerProductSpace.rankOne ℝ (A u) (A u)
    S u = 0 ∧ (∃ y : H, y ≠ 0 ∧ inner ℝ u y = 0 ∧ s * ‖y‖^2 ≤ inner ℝ y (S y)) ∧
      s / d ≤ ‖S‖ / d ∧ s ≤ s / d := by
  intro d S
  have hdu : inner ℝ (A u) u = d := real_inner_comm u (A u)
  have hu0 : S u = 0 := by
    simp [S, InnerProductSpace.rankOne_apply, hdu, smul_smul, ne_of_gt hd, d]
  obtain ⟨x, hx, hxz, hr⟩ := two_mode_rayleigh_witness A v₀ v₁ (A u) h₀ h₁ horth hs1 hA₀ hA₁
  let a := inner ℝ u x
  let y := x - a • u
  have hsx : S x = A x := by simp [S, InnerProductSpace.rankOne_apply, hxz]
  have hsy : S y = A x := by simp [y, hu0, hsx]
  have hax : inner ℝ u (A x) = 0 := (hA.isSymmetric u x).symm.trans hxz
  have hcy : inner ℝ y (S y) = inner ℝ x (A x) := by
    rw [hsy]; simp [y, inner_sub_left, real_inner_smul_left, hax]
  have hyu : inner ℝ u y = 0 := by
    simp [y, a, inner_sub_right, real_inner_smul_right, hu]
  have hxy : ‖y‖^2 ≤ ‖x‖^2 := by
    have hxu : inner ℝ x u = a := real_inner_comm u x
    simp only [y, norm_sub_sq_real, real_inner_smul_right, hxu, norm_smul, Real.norm_eq_abs,
      hu, mul_one, sq_abs]
    nlinarith [sq_nonneg a]
  have hy : y ≠ 0 := by
    intro h
    have he : x = a • u := sub_eq_zero.mp h
    rw [he, real_inner_smul_right, hdu] at hxz
    have ha := (mul_eq_zero.mp hxz).resolve_right (ne_of_gt hd)
    exact hx (by simpa [ha] using he)
  have bound : s * ‖y‖^2 ≤ inner ℝ y (S y) :=
    (mul_le_mul_of_nonneg_left hxy hs0).trans (hr.trans_eq hcy.symm)
  have hn : s ≤ ‖S‖ := by
    have hcs := real_inner_le_norm y (S y)
    have hh := mul_le_mul_of_nonneg_left (S.le_opNorm y) (norm_nonneg y)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hy))
    calc
      s * ‖y‖^2 ≤ inner ℝ y (S y) := bound
      _ ≤ ‖y‖ * ‖S y‖ := hcs
      _ ≤ ‖y‖ * (‖S‖ * ‖y‖) := hh
      _ = ‖S‖ * ‖y‖^2 := by ring
  exact ⟨hu0, ⟨y, hy, hyu, bound⟩, div_le_div_of_nonneg_right hn hd.le,
    (le_div_iff₀ hd).2 (by simpa using mul_le_mul_of_nonneg_left hd1 hs0)⟩

/-- A Rayleigh witness gives the same normalized lower bound for every
uniform quadratic estimate on marks whose closure covers the centered
subspace. The estimate can therefore be tested on marks dense there. -/
theorem dense_buffer_ratio_floor (S : H →L[ℝ] H) (u : H) {s d : ℝ} (hd : 0 < d)
    (witness : ∃ y : H, y ≠ 0 ∧ inner ℝ u y = 0 ∧ s * ‖y‖^2 ≤ inner ℝ y (S y))
    (D : Set H) (hD : ∀ y : H, inner ℝ u y = 0 → y ∈ closure D)
    {C : ℝ} (hC : ∀ x ∈ D, inner ℝ x (S x) ≤ C * d * ‖x‖^2) :
    s / d ≤ C := by
  obtain ⟨y, hy, huy, hlow⟩ := witness
  have hclosed : IsClosed {x : H | inner ℝ x (S x) ≤ C*d*‖x‖^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hupp := closure_minimal hC hclosed (hD y huy)
  apply (div_le_iff₀ hd).2
  exact le_of_mul_le_mul_right (hlow.trans hupp) (sq_pos_of_pos (norm_pos_iff.mpr hy))

#print axioms dense_buffer_ratio_floor
#print axioms two_mode_rayleigh_witness
#print axioms fixed_buffer_interlacing

end CollarReduction
