# Yang–Mills mass gap: a Lean-checked reduction to collar decay, and the open estimate

Author: Stephanie Alexander

**This repository does not prove the Yang–Mills mass gap.** It contains three things.

1. **A reduction, proved in Lean 4 with Mathlib.** For a bounded self-adjoint transfer operator,
   uniform decay of predictor variances across time collars, tested on trial observables with
   dense linear span, gives an operator-norm bound `‖T‖ < 1`, hence a spectral gap for that transfer. The reduction is
   abstract. It is written for the stopped blocked law of the HumanizeYM v3 manuscript (§2), but
   no Lean declaration here constructs that law.
2. **The missing estimate, stated exactly.** We call it Estimate E (§5). It is our formulation
   (first drafted by Astra (OpenAI ChatGPT, GPT-6 Astra Pro); §11), not a statement of the manuscript. **E is
   open.** §6 collects the tools we have toward it, and §7 lists what is proved around it, what is
   open, and where each known route stands.
3. **A first test, at one fixed instance, of the one-collar form of E on the actual block kernel** (§8), for one block
   step as β → 0. It is not
   decided. Every order below β^20 is proved to vanish (written proofs, §8). Orders through β^21 have no generic or
   minimizing-predictor part, and for the
   plaquette's reflected copy the β^20 coefficient lies in `[0, 10^(−63,219)]`. β^22 is the first order no centre
   twist excludes, and whether it is nonzero is open.

**Who this is for.** Those working toward a mass gap for lattice Yang–Mills theory: readers of the construction
of the HumanizeYM manuscript (§2), for whose law the reduction is written, and the authors of the parallel work of
§7. They get a criterion checked by the Lean kernel (collar decay implies `‖T‖ < 1` for the transfer, §3) and a
gapped model (§9) in which one natural, stronger form of its hypothesis, the all-reading two-collar form (§5),
fails: a gap does not imply that form.

Every item below carries one of seven labels. §8 uses its own short labels, defined at its start.

| Label | Meaning |
|---|---|
| **proved in Lean** | Checked by the Lean kernel in this repository. Hypotheses are exactly those of the Lean statement. |
| **written proof** | A proof on paper, not formalized. Who drafted it is stated (§11). No human has refereed it. |
| **written proof (A)** | A written proof drafted by Astra (§11) and re-derived by us step by step, except the steps named. |
| **written argument** | A written proof that we have not re-derived step by step; what was checked is stated where it appears. Who drafted it is stated (§11). |
| **computed** | An exact or numerical computation, not a proof of an asymptotic statement. |
| **model** | An exact result in a solvable comparison model, not in the manuscript's law. |
| **open** | Not established. |

## 1. Files

| File | Content |
|---|---|
| `CollarReduction.lean` | The reduction: statements 1–8 below, the dense-set step through which statements 1–3, 5, 7 and 8 are proved and the two log-convex lemmas (§3), and four auxiliary lemmas (§10). |
| `BufferInterlacing.lean` | Two lemmas, proved but not compared (§10): a rank-one boundary subtraction keeps a witness to the second mode. |
| `TwoCollarCounterexample.lean` | Statements 9–13: a gapped model in which the uniform two-collar inequality fails. |
| `FiniteThreshold.lean` | The collar-move chain and the two-collar inequality on finite probability spaces (§6), three standard conditional-variance facts and three classical lemmas. All proved, none compared (§6.1(e), §6.2(b), §10). |
| `Challenge.lean` | The thirteen compared statements, with `sorry` as proof. Imports Mathlib only. |
| `Solution.lean` | The same thirteen statements, proved by transfer from `CollarReduction.lean` and `TwoCollarCounterexample.lean`. |
| `comparator.json`, `formalization.yaml` | Machine-readable list of the compared statements; project metadata (schema v0.4). |
| `BUILD.txt` | Toolchain, build commands and results, axiom audit, statement-identity check, file hashes. |

## 2. The construction this is about

The reduction is written for the lattice construction of four-dimensional Yang–Mills theory in
the manuscript **HumanizeYM v3**, in the repository
[hairer/humanise-yang-mills](https://github.com/hairer/humanise-yang-mills), directory
`manuscript/HumanizeYM_v3`, pinned at commit `27b188bd677010487ccdb76e62cb8c9aa09434fe`. That
project, a collaborative effort in Martin Hairer's repository, writes a human-readable account of
OpenAI's Lean construction of four-dimensional Yang–Mills theory (repository
`yang-mills-group/OpenAI-YM-20261028`), which the Yang–Mills group has assessed. The construction,
and the manuscript's account of its stopped blocked law, are theirs. We cite the manuscript and do not reproduce
its text. Chapter references below are to the pinned commit.

The objects used here are:

- the **stopped blocked law** at the coarse coupling, which keeps the path action, activities and
  large-field polymers, in finite volume Λ at blocking depth k (its block kernel: chapter 4, blocking);
- its **bounded trial observables** at trial levels h (chapter 13, bounded approximations);
- one **collar**, a time slab of fixed physical width Δ.

Nothing here suggests that the manuscript or the construction proves a mass gap. The Yang–Mills
group's assessment of the OpenAI construction (10 November 2026; github.com/yang-mills-group/YM,
`docs/assessment-1.pdf`, pp. 1 and 3) states that it 'does not prove
that the infinite-volume limit is unique or that there is a mass gap', and that 'the construction
provides no evidence for or against a mass gap'. Our reduction to a gap (§4) assumes, in addition,
that the limit state is a single phase. That is not proved here.

## 3. The reduction (proved in Lean)

Statements 1–8, and the dense-set step and log-convex lemmas described below the table, were drafted in Lean by Astra and compiled
again independently here (§11).

Common setting of statements 1–3, 5, 7 and 8 (statements 4 and 6 are their scalar ingredients;
their dense-set and log-convex ingredients are described below the table): `T` is a bounded self-adjoint operator on a real or complex Hilbert space `H`
(the transfer for one time step Δ (one collar), on the subspace orthogonal to the vacuum). `W` is
a set of trial words whose **linear span is dense**. Along a filter `l` of trial levels `i`, real
numbers `b w i n` converge to the even correlations `Re ⟪w, T^(2n) w⟫`.

| # | Lean name | Statement (informal; the Lean statement is authoritative) |
|---|---|---|
| 1 | `norm_le_of_cofinal_trial_word_moments` | If, for each word, trial moment sequences that are nonnegative, log-convex and eventually bounded by `C q^(2n)` occur frequently along `l`, then `‖T‖ ≤ q`. `C` and the cutoff may depend on the trial. |
| 2 | `norm_le_of_cofinal_shell_losses` | Squared predictor norms that contract by `q²` at every collar, compared with the trial moment at the full separation, give, for `0 < q < 1` (with nonnegative log-convex trial moments, as in 1), `‖T‖ ≤ q`, so `‖T‖ < 1`. |
| 3 | `norm_le_of_cofinal_finite_shell_losses` | Finite windows, for `0 < q < 1`: at separation `2n`, only the first `n` collar losses are needed, each at least a fraction `1 − q²` of the incoming squared norm, with one bound on the initial squared norm per word, serving every window, and `b w i n ≤ ‖M_n‖²`. Conclusion `‖T‖ ≤ q`, so `‖T‖ < 1`. |
| 4 | `finite_restarted_budget_geometric` | If `B ≥ 0` and `∑_{j<k≤N} v_k ≤ B v_j` for all `j ≤ N`, then `v_N ≤ (1+B)(B/(1+B))^N v_0`. |
| 5 | `norm_le_of_cofinal_restarted_budgets` | A common restarted budget `B > 0` on finite trial windows gives `‖T‖ ≤ √(B/(1+B)) < 1`. Each word has one bound `A` on the initial squared norm `‖M_0‖²` that serves every window; for each `n`, windows of length `n` on which the budget holds and `b w i n ≤ ‖M_n‖²` (the endpoint squared norm bounds the trial moment) occur frequently along `l`. |
| 6 | `finite_two_collar_geometric` | If `v_0 ≥ 0`, `v` is nonincreasing on a window, and `v_{j+1} + v_{j+2} ≤ (t + t²) v_j` with `0 < t ≤ 1`, then `v_N ≤ t^N v_0 / t`. |
| 7 | `norm_le_of_cofinal_two_collar_budgets` | A common two-collar constant `0 < t < 1` on finite trial windows, on which the squared predictor norms are nonincreasing, gives `‖T‖ ≤ √t`, so `‖T‖ < 1`. As in 5, each word has one bound `A` on `‖M_0‖²` that serves every window, and on the windows `b w i n ≤ ‖M_n‖²`; for each `n`, such windows occur frequently along `l`. |
| 8 | `norm_le_of_cofinal_full_future_budgets` | Future-only predictors at the full separation: if the moment is at most `C √v_{2n}` and a restarted budget holds through `2n`, then `‖T‖ ≤ √(B/(1+B)) < 1`. Each word has one bound `A` on `v_0` and one coefficient `C`, and both serve every window; for each `n`, such windows occur frequently along `l`, as in 5. |

**One initial bound per word (statements 3, 5, 7 and 8).** The bound on the initial size, and in
statement 8 the coefficient `C`, depend only on the word, not on the window length `n` or the trial
level. If they could grow with `n`, every hypothesis would hold for `T = I`, whose moments
`⟪w, T^(2n) w⟫ = ‖w‖²` do not decay, and the conclusion would be false.

**The dense-set step (proved in Lean, not compared).** `CollarReduction.lean` also proves
`dense_even_moment_gap`: if `q > 0` and every `x` in a dense set has `‖⟪x, T^(2n) x⟫‖ ≤ C_x q^(2n)`
for all `n`, with `C_x ≥ 0`, then `‖T‖ ≤ q`; the prefactor `C_x` may depend on `x`. It also proves
`dense_even_autocorrelation_gap`, the same with one-sided bounds on `Re ⟪x, T^(2n) x⟫`. Statements
1–3, 5, 7 and 8 are proved through this step. It is not among the compared statements: after
translation, it is the spectral step of Proposition 2.1 (decay of correlations on a dense class
implies a gap) of Bhattacharjee, Bhattacharya, Lockwood, Romanov, Sessford and Singha Roy, *The SU(2)
Yang–Mills Mass Gap Δ > 0 from a Single Finite-Volume Bound* (Preprints.org, doi
10.20944/preprints202611.1282, v3, unrefereed). That paper reports that I. J. Sessford's separate
Lean development proves this passage ('one direction of Proposition 2.1'). In that development
(repository `Agience/entroptics-mass-gap`), the counterpart we found is
`OpenAIBridgeGap.gap_of_cluster`: a dense span, and a decay bound with a constant for each pair of
vectors, give a gap. Its continuous-time form, `gap_of_cluster_time`, is item 4.49 of its statement
map. We read the statements only; the two formalizations are not compared at signature level.

**Statement 1 contains this step.** Take constant trial sequences, `b w i n = Re ⟪w, T^(2n) w⟫`.
They are nonnegative and log-convex automatically, so statement 1's hypotheses reduce to an
eventual bound `‖Tⁿ w‖² ≤ C_w q^(2n)` for each `w` in a set with dense linear span, and it gives the
step (for a dense span, with eventual bounds). That special case is, after the same translation,
the direction of Proposition 2.1 above, and a diagonal-only form of `gap_of_cluster`. What
statement 1 adds is the passage through trial sequences: they need only converge to the even
correlations along `l` and succeed frequently, and their eventual bounds are sharpened by
log-convexity (`logConvex_geometric_bound`, below). Statements 2, 3, 5, 7 and 8 contain the step in the same way, for
`q < 1`, when the predictor norms or budgets are taken geometric. Beyond statement 1's trial sequences,
what they add are their collar-decay hypotheses.

**The log-convex lemmas (proved in Lean, not compared).** `CollarReduction.lean` also proves
`logConvex_geometric_bound`: a nonnegative log-convex sequence with an eventual bound `C qⁿ`
satisfies `b n ≤ b 0 · qⁿ` for every `n`; statement 1 is proved through it. It also proves
`logConvex_geometric_limit`: this sharp bound passes to pointwise limits, with constants and cutoffs
that may vary along the family. They are elementary facts about log-convex sequences and are not
compared (§10).

**What the Lean statements do not contain.** No σ-algebras, no stopped law, no lattice, no limit.
The predictors enter as arbitrary sequences of vectors `M : ℕ → E i` in seminormed groups, or as
sequences of reals. Each statement needs **one** rate (`q`, `t` or `B`) common to all words and
trial levels. The prefactors may depend on the word.

**What the reduction needs from the construction.** Statement 1 needs only decay **relative to
the word's original variance, with a word-dependent prefactor**. Estimate E (§5) implies it
(§4); the converse is not claimed.

## 4. From E to a gap (written argument; not formalized, not refereed)

Suppose E holds with constant η. Write `q = √(1 − η)`. A bounded reflected copy `G` of a trial
at separation `2nΔ` is measurable with respect to the exterior `G_{2n−d}`, for a fixed integer
margin `d`, once the period and separation are large. The tower property and Cauchy–Schwarz then
give `|E[F Ḡ]| ≤ ‖F‖₂ ‖G‖₂ q^(2n−d)`. Microscopic reflection positivity gives nonnegative
log-convex reflected moments. Fixed-time approximation of the physical words by trials, and the
dense span in the excited Hilbert space, then feed statement 1 (or 3). The conclusion is

  `‖e^{−ΔH}‖ ≤ √(1 − η)` on the vacuum-orthogonal sector, so the mass is at least `−log(1 − η)/(2Δ)`.

This step is a written argument in two parts. Neither part is formalized or refereed.

- **From E to the trial-moment bound.** Astra drafted this part together with
  the statement of E in §5. We re-ran its accompanying scripts but have not re-derived it step by
  step.
- **The passage to the manuscript's limit.** That uniform clustering at rate `m` gives a gap of at
  least `m` is an earlier written proof drafted in a Claude session.

Its premises are:

- the limit state is a single phase (not proved here);
- the ordered limits: ultraviolet limit before the extracted infinite-volume limit, with the
  trial level held fixed;
- fixed-time approximation of the physical words by the bounded trials;
- reflection positivity of the approximating laws.

## 5. Estimate E (open)

**Setting.** Take the stopped blocked law of the manuscript (§2) in volume Λ at depth k, and a
spanning family of words. Each word is a centred positive-time observable. Represent it at a trial
level by a bounded trial on its finite union of stopped stencils, centred under the actual positive
unmarked marginal. Call this trial `F`. Let `G_j` be the σ-algebra of the stopped variables at
times at least `t₀ + jΔ`. These are **future-only** exteriors, decreasing in `j`; one collar is one
slab of width Δ. Set `M_j = E[F | G_j]`.

**Estimate E.** There is `η ∈ (0, 1)`, **common to the words of the spanning family and to their
cofinal successful trial levels**, such that

  `E Var(M_j | G_{j+1}) ≥ η E|M_j|²`,  equivalently  `E|M_{j+1}|² ≤ (1 − η) E|M_j|²`.

**Scope of the quantifiers.**

- **Per word.** It is required for each word of one spanning family, with one η for the family.
- **Margin.** A fixed initial or terminal margin, depending on the word and the trial level, is
  allowed.
- **Finitely many collars.** It suffices for the collars that fit between the marks and clear the
  periodic seam, on the appropriate cutoff and volume tails for each separation.
- **Stronger versions suffice.** A version uniform on all such finite boxes implies E.
- **Future-only.** With two-sided exteriors it is a different requirement, and in one gapped model
  a strictly harder one. In the two-dimensional SU(3) heat-kernel gauge cylinder, a gapped model, the two two-sided squared
  predictor norms of a unit central score can sum to more than the sharp future-only allowance
  `s² + s⁴` (`s = e^{−σA}`), so a two-sided collar test can fail there (written proof (A)).

**What E is not.** A stronger, **all-reading** form asks for one `t ∈ (0, 1)`, independent of
Λ, k, the window, j and the reading F, with `v_{j+1} + v_{j+2} ≤ (t + t²) v_j`, where
`v_j = E[E[F | G_j]²]`. **A spectral gap does not imply this form.** In a gapped three-mode Gaussian
model it fails for one linear reading (§9: the coefficient plateau, and the projection formula at noise level
d = 0, are proved in Lean; the identification of Gaussian conditional expectation with this projection, a standard
fact, is not formalized). The bounded reading
sgn F has the same plateau shape (observed by Astra; written proof in our
review, not formalized). For the manuscript's stopped law, the
all-reading form is neither proved nor shown false. The model does not refute E as stated above
(per word, on a chosen spanning family, with a margin), nor the restarted-budget hypothesis of
statement 5. The weaker relative-decay target that statement 1 consumes holds in the model.

**A caution on budgets.** A restarted budget demanded uniformly over the time period and over
arbitrarily long windows is false even for a perfectly observed gapped chain (written proof (A),
not formalized). Take the period to infinity first, or restrict the windows.

## 6. Tools toward E

**Scope.** These are tools toward E in the form of §5: one η for one spanning family of words, per word, with a
margin, on future-only exteriors. A uniform `κ` floor (§6.1) or `W_g/v_j` floor (§6.2) on the words of the
spanning family gives their two-collar loss, the input of statements 6–7 (E with collar width 2Δ). Neither floor
is necessary (§6.1 Scope, §6.2(c)). `J` (§6.1(c)) is equivalent to the two-collar loss up to a square root, so a
`J` floor restates that loss. Required uniformly over **all** readings, each of these floors implies the
all-reading two-collar form of §5, and so fails for the plateau reading in the model of §9 ("What E is not", §5).
That failure does not bear on E per word. In the same model the natural word `O₀` meets the per-word form
(computed). The calibrations of §6.4 and the deep-depth obstruction of §6.5 are for the bare anisotropic SU(3)
Wilson law, **not** for the manuscript's block kernel. The heat-bath result in §6.2(e) is on that kernel.

**Notation.** `Y = M_j = E[F | G_j]` and `v_j = E Y²`. `H = G_{j+2}`, two collars further out. The
relative two-collar loss is `ε = (v_j − v_{j+2})/v_j = E Var(Y | H)/v_j`. A **median-tail threshold**
is an event `A = {±(Y − m) ≥ z}` with `z > 0` and `m` a median of `Y`. Its predictability is
measured by `p_A = Pr(A | H)` and the ratio `E[p_A(1 − p_A)]/Pr A`.

### 6.1 A level-set (Cheeger-type) form of the two-collar loss

- **(a) Smallness forces a near-predictable threshold** (written proof, drafted in a Claude
  session working blind, §11). Some median-tail
  threshold satisfies `E[p_A(1 − p_A)]/Pr A ≤ min{(2/√3)√ε, √(ε(2 − ε))}`. The `√(ε(2 − ε))` branch is
  classical ((e)); the `2/√3` branch is not in the sources cited there.
  - The constant `2/√3` is optimal (written proof (A)). Its sharpness is shown by an explicit family:
    `α = 2 + h⁴`, `Y = S·X·e^{hU}`, `H = σ(X, S·1{X ≥ 2})`, with
    `ε_h = 1 − 2^{−h⁴} tanh h / h` and `κ_h = coth(αh) − 1/(αh)`.
  - A written proof shows that no threshold beats `κ_h` for `0 < h ≤ 1/200`, which is enough
    for asymptotic sharpness. Larger `h` were checked only numerically.
- **(b) The converse** (written proof, drafted in the same Claude session; the sharpness of `3/4` is written proof
  (A), from the family in (a)). If every such ratio is at least `κ`, then
  `v_{j+2} ≤ (1 − η) v_j` with `η = max{3κ²/4, 1 − √(1 − κ²)}`. The `1 − √(1 − κ²)` branch is classical
  ((e)). The constant `3/4` is asymptotically sharp.
- **(c) An averaged form** (written proof (A)). Let `φ(y) = y|y|` and let `Y′` be an independent
  copy of `Y` given `H`. Then `J = E|φ(Y) − φ(Y′)|/(2v_j)` satisfies `ε/2 ≤ J ≤ (2/√3)√ε`. So `J`
  is equivalent to the loss up to a square root. A bound on `J` restates the loss; it is not
  progress on it.
- **(d) Proved in Lean, on finite probability spaces; not compared.** In `FiniteThreshold.lean`
  (`B4_two_collar`, `B4_geometric`; table in §6.2): the
  two-collar inequality with `t = (√(9 − 4η) − 1)/2 ∈ [(√5 − 1)/2, 1)`, and geometric decay through
  statement 6. Also proved there, as the classical
  argument of (e) (§10): the energy floor with `η = 1 − √(1 − κ²)`, for any centring `m`
  (`B4_energy_floor`, through which `B4_two_collar` and `B4_geometric` are proved); its ratio form (`B3_ratio`); and the
  `√(ε(2 − ε))` branch of (a) (`threshold_exists`). The other steps of (e)'s nested-predictor
  argument, namely the energy floor's instance for each predictor, the total-variance identity and
  `v_{j+1} ≤ v_j`, are proved there too and not compared (§10).

  Not formalized: the constant `2/√3` and its optimality, the `3/4`, `J`, the continuous case,
  and the application to the stopped law.
- **(e) The classical argument behind (d), and what is added to it.** The bound behind (d) is the
  classical level-set (Cheeger) argument with its sharp constant, written here for one reversible
  kernel on a finite space. Its three lemmas are therefore proved but not compared (§10).
  `B4_two_collar` and `B4_geometric` are what is added; they too are proved and not compared.
  - **The kernel.** The same-cell redraw, which draws a new point from `p` restricted to the current
    cell of `H`, is a reversible Markov kernel with stationary measure `p`. Lean uses its edge weight
    `K(ω, ω′) = p(ω) p(ω′)/p(cell)`: symmetric (`K_symm`), with marginals `p` (`K_row`, `K_col`). Its
    Dirichlet form is `W(f) = E Var(f | H) = ½ Σ_{ω,ω′} K(ω, ω′)(f(ω) − f(ω′))²` (`W_eq_half_K`). For
    an event `A`, `W(1_A)/Pr A = E[p_A(1 − p_A)]/Pr A` (`Q_eq`) is that kernel's conductance ratio,
    written `Q(A, Aᶜ)/π(A)` by Levin and Peres (their `π` is our `p`).
  - **The argument.** For `u ≥ 0` let `r = W(u)/Σ p u²`. The layer cake (coarea) over the level sets
    `{u² ≥ a}` (`B2_layer_cake`), then Cauchy–Schwarz with
    `Σ_{ω,ω′} K(ω, ω′)(u(ω) + u(ω′))² = 4 Σ p u² − 2 W(u)` (`B3_cauchySchwarz`), shows that every lower
    bound `κ` on the ratios of those level sets satisfies `κ ≤ √(r(2 − r))` (`B3_ratio`). This is the
    inequality `Φ*² ≤ R(2 − R)` in the proof of Levin and Peres, Theorem 13.10 (p. 185; their `Φ*` and
    `R` are our `κ` and `r`); the last step of the proof of Chung's Theorem 2.3,
    `λ ≥ 1 − √(1 − α²)`, with `α` the minimum over the test function's level sets; and Chen and
    Wang's (2.4), in the proof of their Theorem 1.1, on a general probability space. Their sharp bound
    (1.12), `λ₁ ≥ M(1 − √(1 − k′²/M²))`, with `k′` the conductance over sets of mass at most `1/2` and
    `M` a bound on the jump rate (`M = 1` here), they credit to Chung for finite graphs. Splitting
    `Y − m` into its positive and negative parts (`B1_sign_split`; Chung, p. 26; Chen and Wang,
    p. 8) and applying the bound to each part gives the energy floor `η Σ p (Y − m)² ≤ W(Y)`, with
    `η = 1 − √(1 − κ²)` (`B4_energy_floor`). Its contrapositive form, `threshold_exists`, also takes
    the mediant (`B0_mediant`; Chung, p. 26). Cheeger proved the original inequality for manifolds;
    Lawler and Sokal extended it to general reversible kernels, with a constant that is not sharp.
  - **The centring.** Chung (p. 26) and Chen and Wang (p. 8) centre at a median, and Levin and Peres
    centre by sign; either way each tail-side threshold then has mass at most `1/2`. Here the ratio is
    normalized by `Pr A` alone, so any centring `m` works. That is also classical: Lawler and Sokal,
    Theorem 3.1 (constant `κ²/2`), and, with the sharp constant, Chen and Wang, Theorem 1.1.
  - **What is added: nested conditional predictors (`B4_two_collar`, `B4_geometric`; proved, not compared).** Take `Y = M_j = E[F | G_j]`
    and `H = G_{j+2}`. Along the refining chain the predictors are orthogonal projections, so
    `W(M_j) = E Var(M_j | G_{j+2}) = v_j − v_{j+2}` (`chain_pythagoras`; proved, not compared, §10).
    With `F` centred, `Σ p (Y − m)² ≥ v_j` for every `m`. So the classical energy floor becomes the
    two-collar contraction `v_{j+2} ≤ (1 − η) v_j` (with the total-variance identity; both proved, not
    compared, §10). Together with `v_{j+1} ≤ v_j` (likewise) it gives
    `v_{j+1} + v_{j+2} ≤ (2 − η) v_j = (t + t²) v_j`, with `t = (√(9 − 4η) − 1)/2 < 1`: `B4_two_collar`.
    With `v_{j+1} ≤ v_j` and `0 ≤ v_0` these are the hypotheses of statement 6, which the reduction consumes (statements 6–7); `B4_geometric`
    is the resulting geometric decay. We did not find this step in the sources cited here. The
    finite-space formalization is also this entry's; the pinned Mathlib has no Cheeger inequality.
  - **Sources.** J. Cheeger, "A lower bound for the smallest eigenvalue of the Laplacian", in
    *Problems in Analysis* (R. C. Gunning, ed.), Princeton Univ. Press, 1970, pp. 195–199,
    doi:10.1515/9781400869312-013 (the origin; we cite its argument through Lawler and Sokal's account,
    p. 577). F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conf. Ser. Math. 92, Amer. Math.
    Soc., 1997, ch. 2, doi:10.1090/cbms/092 (Theorem 2.3, numbered and paged as in the revised chapter
    on the author's website). M.-F. Chen and F.-Y. Wang, "Cheeger's inequalities for general symmetric
    forms and existence criteria for spectral gap", *Ann. Probab.* 28 (2000) 235–257,
    doi:10.1214/aop/1019160118 (equation and page numbers of arXiv:math/9804150v1). D. A. Levin and
    Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., Amer. Math. Soc., 2017, doi:10.1090/mbk/107.
    G. F. Lawler and A. D. Sokal, "Bounds on the L² spectrum for Markov chains and Markov processes: a
    generalization of Cheeger's inequality", *Trans. Amer. Math. Soc.* 309 (1988) 557–580,
    doi:10.1090/S0002-9947-1988-0930082-9.
- **Scope.** A uniform floor `κ` is sufficient for the two-collar inequality, not necessary. It is
  strictly stronger: one example has a 91.8% two-collar loss with `κ = 0`.
  - An operator-norm (Cheeger) bound on `L²₀(σ(Y))` would need conductance over all events of
    `σ(Y)`, not only thresholds.
  - Three forms fail: the per-step form; the form "for every F", which is degenerate; and, in the gapped
    two-dimensional control, a uniform `κ` for thresholds of `±Y` taken about 0 instead of about a median. The
    median-centred floor of (b) is met in that control, through its Doeblin floor, which there also bounds the
    contraction directly.

### 6.2 The collar-move reduction

Let `G` be the manuscript's good-field event and `C ⊇ H` the frozen data. Define
`W_g = inf_b E[1_G (Y − b)²]`, the infimum over `C`-measurable `b`.

- **(a) The heat bath is near-optimal** (written proof (A)).
  - **The move.** A whole-collar heat bath on good histories redraws the free incoming links
    from their conditional law given `C` and `G`, then the interior descendants and the shared
    tags. It keeps the exterior likelihood and leaves bad histories unchanged.
  - **What it does.** It displaces the predictor by exactly `2W_g`. No law-preserving good-only
    move with the same frozen data, and no coupling of same-law draws, displaces it by more than
    `4W_g`.
  - **The chain.** `W_g ≤ E Var(Y | C) ≤ E Var(Y | H) = v_j − v_{j+2}`. Hence a uniform floor
    `W_g ≥ c·v_j` with `c > 0` gives `v_{j+2} ≤ (1 − c) v_j`.
- **(b) Proved in Lean, on finite probability spaces; not compared.** The chain is `A4_collar` below. The minimiser,
  the exact `2W` and the `4W` bound are standard facts about conditional variance; they are proved in
  `FiniteThreshold.lean` and not compared (§10). The continuous heat bath, and the heat bath for
  the manuscript's law, are not formalized; they rest on the written proof of (a).
- **(c) The floor is not necessary** (model, written proof (A)).
  - The model: a fair two-state chain with eigenvalue `r`, and an exterior tag `W = A_j E_j`
    with `Pr(E = −1) = δ`.
  - The loss fraction stays `1 − r⁴`, while `W_g ≤ 4δ(1 − δ) v_j → 0`. So freezing a nearly
    redundant record can defeat every fixed-collar move although the chain has a gap.
  - Tags of this kind must be integrated out, not frozen.
- **(d) The overlap test** (written proof (A)).
  - For every incoming `Z` centred on good fibres, `W_g ≥ |E[1_G Y Z]|² / E[1_G Z²]` (Cauchy–Schwarz).
  - **Open:** a relative overlap bound, uniform in volume and depth, between reachable
    predictors and incoming gauge-invariant curvature fluctuations.
- **(e) The heat bath on the manuscript's actual kernel, at strong coupling** (written proof (A);
  not formalized).
  - **Setting.** One block step of the chapter-4 kernel over a fine Wilson law at coupling `β`,
    with output coupling `γ = bβ`. The far-future outputs are conditioned. `D_B` is the finite,
    volume-independent dependency count of the block likelihood terms.
  - **The gap.** The conditional heat bath on the fine links, seeds and collar outputs has
    spectral gap `δ_HB ≥ 1 − 18β − D_B γ`, whenever this is positive. It covers the real frame
    and branch rules. It is uniform in volume, in the future window and in the conditioned
    exterior, at fixed block geometry. It is not uniform in the cutoff or the depth.
  - **What the gap gives.** Let `M_A` be the word's predictor given the outputs from the collar
    onward, `M_D` the same with the collar removed, and `v_A`, `v_D` their squared norms. Let
    `ℒ_C` be the heat-bath generator on the collar outputs. The dissipation
    `⟨M_A, (I − e^{−τℒ_C}) M_A⟩` lies between `(1 − e^{−τδ_HB})(v_A − v_D)` and `v_A − v_D`.
  - **Consequence.** In this regime the word-restricted collar heat-bath bound
    `⟨M_A, (I − e^{−τℒ_C}) M_A⟩ ≥ η v_A` is equivalent to one-collar E for that word, up to the
    factor `1 − e^{−τδ_HB}`. In general that bound is
    sufficient for one-collar E for the word and equals it as `τ → ∞`; it is a word-restricted relative of the floor in
    (a). The remaining
    step is therefore the whole content of E for that collar.
  - **Size of the regime.** It needs `β(18 + bD_B) < 1`, which is nonzero and explicit but very
    small: about `β ≲ 10⁻¹¹/b` for block parameter `L = 3` and averaging order `j = 1`. It is a strong-coupling
    base case, not E's regime.

**The finite-space theorems in Lean (proved in `FiniteThreshold.lean`, not compared).** All are on a finite type `Ω` with nonnegative,
unnormalised weights `p`, conditioning on the fibres of maps ("frozen data"). `W p c Y = E Var(Y | c)`.
`A4_collar` contains two standard facts as special cases: with `C = c_j` it gives `v_{j+2} ≤ v_j`, and
with `C = c_{j+2}` the inequality half of the total-variance identity. What it adds is frozen data `C`
finer than `c_{j+2}` and the good event `G`.
The three standard facts of (b), the minimiser, the exact `2W` and the `4W` bound, are proved there
and not compared (§10).

| Lean name | Statement (informal; the Lean statement is authoritative) |
|---|---|
| `FiniteThreshold.A4_collar` | On a refining chain `c_j`, with `Y_j = E[F | c_j]` and `v_j = E Y_j²`: for frozen data `C` finer than `c_{j+2}` and any event `G`, `W(p·1_G, C, Y_j) ≤ W(p, C, Y_j) ≤ v_j − v_{j+2}`. |
| `FiniteThreshold.B4_two_collar` | On a refining chain `c_j` with centred `F`: if at every `j` each tail-side threshold of `Y_j` about `m_j` of positive mass has ratio `W p c_{j+2} (1_A) / Pr p A ≥ κ > 0`, then, with `η = 1 − √(1 − κ²)` and `t = (√(9 − 4η) − 1)/2`: `0 < η ≤ 1`, `(√5 − 1)/2 ≤ t < 1`, and `v_{j+1} + v_{j+2} ≤ (t + t²) v_j` for every `j`. Its steps, `v_{j+1} ≤ v_j`, `v_{j+2} = v_j − E Var(Y_j | c_{j+2})` and `η v_j ≤ E Var(Y_j | c_{j+2})`, are among its conclusions (§10). |
| `FiniteThreshold.B4_geometric` | Under the same hypotheses, `v_N ≤ t^N · (v_0 / t)` for every `N`. |

### 6.3 A nonabelian witness (written proof (A); the orientation average re-derived by hand)

- **The witness.** Take holonomies `A`, `B` of two edge-disjoint loops at a common basepoint, and
  `t(A, B) = ⅓ tr(ABA⁻¹B⁻¹)`. Its average over relative orientation is
  `∫ t(A, hBh⁻¹) dh = 1 − (8 − χ₈(A))(8 − χ₈(B))/72`, where `χ₈(U) = |tr U|² − 1` is the SU(3)
  adjoint character. Let `Φ` be `t` minus this average.
- **Its properties.**
  - `Φ ≡ 0` for U(1).
  - `Φ` lies in `8 ⊗ 8`.
  - `Φ(A, A) = (8 − χ₈(A))²/72 > 0` for noncentral `A`.
- **Under one-step central output noise** (each edge used once; all links outputs of one block
  step with a common `γ`): `E[Φ(V_A, V_B) | P] = c₈^{ℓ_A + ℓ_B} Φ(P_A, P_B)`. Here `c₈ ∈ (0, 1)` is
  the adjoint coefficient of the one-link weight, and `ℓ_A`, `ℓ_B` are the loop lengths.
- **Conditional blocker.** If relative orientation is conditionally Haar at fixed conjugacy
  classes, `Φ` has zero overlap with every predictor that depends only on the classes.
- **Role.** An incoming witness `Z` for the overlap test of §6.2(d) that vanishes for U(1).

### 6.4 Calibration of the overlap criterion (bare anisotropic SU(3) Wilson law; not the manuscript's kernel)

Write `V` for the predictor Gram matrix, `S` for the witness Gram matrix and `B` for the cross
matrix. The **overlap criterion** is `B* S† B ⪰ c V`.

- **(a) Zero spatial coupling, `β_s = 0`** (written proof (A)). Take open or infinite time. In
  temporal gauge the spatial links are then independent Haar-stationary reversible chains. Put
  `a = c₈(β_t)⁸`.
  - The criterion holds on the span of `Re Φ` and `Im Φ`, and on the full eight-dimensional
    adjoint-pair block, with `c = 1 − a⁴ = 1 − c₈(β_t)³²`, uniformly in volume **and** depth.
  - `Re Φ` and `Im Φ` have exactly zero overlap with `χ₈(A)χ₈(B)`, which decays at the same rate.
- **(b) One plaquette biases orientation** (written proof (A)). Work on rank-one classes, with
  `k = 4 sin²(θ/2)` and `s = βk/3`.
  - `Var(Re Φ) ≥ e^{−s}k⁴/1620` for all `s ≥ 0`.
  - The covariance with the mixed plaquette is negative for `0 ≤ s < 8/45`.
  - The factor `k⁴` allows no constant that is uniform down to the flat field.
  - Not re-derived in a separate review: the bound `c ≥ e^{−24β_t}` (checked by hand once, for the fixed eight-edge
    geometry), persistence on an open set, and positivity in the isotropic case.
- **(c) Small spatial coupling, `β_s > 0`** (written proof (A)). The setting is the bare
  stationary slice transfer with a future-only exterior; one collar is one bare step.
  - With `d = 1 − a⁴`, the eight witnesses satisfy `B* S† B ⪰ (d a^{2J}/8) V` for `0 ≤ j ≤ J`,
    uniformly in volume through any prescribed depth `J`.
  - It is **not** uniform in depth.
  - Not verified: the fixed-volume all-depth argument.
  - Parallel work: the successor preprint's Thm 25.6 (§7) treats the same operator but a
    different quantity, the transfer gap rather than the witness overlap.

### 6.5 Obstructions to fixed or translated local witnesses

- **Fixed lists** (written proof (A); its spectral
  step was checked by hand once, not in a separate review).
  - If the upper spectral edge of a source carries no atom, any fixed finite list of witnesses
    loses overlap with depth, while the loss stays at least `1 − s⁴`.
  - One placed pair of witnesses has rank at most 2, so it cannot meet the criterion on the
    eight-dimensional block.
- **Momentum** (written proof (A)).
  - Under joint translation covariance, the best constant over all translates is the minimum,
    over spatial momentum `p`, of the fibre constants.
  - **One matched score.** Take a score at momentum `p` with spectral measure `μ` of `T ≥ 0`,
    moments `h_n = ∫ λⁿ dμ`, top value `s` and top atom `w = μ({s})`. Its worst-depth overlap is
    exactly `inf_j (h_j − h_{j+4})² / ((1 − h₄) h_{2j}) = w(1 − s⁴)²/(1 − h₄)`.
  - Not verified: the fibre claim for the actual stopped-law Gram matrices.
- **Translates can still fail** (model; written proof (A)).
  - The model is a gapped Gaussian model with the local squares `X_x² − 1` and their
    translates. There `h_n(p) = L^{−d} Σ_k [r(k) r(p − k)]ⁿ`, with a unique top at `p = 0`, and
    also at `p = (2π/3, 0, 0)` when `6 | L`. So `w = L^{−d}`.
  - The overlap is then at most `L^{−d} → 0` as the box grows, while the true loss stays at
    least `1 − e^{−8mΔ}`.
  - Translations resolve total momentum, not relative momentum.
  - Whether the Wilson block behaves this way is **open**.
- **Deep depth at small spatial coupling, bare Wilson law** (written proof (A)).
  - On a fixed torus, as `β_s = τ ↓ 0`, the eight fixed witnesses capture only `O_L(τ²)` of
    `χ₈(A)χ₈(B)` at large depth.
  - This is a joint depth and coupling non-uniformity, not a disproof at fixed `β_s > 0`.
  - Not verified: the `O_L(τ)` projection step, and the fixed-volume repair.

## 7. What is proved, what is open, and where each route stands

**E is open.** No route's gap-sufficient step is proved at weak coupling along the continuum
tuning. Every sufficient condition below implies the gap, as a sufficient condition must; that is
a property of sufficiency, not a measure of difficulty. Partial results at weak coupling are listed
separately, and none of them is a gap criterion.

| Route | Its open step | Strong coupling | Weak coupling along the tuning | Label |
|---|---|---|---|---|
| **E on the stopped law** (§5) | E for a spanning family on the manuscript's stopped law | On the manuscript's stopped law: **not decided** at the one instance tested, for one block step (§8). There, orders through β^21 have no generic or minimizing-predictor part, the β^20 coefficient of the reflected copy lies in `[0, 10^(−63,219)]`, and β^22 is open. On the actual kernel, for one block step at very small coupling, a conditional heat-bath gap makes one-collar E for a word equivalent to a word-restricted heat-bath bound (§6.2(e)). For the bare anisotropic SU(3) Wilson law with full slice observation: a volume-uniform temporal contraction of every gauge-invariant slice predictor for `s·m ≤ 1/300`, `m = ⌈10(1 + b)⌉` (`s`, `b` the spatial and temporal couplings). Three of its steps are not checked: the per-neighbour constant 135/12, the step to the m-step contraction 3/4, and the passage to continuous time for SU(3) | **open** | written proof (A) for the heat-bath gap and for the bare-law contraction; E itself open |
| **Collar move / overlap** (§6.2–§6.5) | A relative overlap bound between reachable predictors and incoming gauge-invariant curvature fluctuations | Bare anisotropic Wilson law at zero spatial coupling: the overlap criterion holds on the full eight-dimensional adjoint-pair block. Small spatial coupling: it holds uniformly in volume through any fixed depth, **not** uniformly in depth | **open**; only an absolute (not relative) fluctuation floor is known | written proof (A) |
| **Boundary influence (one-cube criterion)** | Total W₁ influence of the one-cell shell at most `(1 − ε)` times the number of cells of the box, on boxes of fixed physical size, uniformly along the tuning | Holds: `R_B < 0.494` for box size `n ≥ 64` when both couplings are at most `0.0963`. Not uniform across the whole anisotropic strong-coupling wedge at one box size | Fails at every **fixed** box size as the coupling grows; **undecided** at fixed physical size along the tuning. The one-cell free gauge field gives exactly 64/7 (a one-cell value only) | written proof (A); sufficient, not established for Wilson |
| **Seam / time-doubling test** (from Bhattacharjee et al.'s successor preprint) | Attenuation at fixed physical thickness | A written influence bound gives both scores at least sech(12βnα^{T/2−1}), n = 3L³, for α = (9/√6) β e^{3β} < 1. This exceeds 0.9 for large T (above 0.9998 at β = 0.1574, T = 960, L = 24T). By the same written argument, both scores at least 0.9 suffice for the preprint's seam threshold (Thm 24.19, Rem. 24.20). The boundary-interpolation and influence-propagation steps are not checked. | **open**; a written clock-and-shift transformation fails along the weak-coupling tuning (not checked) | written proof (A); its influence bound and clock-and-shift failure are not re-derived by us |

**Partial results at weak coupling (written proofs (A), not formalized; none is a gap
criterion).**

- A cutoff-independent spatial colour-alignment floor on one slice of the SU(3) Wilson measure,
  at bare inverse coupling of order log T. For SU(3) it rests on the plaquette-deficit bound Thm 24.10
  with Rem. 24.11 of the successor preprint (a remark there).
- Temporal decorrelation of the zero-momentum slab action of SU(3) Wilson theory at weak coupling,
  for almost every small coupling shift. Its mean-action input is a further written bound of
  Astra's, which for SU(3) rests on the same remark.
- The exact colour-corner decomposition of the four long sides of a magnetic plaquette carried
  across a time collar (weight exactly 1/729), and what one block of the manuscript's chapter 4
  does to the surviving signal.

**Parallel work.**

- Bhattacharjee, Bhattacharya, Lockwood and Romanov, *One Cube Estimate Implies the Yang–Mills Mass
  Gap*, Hexagon preprint hexagon:2610.00341 (v1 18 October 2026; v7 6 November 2026). They give a
  one-cube influence criterion that implies a gap in every nontrivial continuum limit. The paper is
  unrefereed and claims no continuum gap: it states that the estimate along the whole tuning remains
  open.
- Our boundary-influence criterion was derived independently and coincides with theirs in
  substance. We note theirs as parallel work.
- Their paper also contains:
  - a strong-coupling verification (Cor. 74);
  - a free-gauge-field calibration (Prop. 187);
  - a failure at fixed cube size at weak coupling (Thm 79).
- The successor preprint, by Bhattacharjee, Bhattacharya, Lockwood, Romanov, Sessford and Singha
  Roy (Preprints.org, doi 10.20944/preprints202611.1282, v3, 26 November 2026; unrefereed),
  contains:
  - the seam test of the table (Thm 24.19, Rem. 24.20);
  - a reduction of a box influence criterion to clustering by the same mechanism as ours, in
    greater generality (Prop. 13.7, Thm 6.3, Thm B). It attributes to I. J. Sessford's Lean
    development an ungauged variant: a lattice gap of order 1/n, by a different argument;
  - a strong-coupling verification of the influence criterion for SU(3), stronger than ours
    (Thm C(i), Thm 13.11);
  - the fixed-size failure (Prop. H.24, Thm 9.16);
  - the plaquette-deficit bound (Thm 24.10 with Rem. 24.11) on which the first two partial results
    rest for SU(3);
  - a volume-uniform strong-coupling transfer gap at small spatial coupling for every compact
    connected group (Thm 25.6). Its architecture is that of the bare-law contraction in the
    table's first row. If that contraction's three unchecked steps hold, it covers Thm 25.6's SU(3)
    region with room to spare (a factor 10⁶ to 10⁹, with a larger rate); the converse does not hold.
    Against a different written bound of ours, `12 tanh(3β_s/4) e^{3β_t/2} < 1`, neither region
    contains the other.
  - its own Lean formalization (github.com/anaxia-research/4Y-M, at commit `47372808` of 25 November
    2026; MIT, Lean 4.33). We read its README and statement list only. Its README states that it
    formalizes the paper's finite, algebraic and numerical parts. By name and description, its
    statement list overlaps none of our 13 compared statements and has no Lean entry for Thm 25.6.
- The successor's abstract states a conditional SU(2) theorem: a gap in every Wightman continuum
  limit in which the thermal pressure of one box of fixed physical size stays below an explicit
  constant.
- I. J. Sessford, *The Mass Gap of SU(N) Gauge Theory Seen by an Observer of Fixed Physical
  Resolution*, v0.4.3 (16 November 2026; Zenodo 10.5281/zenodo.24296197, concept DOI 10.5281/zenodo.22652660; code
  `Agience/entroptics-mass-gap`, Lean 4.31, Apache-2.0; unrefereed). We read its README and statement
  map only and built nothing. It claims, in Lean:
  - a volume-uniform SU(3) strong-coupling box and transfer gap (`BoxGapHS.boxLocalGap15_su3_hs`, for
    `0 ≤ β ≤ 19/100` in its convention `β = β_W/2`; `BoxLatticeGap.transferGap_of_boxLocalGap`). Ranges are not
    compared with ours until the normalization is matched;
  - the reduction from a one-cube box hypothesis at fixed physical size to a gap
    (`OneCubeBridge.gapAt_of_cube`). It is the formal counterpart of the reduction step of the
    table's boundary-influence criterion, which we hold only as a written proof. Its hypotheses are not compared
    with ours. Its statement map lists the box hypothesis as open, in Lean, at every β > 0 (it lists
    `cubeCond_zero` at β = 0).
- L. Eriksson, *The Eriksson Programme* (`lluiseriksson/THE-ERIKSSON-PROGRAMME`, AGPL-3.0, and standalone
  `ym-*` repositories, mostly MIT; its papers are posted on AIRR, unrefereed). We read its README and December
  frontier dossier at commit `b65b2cb5` (4 December 2026) and built nothing. Its core states, in Lean, strong-coupling area laws
  (volume-uniform in its flagship) and clustering for SU(N) Wilson theory on finite lattices. Its standalone
  repositories state W₁-Dobrushin mass-gap bounds at strong coupling, above the Douglas–Kazakov value 1/π², for
  SU(N) Wilson and heat-kernel actions on the D₄ root lattice, certified by interval arithmetic and in part in
  Lean, and weak-coupling Balaban renormalization-group bounds over one or a few steps. Its README states that no
  continuum limit is proved and that the intermediate-coupling window remains open. Its couplings are not
  compared with ours: the D₄ results are on another lattice.

OpenAI's Lean construction (§2), assessed by the Yang–Mills group, is the construction the
manuscript humanises. The group's assessment states that it does not prove a mass gap.

## 8. Stage 1 on the actual kernel (one block step, β → 0): not decided

**The question.** At one fixed instance of the manuscript's chapter-4 block kernel, at the pinned
commit (block parameter L = 3; averaging order j = 1, so that the block-average weight is the j-fold convolution of the
uniform weight on a box of radius (L − 1)/2 and the frame box has radius R = (j + 3)L = 12; buffered geometry with the
minimal buffer of this family, T_A = 9; one collar is one coarse time slice), on the strong-coupling line: does the predictor of a plaquette word lose a
positive fraction of its squared weight when one collar is removed? A positive answer would be a
strong-coupling result for the per-word form of E on the manuscript's stopped law. It would hold for
one collar, one block step and one geometry, as β → 0, with the range of β not estimated. The
question and the exact identities the analysis starts from come from Astra's reply of §6.2(e)
(§11).

**Labels in this section.**
- **Proved** means a written proof, drafted in a Claude session under the author's direction and
  re-derived step by step, with its scripts re-run, in a separate Claude review session. It is not
  formalized and not refereed.
- **Computed** and **open** are as in the label table.
- **Sketch** marks a derivation that was checked in review for plausibility only, not re-derived.

**Status in one line.** Not decided.
- Every connected contribution of order below β^20 vanishes.
- Orders through β^21 have no generic or minimizing-predictor part.
- For the reflected copy of the plaquette, the β^20 coefficient lies in `[0, 10^(−63,219)]`.
- β^22 is the first order that no centre twist excludes. Whether it is nonzero is open.

### 8.1 Orders below β^20, and the far side

- **Geometry** (proved; computed). The past cone of the observed plaquette p has 1,885,800 fine links.
  It is separated from the future cones by a fine temporal gap g = 3. The minimal number of Wilson
  plaquettes connecting them is 3.
- **Vanishing below 4g plaquettes** (proved). Every connected Wilson contribution with fewer than
  4g = 12 plaquettes vanishes identically. The mechanism is Haar integration across each empty or
  leaf-carrying time layer between the cones. In particular the shortest-chain candidate vanishes.
  The predictor also carries a fixed factor of order β^8 from the block kernel's own weights, so its
  first possible nonzero order is β^20.
- **Straight tubes** (proved; constant computed exactly).
  - At order β^20 only straight plaquette tubes survive.
  - The coefficient is exactly `18^(−11) Σ_σ Re[c_p(σ) conj c_q(σ)]`. Here `c_p(σ)` is the Haar
    overlap of p's predictor with `⅓ tr U_σ`, for a unit square σ on the top face of p's cone, and
    `c_q` is the same overlap for a future plaquette q at the bottom face of its cone.
  - For p's time-reflected copy q*, the coefficient is `18^(−11) Σ_σ |c_p(σ)|² ≥ 0`, by the kernel's
    covariance under signed coordinate permutations.
- **Far side** (proved). The predictor with the collar removed has no nonzero term below β^32.
- **Consequence.** A nonzero near term at any order below β^32 would make one collar contract for
  small β > 0 at this instance. At β^20 this gives variance ratio `O(β^24)`. It is sufficient, not
  necessary: a vanishing coefficient at one order does not decide the question.

### 8.2 The β^20 coefficient: everything vanishes except an exceptional branch

- **Window lemma** (proved; an exhaustive check over 3.645·10⁸ path walks is computed). Fix a corner
  of p, a frame root and a coordinate order. Then the value of each of two explicit integer
  1-cochains on the axial path to the target does not depend on the target's offset within the
  corner's window.
- **Theorem 1** (proved). No label loop of the predictor satisfies the centre selection
  `chain ≡ ±∂σ (mod 3)`, for any top-face square σ.
  - So the generic (fallback-label) part of `c_p` vanishes identically.
  - The obstruction is a ℤ-linear functional read mod 3. So it also excludes realizations through
    baryonic (ε-) junctions.
- **Theorem 1′** (proved). Let `Ĥ_p` be the
  predictor with uniform frames at all four corners and the manuscript's edge rule, that is, its generic plus
  minimizing-predictor part. Then `E[Ĥ_p·⅓ tr U_σ] = 0` for every top-face σ, so the minimizing-predictor branches
  also contribute exactly zero. Hence,
  exactly, `c_p(σ) = E[(H̄_p − Ĥ_p)·1_{A^c}·⅓ tr U_σ]`.
  - `A^c` is the frame-exceptional event: at some corner box, the loop test passes or some (root,
    order) pair fails eligibility.
  - `A^c` is a nonempty open set.
- **Bounds** (proved; elementary, using Hoeffding's and Markov's inequalities).
  - `P(A^c) ≤ 10^(−31,605.2)`, so `|c_p(σ)| ≤ 10^(−31,605.0)` for every σ.
  - So for q* the β^20 coefficient lies in `[0, 10^(−63,219)]`.
  - Stated plainly, the adverse side is this: a pass through β^20 at this instance would rest on a
    coefficient at most `10^(−63,219)`.
- **Open.** Whether the exceptional overlap is nonzero for some σ. No symmetry found forces it to
  vanish. Centre twists provably cannot settle it: no twist both preserves the frame law and moves
  `tr U_σ`.

### 8.3 Centre visibility, and orders 21 and 22

Here `Ĥ_p` is the predictor's generic plus minimizing-predictor part, `h = j(L−1)/2`, and `s̄₀` is the image of the unit square
`[h, h+1]²` at x₃ = t = 0 in the window-collapsed complex.

- **Theorem C** (proved, for every odd L ≥ 3 and every j ≥ 1). It characterizes the admissible
  centre twists: the ℤ₃-cochains whose value on every connector chain is independent of the
  connector's offset, for every frame.
  - They are exactly the pullbacks of cochains on the window-collapsed complex (every window edge contracted, coordinate by coordinate,
    so that each corner window becomes a point), modulo gauge.
  - On `Ĥ_p` such a twist acts by the character of charge `n(γ₀)`, where `γ₀` is the boundary of
    p's footprint.
  - A nonzero charge is possible if and only if j = 1.
  - A blind re-derivation of Theorem C: a separate Claude session, given only the definitions of this
    section's objects (no access to our files, results or reports), independently characterized the
    admissible twists as exactly the cochains whose curvature vanishes on the plaquettes with a window
    extent, found the same dichotomy (every value of `n(γ₀)` occurs at `j = 1`; only 0 for `j ≥ 2`), and
    added a lower bound: a charged admissible twist at `j = 1` needs at least `L³` links, attained by a
    central family (written proof; exhaustive checks in two and three dimensions, randomized in four,
    with falsifiers).
- **Corollary S** (proved). Let O be a centre-charge eigenfunction with ℤ₃-chain `c_O` and
  `∂c_O ≡ 0 (mod 3)`; every gauge-invariant O qualifies.
  - Then `E[Ĥ_p^± O] = 0` unless the collapsed chain of `c_O` equals `∓∂s̄₀`.
  - The rule is complete for the admissible class.
- **Theorem A** (proved, for j = 1, every odd L ≥ 3 and every T_A). `Ĥ_p` is orthogonal, under the β = 0 product Haar measure,
  to every
  bounded function of the links of any one face of its cone. More generally it is orthogonal to
  every bounded function of the links outside one central family of L³ links. Gauge invariance of the
  function is not needed.
- **Prop 1** (proved, at this instance, for every future plaquette q).
  - Every near-predictor term with at most 4g + 1 = 13 Wilson plaquettes, that is of total order at
    most β^21, has zero generic and minimizing-predictor part.
  - Its exceptional remainder is at most `10^(−31,591.7)` per term, including the cumulant
    combinatorial factor.
  - A β^21 candidate proposed earlier is refuted as a generic channel.
- **Prop 2** (proved). β^22 is the first order that no admissible twist excludes, at either end.
  - The surviving configuration is a straight tube on a window top-face square σ′, plus one central
    plaquette in each cone.
  - One explicit label gives a per-term overlap of exactly `+1/324` (computed; Monte Carlo control).
- **Prop 3** (sketch). For q*, the β^22 coefficient is `18^(−11) Σ_{σ′} |D_p(σ′)|²` plus an exceptional
  remainder. Here `D_p(σ′) = Σ_s E[H̄_p h_s ⅓ tr U_{σ′}]`.
  - That some `D_p(σ′) ≠ 0` suffices for the stage-1 contraction at this instance is **conditional**
    on this sketch. It also needs `18^(−11) Σ|D_p|²` to exceed the remainder.
  - **Open:** whether the β^22 coefficient is nonzero.
- **Sign control** (written argument; in review only its extension to two insertions was checked). Some terms are signed by Magee–Puder (2021), Thm 1.1, extended
  by the same Schur step to the two insertions `h_s` and `⅓ tr U_{σ′}`.
  - Terms in which each s- and σ′-letter occurs once, and every other letter exactly twice, are ≥ 0.
  - Terms with a letter of multiplicity ≥ 3 (a baryonic junction or a higher repetition), or with a
    repeated s- or σ′-letter, are not sign-controlled and were not enumerated.
- **Prop 4** (proved, for every odd L ≥ 3 and j ≥ 2). Every admissible twist has charge 0.
  - The reduced rule `E[Ĥ_p O] = 0` whenever the collapsed chain of `c_O` is nonzero still excludes
    some observables.
  - Theorems 1, 1′ and A have no centre-twist analogue there.
  - An explicit j = 2 label has a fallback word that reduces to the empty word (computed).

### 8.4 What this rests on, and what it cannot do

- **Credit.**
  - The question, the starting identities and the order criterion are Astra's (§6.2(e)).
  - The vanishing and tube lemmas of §8.1 carry Astra's temporal-order vanishing and tube results to
    the cone geometry.
  - The mechanism itself is the classical strong-coupling tube mechanism. Orthogonality forces
    coherently oriented adjacent plaquettes into one representation: Drouffe and Zuber, Phys. Rep.
    102 (1983), §3.1.5, pp. 35–36.
  - The mod-3 selection behind Theorems 1, 1′ and C is the centre invariance of SU(3) Haar integrals
    (Drouffe–Zuber, App. A.2; J.-B. Zuber, J. Phys. A 50 (2017) 015203, eq. (3)).
  - Within this project, Astra had used the same centre-rotation argument earlier, to remove every term with a single
    fundamental face insertion from a square Wilson loop carrying a diagonal.
  - The sign statement uses M. Magee and D. Puder, Israel J. Math. 241 (2021), Thm 1.1.
  - Exact evaluation of further terms would use Zuber (2017) and U(3) Weingarten calculus at d = 3
    (B. Collins and P. Śniady, Commun. Math. Phys. 264 (2006)). None was carried out here.
  - The geometry and the vanishing, tube and far-side lemmas of §8.1, the window lemma, Theorems 1, 1′, C and A,
    Corollary S, Props 1–4 and the sign-control argument were drafted in Claude sessions under the author's direction.
- **What it cannot do.**
  - It covers one block step, β → 0, at the stated instances: L = 3, j = 1, R = 12, T_A = 9, and,
    for the structural statements, odd L and the stated j.
  - It says nothing about E, which stays open, and it does not touch weak coupling.

## 9. The two-collar counterexample (proved in Lean at d = 0, in part; see “Outside the kernel”)

Three independent stationary Gaussian AR(1) modes with coefficients 1/6, 1/3, 1/2 (reversible,
centred transfer norm 1/2), mode variances `A_l = d + Σ_k 1/(1 − λ_k λ_l)`, independent observation
noise of variance `d² + 3d`, observation `O_t` the sum of the modes plus noise, and the linear
reading `F = 19 O₀ − 126 O₋₁ + 180 O₋₂`. Its sign `sgn F` is a bounded centred reading with the same
plateau shape. That case is not formalized.

| # | Lean name | Statement (informal; the Lean statement is authoritative) |
|---|---|---|
| 9 | `two_collar_counterexample` | With `b_n = 3(1/6)ⁿ − 3(1/3)ⁿ + (1/2)ⁿ` and `v_j = Σ_{n≥j} b_n²`: `b₁ = b₂ = 0`; `v₁ = v₂ = v₃ = 331/157080`; no `t ∈ (0, 1)` satisfies `v₂ + v₃ ≤ (t + t²) v₁`; and `v_j ≤ (1/4)^j Var F` for every `d ≥ 0` and every `j`. |
| 10 | `inner_O_O` | For orthonormal innovations `e : ℤ → H` in a real Hilbert space, the moving-average model `O_t = Σ_k Σ_m λ_k^m e_{t+m}` has the three-mode autocovariance (at `d = 0`). |
| 11 | `predictor_variance` | The orthogonal projection of `F` onto the closed span of the future observations `{O_s : s ≥ j}` has squared norm `v_j`, for every `j` (`d = 0`). |
| 12 | `norm_F_sq` | `‖F‖² = Var F` (`d = 0`). |
| 13 | `retention_bound` | If `K ≤ M` and `M₀` are subspaces with orthogonal projections, `P_M F = ι(T^j g)` for a linear isometry `ι`, `0 ≤ q`, `‖T‖ ≤ q`, and `ι₀ g = P_{M₀} F` for a linear isometry `ι₀`, then `‖P_K F‖² ≤ q^(2j) ‖F‖²`. |

**Reading.** The gap holds and the variance retained by the reading decays like `(1/4)^j`
relative to `Var F`, yet the relative two-collar loss vanishes on the plateau. So a gap does not
imply the all-reading two-collar form. Statement 13 is the operator form of the fact that, in a
stationary hidden Markov model with independent observation noise, a centred past reading retains
at most `q^(2j)` of its original variance.

**Outside the kernel.** The model was first given as a written proof by Astra;
we re-derived it and formalized it here. Not formalized: the `d > 0` case of statements 10–12 (a
cubic minimum-phase factor); that Gaussian conditional expectation is orthogonal projection onto
the closed linear span; the model's instances of the hypotheses of statement 13: the transfer bound `‖T‖ ≤ 1/2` and the
Markov and independent-noise identity `hmarkov`; the bounded reading `sgn F` and the finite-window numbers.

**Scope.** This is an abstract model, not the manuscript's stopped law. No reading of that law
with cancelling collars has been exhibited.

## 10. Lemmas proved in Lean but not compared

These fourteen lemmas are not compared, and neither are the three finite-space theorems of §6
(`FiniteThreshold.A4_collar`, `B4_two_collar`, `B4_geometric`). The eight of `BufferInterlacing.lean` and `CollarReduction.lean`
were drafted in Lean by Astra, and the six of `FiniteThreshold.lean` by Claude (§11). Eight of them are
standard facts that the compared set left out because their claims are prior work: the two
log-convex lemmas, the three classical level-set lemmas (§6.1(e)) and the three conditional-variance
facts. `FiniteThreshold.B4_two_collar` has seven conclusions (first item below).

- `FiniteThreshold.lean` proves the classical level-set (Cheeger) lemmas of §6.1(e); `B4_two_collar` and `B4_geometric`
  are proved through the second. `B3_ratio`: for `u ≥ 0` with `Σ p u² > 0`, every lower bound `κ` of
  the ratios of the level sets `{u² ≥ a}`, `a > 0`, of positive mass satisfies `κ ≤ √(r(2 − r))`,
  `r = W p h u / Σ p u²`. `B4_energy_floor`: if every tail-side threshold about `m` of positive mass
  has ratio `≥ κ > 0`, then `(1 − √(1 − κ²)) Σ p (Y − m)² ≤ W p h Y`. `threshold_exists`: if
  `W p h Y ≤ ε Σ p (Y − m)²` with `ε ≤ 1` and `Σ p (Y − m)² > 0`, some tail-side threshold of positive
  mass has ratio at most `√(ε(2 − ε))`. `FiniteThreshold.B4_two_collar` gives `0 < η ≤ 1`, `(√5 − 1)/2 ≤ t < 1` and the two-collar
  inequality, and `B4_geometric` is proved through it. Its other four
  conclusions are: `v_{j+1} ≤ v_j`, `v_{j+2} = v_j − W p c_{j+2} Y_j` (`chain_pythagoras`),
  the bound `η v_j ≤ W p c_{j+2} Y_j`, from `B4_energy_floor`'s instance for each predictor and the
  centring of `F`, and `0 ≤ v_0`.
- `FiniteThreshold.lean` also proves three standard facts about conditional variance on finite spaces
  (§6.2(b)). `A1_W_isLeast`: `W p c Y` is the least value of `Σ p (Y − b ∘ c)²` over all `b`, attained
  at the conditional mean. `A2_heatBath`: the same-cell independent redraw displaces `Y` by exactly
  `2 W p c Y`. `A3_coupling_le`: every coupling of `p` with itself supported on same-cell pairs
  displaces `Y` by at most `4 W p c Y`. No compared statement uses them.
- `BufferInterlacing.lean` proves two, through a helper lemma, `two_mode_rayleigh_witness`. Neither the
  reduction nor any compared statement uses them.
  `fixed_buffer_interlacing`: if `A` is self-adjoint on a real Hilbert space with orthonormal
  eigenvectors for `1` and `s ∈ [0, 1]`, and `u` is a unit vector with `d = ⟪u, A u⟫ ∈ (0, 1]`, then
  `S = A − d⁻¹ (A u)(A u)*` annihilates `u`, some nonzero `y ⊥ u` has `⟪y, S y⟫ ≥ s ‖y‖²`,
  `s/d ≤ ‖S‖/d`, and `s ≤ s/d`. `dense_buffer_ratio_floor`: for any bounded `S`, `d > 0` and nonzero
  `y ⊥ u` with `⟪y, S y⟫ ≥ s ‖y‖²`, every bound `⟪x, S x⟫ ≤ C d ‖x‖²` holding on a set whose closure
  contains `u^⊥` has `C ≥ s/d`.
- `CollarReduction.lean` proves the two log-convex lemmas of §3. `logConvex_geometric_bound`: a
  nonnegative log-convex sequence with an eventual bound `C qⁿ` satisfies `b n ≤ b 0 · qⁿ` for every
  `n`; statement 1 is proved through it. `logConvex_geometric_limit`: this sharp bound passes to
  pointwise limits; constants and cutoffs may vary along the family.
- `CollarReduction.lean` also proves four, which neither the reduction nor any compared statement uses:
  `norm_sq_le_centered_of_orthogonal` (loss of a centred signal under an
  orthogonality constraint), `integral_inv_le_kantorovich` (the Kantorovich bound for the reciprocal
  of a probability density on `[m, M]`), `planar_su3_trace_variance_bounds` (three polynomial
  inequalities on `(0, 1)` that arise for SU(3) trace variances on the planar heat-kernel measure;
  that interpretation is not formalized), and `no_selfadjoint_linear_retention_profile` (squared
  retentions `1, 1 − d, 1 − 2d` with `d > 0` are impossible under a self-adjoint operator).

## 11. Development and review

The proofs, the Lean development and this package were drafted under the author's direction with two AI
systems. Anthropic Claude, through Claude Code, drafted the Lean modules `TwoCollarCounterexample.lean` and
`FiniteThreshold.lean`, the stage-1 analysis of §8, several written proofs, and the port and packaging; Claude
sessions also carried out the step-by-step reviews. OpenAI ChatGPT (GPT-6 Astra Pro), the session called Astra,
drafted the Lean modules `CollarReduction.lean` and `BufferInterlacing.lean`, the statement of Estimate E and the
written proofs labelled "(A)". The detailed credits, result by result, follow. The verification evidence is in
`BUILD.txt` and `formalization.yaml`. An AI-assisted review is not independent human peer review or a Palomar
endorsement.

- **The construction** is HumanizeYM v3 (§2), cited at commit `27b188bd`. Nothing in this
  repository is copied from it.
- **Who drafted what.** "We" and "our" refer to the author's project. The author directed all of it: she put the
  questions, chose the targets and approved what is recorded here. Two AI systems did most of the drafting under
  her direction.
  - **Astra** (OpenAI ChatGPT, GPT-6 Astra Pro), with access to the author's working folder, drafted the items
    below. It is one assistant throughout: the numbered rounds of written proofs and the later replies on the
    heat-bath route (§6.2(e)) are all Astra's. It drafted:
    - the Lean module `CollarReduction.lean` (statements 1–8, the dense-set step and log-convex lemmas of §3 and the four auxiliary lemmas of
      §10), which it wrote into the author's Lean file and built. Its lemma
      `dense_even_autocorrelation_gap` (part of the dense-set step) formalizes Lemma A1′, which a Claude
      session had stated and proved on paper the day before; Astra extended it to even powers, as needed for any
      self-adjoint transfer;
    - the Lean module `BufferInterlacing.lean` (two lemmas, not compared; §10);
    - the statement of Estimate E (§5) and the first part of the written argument of §4;
    - the two-dimensional cylinder comparison in §5 (an independent exact computation in a Claude session, run at the
      author's request, agrees with it) and the budget caution in §5;
    - the gapped model of §9;
    - every item labelled "written proof (A)" in §5, §6 and §7.
  - The threshold lemma of §6.1 was proposed by Astra, with the constant `√2`. A separate Claude session, working
    blind from the bare question, drafted its first proof: the adaptive choice of side, the constants `2/√3` and
    `√(ε(2 − ε))` (the latter classical; §6.1(e)), the converse with `η = max{3κ²/4, 1 − √(1 − κ²)}`, and the failure of the per-step and 'for every
    F' forms. It also sketched a family, checked numerically, on which `2/√3` and `3/4` appear sharp. A second Claude
    session supplied the median centring (classical: Chung; Chen and Wang; §6.1(e)) and identified the uniform form, over all events of `σ(Y)`, as Cheeger's
    inequality; a Claude review session supplied the 91.8% example of §6.1. Astra's later replies supplied the
    explicit family of §6.1(a), with exact formulas, and the proof that `2/√3` and `3/4` are optimal; the averaged
    form `J`; and the remark that thresholds alone do not give an operator bound, which needs all events of `σ(Y)`.
  - **Claude** (Anthropic, in Claude Code) drafted:
    - the limit passage of §4;
    - the Lean modules `TwoCollarCounterexample.lean` (statements 9–13) and
      `FiniteThreshold.lean` (the three finite-space theorems of §6, and the three conditional-variance facts and three classical lemmas of §10);
    - the stage-1 analysis of §8: the geometry, the vanishing and tube lemmas, the window lemma, Theorems 1, 1′, C
      and A, Corollary S, Props 1–4 and the sign-control argument. It answers a question posed in Astra's heat-bath reply (§6.2(e)) and starts
      from that reply's exact identities and its criterion for one-collar contraction. Its vanishing lemma carries an
      earlier temporal-order vanishing argument of Astra's to the cone geometry, and its tube coefficient agrees
      with another of Astra's results;
    - the port of all four modules to the pinned toolchain, and this package.
- **Checking.**
  - Each Lean module Astra drafted was built by Astra and compiled again, independently, by the author's Claude
    sessions the same day, with the same axioms.
  - "Re-derived by us" means a written proof was re-checked step by step, by hand and with
    scripts, in separate review sessions. Those sessions were themselves AI-assisted (Claude).
  - Steps not checked are named where they matter.
  - No human has refereed any of the written proofs.
  - None of them is formalized, with two exceptions: the two-collar counterexample, only in part
    (§9, 'Outside the kernel'), and the finite-space halves of §6.1–§6.2 (the three finite-space theorems and the lemmas of §6.1(e) and §6.2(b)).
- **The stage-1 analysis of §8** was re-checked in three parts (§8.1, §8.2, §8.3), each step by step, in separate
  AI-assisted (Claude) review sessions. Their scripts were re-run, except the last three lines of one long
  exhaustive check behind Theorem C, which the review covered with independent controls. Two items were not
  re-derived: the Prop 3 sketch, which was checked for plausibility only, and the sign-control argument. None of it
  is formalized or refereed.
- **Parallel work** (§7): Bhattacharjee, Bhattacharya, Lockwood and Romanov; OpenAI's Lean
  construction and the Yang–Mills group's assessment of it; the successor preprint of Bhattacharjee,
  Bhattacharya, Lockwood, Romanov, Sessford and Singha Roy, and its Lean repository 4Y-M; I. J. Sessford's paper
  and Lean development (§3, §7).
- **Classical sources** used in §8: Drouffe–Zuber (1983), Zuber (2017), Magee–Puder (2021), and, for further
  evaluations only, Collins–Śniady (2006).

## 12. Building and checking

```
lake exe cache get   # Mathlib build cache for the pinned commit
lake build
```

- Lean `leanprover/lean4:v4.35.0-rc2`; Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
- The full build passes. Its only warnings are the thirteen `declaration uses 'sorry'` warnings of
  `Challenge.lean`. There is no `sorry`, `admit`, `native_decide` or custom axiom outside
  `Challenge.lean`.
- `#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for each of the
  thirteen compared statements and for the 48 module theorems whose axioms the build prints.
- The thirteen statements and twelve definitions of `Challenge.lean` and `Solution.lean`
  elaborate to identical terms up to binder names (see `BUILD.txt`).

## License

MIT (see `LICENSE`).
