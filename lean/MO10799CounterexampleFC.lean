import FormalConjectures.Mathoverflow.«10799»
import Mathlib

/-!
# MathOverflow 10799: the scale-dense dual-tribes counterexample

This file imports the definitions registered in Formal Conjectures and implements the paper's
scale-dense dual-tribes
construction: the finite `Fin n` family, exact Bernoulli measure formula, explicit pivotal-edge
injection, scale telescope, denominator-cleared integer geometric scales, half-measure root, and
the final large-`J` estimates.  The theorem `formalConjectures_claim_is_false` proves the negation
of the fixed-`1000` Formal Conjectures statement.  The separate theorem
`kahnKalai_conjecture7_is_false` handles the original paper's `∀ C > 0, ∃ ε > 0` quantifier
order. Both are proved without custom axioms or placeholders.
-/

namespace MO10799

open Finset Real
open scoped BigOperators

noncomputable abbrev μ {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  Mathoverflow10799.μ p S

noncomputable abbrev μFamily {n : ℕ} (p : ℝ)
    (F : Finset (Finset (Fin n))) : ℝ :=
  Mathoverflow10799.μFamily p F

abbrev boundaryCount (n : ℕ) (F : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : ℕ :=
  Mathoverflow10799.boundaryCount n F S

noncomputable abbrev edgeBoundary (n : ℕ) (p : ℝ)
    (F : Finset (Finset (Fin n))) : ℝ :=
  Mathoverflow10799.edgeBoundary n p F

abbrev IsMonotoneIncreasing {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  Mathoverflow10799.IsMonotoneIncreasing F

noncomputable abbrev IsOptimal {n : ℕ} (p : ℝ)
    (F : Finset (Finset (Fin n))) : Prop :=
  Mathoverflow10799.IsOptimal p F

/-- The universal proposition appearing on the right of the FC entry. -/
def FCClaim : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (F : Finset (Finset (Fin n))), IsMonotoneIncreasing F →
    ∀ (s t : ℝ), 0 < s → s ≤ t → t < 1 →
      μFamily t F = 1 / 2 →
      t / s > 1000 * Real.log n →
      ∃ p, s ≤ p ∧ p ≤ t ∧ IsOptimal p F

/-- The `logb` expression in the FC definition is exactly the usual entropy expression. -/
lemma optimal_rhs_eq {p m : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    1000 * Real.log (1 / p) * (m * Real.logb p m / p) =
      1000 * (1 / p * m * Real.log (1 / m)) := by
  have hp_ne : p ≠ 0 := hp.ne'
  have hp_one : p ≠ 1 := ne_of_lt hp₁
  have hlogp : Real.log p ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hp hp_one
  simp only [one_div, Real.log_inv, Real.logb]
  field_simp [hp_ne, hlogp]

/-- On `(0,1)`, the FC predicate is the normalized-influence bound with constant `1000`. -/
lemma isOptimal_iff_entropy_bound {n : ℕ} {p : ℝ}
    (F : Finset (Finset (Fin n))) (hp : 0 < p) (hp₁ : p < 1) :
    IsOptimal p F ↔
      edgeBoundary n p F ≤
        1000 * (1 / p * μFamily p F * Real.log (1 / μFamily p F)) := by
  change
    (edgeBoundary n p F ≤
      1000 * Real.log (1 / p) *
        (μFamily p F * Real.logb p (μFamily p F) / p)) ↔ _
  rw [optimal_rhs_eq hp hp₁]

/-- A strict normalized-influence lower bound rules out `IsOptimal`. -/
lemma not_isOptimal_of_entropy_bound {n : ℕ} {p : ℝ}
    (F : Finset (Finset (Fin n))) (hp : 0 < p) (hp₁ : p < 1)
    (hlarge :
      1000 * (1 / p * μFamily p F * Real.log (1 / μFamily p F)) <
        edgeBoundary n p F) :
    ¬ IsOptimal p F := by
  rw [isOptimal_iff_entropy_bound F hp hp₁]
  exact not_le_of_gt hlarge

/--
The exact logical bridge needed after the analytic/combinatorial construction is available.
No asymptotics or informal identification of the two formulations remains in this lemma.
-/
theorem not_FCClaim_of_counterexample
    (n : ℕ) (hn : 2 ≤ n)
    (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F)
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1)
    (hhalf : μFamily t F = 1 / 2)
    (hratio : t / s > 1000 * Real.log n)
    (hno : ∀ p, s ≤ p → p ≤ t → ¬ IsOptimal p F) :
    ¬ FCClaim := by
  intro hclaim
  obtain ⟨p, hsp, hpt, hp⟩ := hclaim n hn F hF s t hs hst ht hhalf hratio
  exact hno p hsp hpt hp

/--
Direct bridge from the strict inequality proved in the counterexample PDF,

`1000 * m * log (1/m) < p * Iₚ(F)`,

to the negation of the FC statement.  This is the precise point at which the paper's normalized
influence bound meets Formal Conjectures' `IsOptimal` definition.
-/
theorem not_FCClaim_of_scale_dense_bound
    (n : ℕ) (hn : 2 ≤ n)
    (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F)
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1)
    (hhalf : μFamily t F = 1 / 2)
    (hratio : t / s > 1000 * Real.log n)
    (hlarge : ∀ p, s ≤ p → p ≤ t →
      1000 * μFamily p F * Real.log (1 / μFamily p F) <
        p * edgeBoundary n p F) :
    ¬ FCClaim := by
  apply not_FCClaim_of_counterexample n hn F hF s t hs hst ht hhalf hratio
  intro p hsp hpt
  have hp : 0 < p := hs.trans_le hsp
  have hp₁ : p < 1 := hpt.trans_lt ht
  apply not_isOptimal_of_entropy_bound F hp hp₁
  calc
    1000 * (1 / p * μFamily p F * Real.log (1 / μFamily p F)) =
        (1000 * μFamily p F * Real.log (1 / μFamily p F)) / p := by ring
    _ < (p * edgeBoundary n p F) / p :=
      div_lt_div_of_pos_right (hlarge p hsp hpt) hp
    _ = edgeBoundary n p F := by field_simp [hp.ne']

section ProductModel

/-!
The paper's blocks are most naturally computed first on an arbitrary finite coordinate type.
`cubeWeight` is the same Bernoulli weight as `μ`, written as a product over coordinates; unlike
the cardinality formula, this form factorizes immediately across disjoint blocks.
-/

noncomputable def cubeWeight {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (S : Finset α) : ℝ :=
  ∏ x : α, if x ∈ S then p else 1 - p

lemma cubeWeight_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (S : Finset α) :
    cubeWeight p S = p ^ #S * (1 - p) ^ (Fintype.card α - #S) := by
  classical
  calc
    cubeWeight p S = (∏ _x ∈ S, p) * ∏ _x ∈ Sᶜ, (1 - p) := by
      unfold cubeWeight
      rw [Finset.prod_ite]
      congr 2 <;> ext x <;> simp
    _ = p ^ #S * (1 - p) ^ (Fintype.card α - #S) := by
      simp [Finset.card_compl]

lemma sum_cubeWeight_eq_one {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : Finset α, cubeWeight p S = 1 := by
  simp_rw [cubeWeight_eq_card]
  rw [Fintype.sum_pow_mul_eq_add_pow]
  ring

/-- The total weight of nonempty subsets of a `k`-coordinate block. -/
lemma sum_cubeWeight_nonempty {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S ∈ (Finset.univ.erase ∅ : Finset (Finset α)), cubeWeight p S =
      1 - (1 - p) ^ Fintype.card α := by
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ ∅), sum_cubeWeight_eq_one]
  simp [cubeWeight_eq_card]

/-- Subtype form of `sum_cubeWeight_nonempty`, convenient for products of block choices. -/
lemma sum_cubeWeight_nonempty_subtype {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) :
    ∑ S : {S : Finset α // S.Nonempty}, cubeWeight p S.1 =
      1 - (1 - p) ^ Fintype.card α := by
  calc
    (∑ S : {S : Finset α // S.Nonempty}, cubeWeight p S.1) =
        ∑ S ∈ (Finset.univ.erase ∅ : Finset (Finset α)), cubeWeight p S := by
      symm
      apply Finset.sum_subtype
      intro S
      simp [Finset.nonempty_iff_ne_empty]
    _ = 1 - (1 - p) ^ Fintype.card α := sum_cubeWeight_nonempty p

/-- The product-model measure before simplifying each local block sum. -/
noncomputable def dualTribesProductMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) : ℝ :=
  ∏ i, ∑ S : {S : Finset (Fin (k i)) // S.Nonempty}, cubeWeight p S.1

/--
Exact measure formula for the product model of dual tribes: if block `i` has `k i`
coordinates and is required to be nonempty, the total Bernoulli weight is the product of
`1 - (1-p)^(k i)`.
-/
lemma dualTribesProductMeasure_formula
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) :
    dualTribesProductMeasure k p = ∏ i, (1 - (1 - p) ^ k i) := by
  unfold dualTribesProductMeasure
  simp_rw [sum_cubeWeight_nonempty_subtype]
  simp

set_option maxHeartbeats 1600000 in
/-- Expanding the product model gives the sum over all independent local configurations. -/
lemma dualTribesProductMeasure_eq_global_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) :
    dualTribesProductMeasure k p =
      ∑ config : ∀ i, {S : Finset (Fin (k i)) // S.Nonempty},
        ∏ i, cubeWeight p (config i).1 := by
  unfold dualTribesProductMeasure
  exact Fintype.prod_sum fun i (S : {S : Finset (Fin (k i)) // S.Nonempty}) ↦
    cubeWeight p S.1

/-- Probability that a block of size `k` is hit. -/
noncomputable def blockHit (k : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ k

/-- Closed product formula for the measure of a dual-tribes product model. -/
noncomputable def dualTribesMeasureFormula
    {ι : Type*} [Fintype ι] (k : ι → ℕ) (p : ℝ) : ℝ :=
  ∏ i, blockHit (k i) p

/-- Closed pivotal-probability formula for its total influence. -/
noncomputable def dualTribesInfluenceFormula
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) : ℝ :=
  ∑ i, (∏ j ∈ (Finset.univ.erase i), blockHit (k j) p) *
    ((k i : ℝ) * (1 - p) ^ (k i - 1))

lemma hasDerivAt_blockHit (k : ℕ) (p : ℝ) :
    HasDerivAt (blockHit k) ((k : ℝ) * (1 - p) ^ (k - 1)) p := by
  unfold blockHit
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    (hasDerivAt_id p).const_sub (1 : ℝ)
  have hpow := hbase.pow k
  simpa only [Pi.pow_apply, mul_neg, mul_one, neg_neg] using
    hpow.const_sub (1 : ℝ)

/-- The pivotal formula is exactly the derivative of the measure formula (Russo's identity
on this explicit product model). -/
lemma hasDerivAt_dualTribesMeasureFormula
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) :
    HasDerivAt (dualTribesMeasureFormula k)
      (dualTribesInfluenceFormula k p) p := by
  unfold dualTribesMeasureFormula dualTribesInfluenceFormula
  simpa [smul_eq_mul] using
    (HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset ι))
      (f := fun i x ↦ blockHit (k i) x)
      (f' := fun i ↦ (k i : ℝ) * (1 - p) ^ (k i - 1))
      (x := p) (fun i _ ↦ hasDerivAt_blockHit (k i) p))

end ProductModel

section ScaleAnalysis

/-! The two scalar functions used in the PDF's scale lemma. -/

noncomputable def ell (x : ℝ) : ℝ :=
  Real.log (1 / (1 - Real.exp (-x)))

noncomputable def speed (x : ℝ) : ℝ :=
  x / (Real.exp x - 1)

lemma ell_eq_neg_log (x : ℝ) :
    ell x = -Real.log (1 - Real.exp (-x)) := by
  simp [ell, one_div, Real.log_inv]

/-- PDF inequality (3): `exp (-x) ≤ ℓ(x) ≤ 2 exp (-x)` for `x ≥ log 2`. -/
lemma ell_bounds {x : ℝ} (hx : Real.log 2 ≤ x) :
    Real.exp (-x) ≤ ell x ∧ ell x ≤ 2 * Real.exp (-x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxpos : 0 < x := hlog2.trans_le hx
  let u := Real.exp (-x)
  have hu0 : 0 < u := Real.exp_pos _
  have hu : u ≤ 1 / 2 := by
    calc
      Real.exp (-x) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hx)
      _ = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num [one_div]
  have hden : 0 < 1 - u := by linarith
  constructor
  · rw [ell_eq_neg_log]
    have h := Real.log_le_sub_one_of_pos hden
    dsimp [u] at h ⊢
    linarith
  · calc
      ell x = Real.log (1 / (1 - u)) := by rfl
      _ ≤ 1 / (1 - u) - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr hden)
      _ = u / (1 - u) := by field_simp [hden.ne'] <;> ring
      _ ≤ 2 * u := by
        apply (div_le_iff₀ hden).2
        nlinarith

lemma ell_pos {x : ℝ} (hx : 0 < x) : 0 < ell x := by
  have hexp : Real.exp (-x) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos hx)
  have hden : 0 < 1 - Real.exp (-x) := sub_pos.mpr hexp
  apply Real.log_pos
  exact one_lt_one_div hden (by linarith [Real.exp_pos (-x)])

lemma one_sub_exp_neg_le (h : ℝ) :
    1 - Real.exp (-h) ≤ h := by
  linarith [Real.add_one_le_exp (-h)]

/-- The one-step estimate used to telescope the scale sums. -/
lemma ell_sub_ell_mul_le {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    ell x - ell (r * x) ≤ (r - 1) * speed x := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrx : 0 < r * x := mul_pos hr0 hx
  have hex : Real.exp (-x) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos hx)
  have herx : Real.exp (-(r * x)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos hrx)
  have hdenx : 0 < 1 - Real.exp (-x) := sub_pos.mpr hex
  have hdenrx : 0 < 1 - Real.exp (-(r * x)) := sub_pos.mpr herx
  have hfactor :
      Real.exp (-(r * x)) = Real.exp (-x) * Real.exp (-((r - 1) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ell x - ell (r * x) =
        Real.log ((1 - Real.exp (-(r * x))) / (1 - Real.exp (-x))) := by
      rw [ell_eq_neg_log, ell_eq_neg_log,
        Real.log_div hdenrx.ne' hdenx.ne']
      ring
    _ ≤ (1 - Real.exp (-(r * x))) / (1 - Real.exp (-x)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hdenrx hdenx)
    _ = Real.exp (-x) * (1 - Real.exp (-((r - 1) * x))) /
        (1 - Real.exp (-x)) := by
      rw [hfactor]
      field_simp [hdenx.ne']
      ring
    _ ≤ Real.exp (-x) * ((r - 1) * x) / (1 - Real.exp (-x)) := by
      gcongr
      exact one_sub_exp_neg_le _
    _ = (r - 1) * speed x := by
      unfold speed
      rw [Real.exp_neg]
      have hex0 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hex1 : Real.exp x - 1 ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
      field_simp [hex0, hex1]

/-- Rounding a block size upward by `h` loses at most a factor `exp (-h)` in `v`. -/
lemma exp_neg_mul_speed_le {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    Real.exp (-h) * speed x ≤ speed (x + h) := by
  have hxh : 0 < x + h := hx.trans_le (le_add_of_nonneg_right hh)
  have hdenx : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hdenxh : 0 < Real.exp (x + h) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hxh)
  have hid : Real.exp (-h) * Real.exp (x + h) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₁ : x * (1 - Real.exp (-h)) ≤ x * h :=
    mul_le_mul_of_nonneg_left (one_sub_exp_neg_le h) hx.le
  have h₂ : h * x ≤ h * (Real.exp x - 1) := by
    apply mul_le_mul_of_nonneg_left _ hh
    linarith [Real.add_one_le_exp x]
  have hcore :
      Real.exp (-h) * x * (Real.exp (x + h) - 1) ≤
        (x + h) * (Real.exp x - 1) := by
    calc
      Real.exp (-h) * x * (Real.exp (x + h) - 1) =
          x * (Real.exp (-h) * Real.exp (x + h) - Real.exp (-h)) := by ring
      _ = x * (Real.exp x - Real.exp (-h)) := by rw [hid]
      _ ≤ (x + h) * (Real.exp x - 1) := by nlinarith
  unfold speed
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ hdenx hdenxh).2 hcore

noncomputable def scaleS (D J : ℕ) (r y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j * ell (y * r ^ j)

noncomputable def scaleV (D J : ℕ) (r y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j * speed (y * r ^ j)

/-- Pure algebra behind the telescoping step in the scale lemma. -/
lemma weighted_telescoping_aux (R : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    R * (∑ j ∈ Finset.range N, R ^ j * (a j - a (j + 1))) =
      (R - 1) * (∑ j ∈ Finset.range N, R ^ j * a j) + a 0 - R ^ N * a N := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [mul_add, ih, pow_succ]
      ring

lemma weighted_telescoping (R : ℝ) (a : ℕ → ℝ) (J : ℕ) :
    R * (∑ j ∈ Finset.range (J + 1), R ^ j * (a j - a (j + 1))) =
      (R - 1) * (∑ j ∈ Finset.range (J + 1), R ^ j * a j) + a 0 -
        R ^ (J + 1) * a (J + 1) :=
  weighted_telescoping_aux R a (J + 1)

lemma scaleS_pos {D J : ℕ} {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    0 < scaleS D J r y := by
  unfold scaleS
  have hterm : 0 < (r ^ D) ^ 0 * ell (y * r ^ 0) := by
    simpa using ell_pos hy
  have hnonneg : ∀ j ∈ Finset.range (J + 1),
      0 ≤ (r ^ D) ^ j * ell (y * r ^ j) := by
    intro j _
    exact mul_nonneg (pow_nonneg (pow_nonneg hr.le _) _) (ell_pos (mul_pos hy (pow_pos hr _))).le
  exact hterm.trans_le (Finset.single_le_sum hnonneg
    (by simp : 0 ∈ Finset.range (J + 1)))

lemma scale_step_sum_le {D J : ℕ} {r y : ℝ} (hr : 1 < r) (hy : 0 < y) :
    (∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j *
      (ell (y * r ^ j) - ell (y * r ^ (j + 1)))) ≤
        (r - 1) * scaleV D J r y := by
  unfold scaleV
  calc
    (∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j *
        (ell (y * r ^ j) - ell (y * r ^ (j + 1)))) ≤
      ∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j *
        ((r - 1) * speed (y * r ^ j)) := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (pow_nonneg (zero_lt_one.trans hr).le _) _)
          have hx : 0 < y * r ^ j := mul_pos hy (pow_pos (zero_lt_one.trans hr) _)
          have hxnext : y * r ^ (j + 1) = r * (y * r ^ j) := by
            rw [pow_succ]
            ring
          rw [hxnext]
          exact ell_sub_ell_mul_le hr hx
    _ = (r - 1) * ∑ j ∈ Finset.range (J + 1),
        (r ^ D) ^ j * speed (y * r ^ j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- Control of the terminal term in the telescoping sum. -/
lemma scale_terminal_le {D J : ℕ} {r y Z : ℝ}
    (hr : 1 < r) (hy : 0 < y) (hZ : Real.log 2 ≤ Z)
    (hlast : Z ≤ y * r ^ J) :
    (r ^ D) ^ (J + 1) * ell (y * r ^ (J + 1)) ≤
      (r ^ D) * (2 * Real.exp (-(r - 1) * Z)) * scaleS D J r y := by
  let R : ℝ := r ^ D
  let xJ : ℝ := y * r ^ J
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hR0 : 0 < R := pow_pos hr0 _
  have hxJ : 0 < xJ := mul_pos hy (pow_pos hr0 _)
  have hxJlog : Real.log 2 ≤ xJ := hZ.trans hlast
  have hxnextlog : Real.log 2 ≤ r * xJ := hxJlog.trans (le_mul_of_one_le_left hxJ.le hr.le)
  have hbJ := ell_bounds hxJlog
  have hbnext := ell_bounds hxnextlog
  have hexpfactor : Real.exp (-(r * xJ)) =
      Real.exp (-((r - 1) * xJ)) * Real.exp (-xJ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexpmono : Real.exp (-((r - 1) * xJ)) ≤ Real.exp (-(r - 1) * Z) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hell : ell (r * xJ) ≤
      (2 * Real.exp (-(r - 1) * Z)) * ell xJ := by
    calc
      ell (r * xJ) ≤ 2 * Real.exp (-(r * xJ)) := hbnext.2
      _ = 2 * Real.exp (-((r - 1) * xJ)) * Real.exp (-xJ) := by
        rw [hexpfactor]
        ring
      _ ≤ 2 * Real.exp (-(r - 1) * Z) * Real.exp (-xJ) := by gcongr
      _ ≤ (2 * Real.exp (-(r - 1) * Z)) * ell xJ := by
        exact mul_le_mul_of_nonneg_left hbJ.1 (by positivity)
  have hlast_le : R ^ J * ell xJ ≤ scaleS D J r y := by
    unfold scaleS
    have hsum : (r ^ D) ^ J * ell (y * r ^ J) ≤
        ∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j * ell (y * r ^ j) := by
      apply Finset.single_le_sum
        (s := Finset.range (J + 1))
        (f := fun j ↦ (r ^ D) ^ j * ell (y * r ^ j))
        (a := J)
      · intro j _
        exact mul_nonneg (pow_nonneg (pow_nonneg hr0.le _) _)
          (ell_pos (mul_pos hy (pow_pos hr0 _))).le
      · simp
    simpa only [R, xJ] using hsum
  have hxnext : y * r ^ (J + 1) = r * xJ := by
    rw [pow_succ]
    simp only [xJ]
    ring
  change R ^ (J + 1) * ell (y * r ^ (J + 1)) ≤
    R * (2 * Real.exp (-(r - 1) * Z)) * scaleS D J r y
  rw [hxnext, pow_succ]
  calc
    R ^ J * R * ell (r * xJ) = R * (R ^ J * ell (r * xJ)) := by ring
    _ ≤ R * (R ^ J * ((2 * Real.exp (-(r - 1) * Z)) * ell xJ)) := by
          gcongr
    _ = R * (2 * Real.exp (-(r - 1) * Z)) * (R ^ J * ell xJ) := by ring
    _ ≤ R * (2 * Real.exp (-(r - 1) * Z)) * scaleS D J r y := by
      gcongr

/-- Finite scale lemma in the exact form needed later. -/
theorem scale_ratio_gt {D J : ℕ} {r y Z c : ℝ}
    (hD : 0 < D) (hr : 1 < r) (hy : 0 < y)
    (hZ : Real.log 2 ≤ Z) (hlast : Z ≤ y * r ^ J)
    (hgap :
      (r ^ D) * (r - 1) * c + (r ^ D) * (2 * Real.exp (-(r - 1) * Z)) <
        r ^ D - 1) :
    c * scaleS D J r y < scaleV D J r y := by
  let R : ℝ := r ^ D
  let δ : ℝ := 2 * Real.exp (-(r - 1) * Z)
  let S : ℝ := scaleS D J r y
  let V : ℝ := scaleV D J r y
  let T : ℝ := ∑ j ∈ Finset.range (J + 1), R ^ j *
    (ell (y * r ^ j) - ell (y * r ^ (j + 1)))
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hR1 : 1 < R := one_lt_pow₀ hr hD.ne'
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hδ0 : 0 < δ := by positivity
  have hS : 0 < S := scaleS_pos hr0 hy
  have hcoef : 0 < R * (r - 1) := mul_pos hR0 (sub_pos.mpr hr)
  have hstep : T ≤ (r - 1) * V := by
    simpa only [T, V, R] using scale_step_sum_le (D := D) (J := J) hr hy
  have htail : R ^ (J + 1) * ell (y * r ^ (J + 1)) ≤ R * δ * S := by
    simpa only [R, δ, S] using
      scale_terminal_le (D := D) (J := J) hr hy hZ hlast
  have htel :
      R * T = (R - 1) * S + ell y - R ^ (J + 1) * ell (y * r ^ (J + 1)) := by
    simpa [R, T, S, scaleS] using
      weighted_telescoping R (fun j ↦ ell (y * r ^ j)) J
  have hmiddle : (R - 1) * S - R * δ * S < R * T := by
    rw [htel]
    nlinarith [ell_pos hy]
  have hgapS : R * (r - 1) * (c * S) < (R - 1) * S - R * δ * S := by
    calc
      R * (r - 1) * (c * S) =
          (R * (r - 1) * c + R * δ) * S - R * δ * S := by ring
      _ < (R - 1) * S - R * δ * S := by
        apply sub_lt_sub_right
        exact mul_lt_mul_of_pos_right (by simpa only [R, δ] using hgap) hS
  have hupper : R * T ≤ R * ((r - 1) * V) :=
    mul_le_mul_of_nonneg_left hstep hR0.le
  have hmul : (R * (r - 1)) * (c * S) < (R * (r - 1)) * V := by
    change R * (r - 1) * (c * S) < R * (r - 1) * V
    calc
      R * (r - 1) * (c * S) < R * T := hgapS.trans hmiddle
      _ ≤ R * ((r - 1) * V) := hupper
      _ = R * (r - 1) * V := by ring
  exact lt_of_mul_lt_mul_left hmul hcoef.le

end ScaleAnalysis

section SigmaBlocks

/-!
For the actual finite family we use the coordinate type `Σ i, Fin (k i)`: its fibres are
pairwise-disjoint blocks by construction.  The following equivalence is the bookkeeping bridge
between one global subset and one subset in each block.
-/

noncomputable def blockFiber {ι : Type*} [DecidableEq ι] {k : ι → ℕ}
    (S : Finset (Σ i, Fin (k i))) (i : ι) : Finset (Fin (k i)) :=
  S.preimage (fun x : Fin (k i) ↦ @Sigma.mk ι (fun i ↦ Fin (k i)) i x)
    (by
      intro x _ y _ h
      cases h
      rfl)

def assembleBlocks {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (f : ∀ i, Finset (Fin (k i))) : Finset (Σ i, Fin (k i)) :=
  Finset.univ.sigma f

@[simp] lemma mem_blockFiber {ι : Type*} [DecidableEq ι] {k : ι → ℕ}
    (S : Finset (Σ i, Fin (k i))) (i : ι) (x : Fin (k i)) :
    x ∈ blockFiber S i ↔ Sigma.mk i x ∈ S := by
  simp [blockFiber]

@[simp] lemma mem_assembleBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (f : ∀ i, Finset (Fin (k i))) (i : ι) (x : Fin (k i)) :
    Sigma.mk i x ∈ assembleBlocks f ↔ x ∈ f i := by
  simp [assembleBlocks]

@[simp] lemma blockFiber_assembleBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (f : ∀ i, Finset (Fin (k i))) (i : ι) :
    blockFiber (assembleBlocks f) i = f i := by
  ext x
  simp

@[simp] lemma assembleBlocks_blockFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℕ} (S : Finset (Σ i, Fin (k i))) :
    assembleBlocks (blockFiber S) = S := by
  ext z
  obtain ⟨i, x⟩ := z
  simp

noncomputable def finsetSigmaEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    Finset (Σ i, Fin (k i)) ≃ (∀ i, Finset (Fin (k i))) where
  toFun S := blockFiber S
  invFun f := assembleBlocks f
  left_inv := assembleBlocks_blockFiber
  right_inv := fun f ↦ funext (blockFiber_assembleBlocks f)

/-- The dual-tribes family on the literal disjoint union of its blocks. -/
noncomputable def sigmaDualTribesFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    Finset (Finset (Σ i, Fin (k i))) :=
  Finset.univ.filter fun S ↦ ∀ i, (blockFiber S i).Nonempty

@[simp] lemma mem_sigmaDualTribesFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (S : Finset (Σ i, Fin (k i))) :
    S ∈ sigmaDualTribesFamily k ↔ ∀ i, (blockFiber S i).Nonempty := by
  simp [sigmaDualTribesFamily]

lemma sigmaDualTribesFamily_monotone
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    IsUpperSet (↑(sigmaDualTribesFamily k) : Set (Finset (Σ i, Fin (k i)))) := by
  intro S T hST hS
  simp only [Finset.mem_coe, mem_sigmaDualTribesFamily] at hS ⊢
  intro i
  obtain ⟨x, hx⟩ := hS i
  exact ⟨x, (mem_blockFiber T i x).2 (hST ((mem_blockFiber S i x).1 hx))⟩

lemma cubeWeight_assembleBlocks
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (p : ℝ) (f : ∀ i, Finset (Fin (k i))) :
    cubeWeight p (assembleBlocks f) = ∏ i, cubeWeight p (f i) := by
  classical
  unfold cubeWeight assembleBlocks
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro x _
  simp

noncomputable def sigmaDualTribesConfigEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    {S : Finset (Σ i, Fin (k i)) // S ∈ sigmaDualTribesFamily k} ≃
      (∀ i, {T : Finset (Fin (k i)) // T.Nonempty}) where
  toFun S i := ⟨blockFiber S.1 i, (mem_sigmaDualTribesFamily k S.1).1 S.2 i⟩
  invFun f := ⟨assembleBlocks (fun i ↦ (f i).1), by
    rw [mem_sigmaDualTribesFamily]
    intro i
    simpa using (f i).2⟩
  left_inv S := by
    apply Subtype.ext
    exact assembleBlocks_blockFiber S.1
  right_inv f := by
    funext i
    apply Subtype.ext
    exact blockFiber_assembleBlocks (fun i ↦ (f i).1) i

noncomputable def sigmaDualTribesMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) : ℝ :=
  ∑ S ∈ sigmaDualTribesFamily k, cubeWeight p S

/-- Exact Bernoulli measure of the disjoint-block family. -/
lemma sigmaDualTribesMeasure_formula
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) :
    sigmaDualTribesMeasure k p = dualTribesMeasureFormula k p := by
  classical
  calc
    sigmaDualTribesMeasure k p =
        ∑ S : {S : Finset (Σ i, Fin (k i)) // S ∈ sigmaDualTribesFamily k},
          cubeWeight p S.1 := by
      unfold sigmaDualTribesMeasure
      exact Finset.sum_subtype _ (fun _ ↦ Iff.rfl) _
    _ = ∑ config : ∀ i, {T : Finset (Fin (k i)) // T.Nonempty},
          ∏ i, cubeWeight p (config i).1 := by
      apply Fintype.sum_equiv (sigmaDualTribesConfigEquiv k)
      intro S
      rw [← cubeWeight_assembleBlocks]
      congr 1
      exact (assembleBlocks_blockFiber S.1).symm
    _ = dualTribesProductMeasure k p :=
      (dualTribesProductMeasure_eq_global_sum k p).symm
    _ = dualTribesMeasureFormula k p := by
      rw [dualTribesProductMeasure_formula]
      rfl

noncomputable def boundaryCountOn
    {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (S : Finset α) : ℕ :=
  (Finset.univ.filter fun x : α ↦ Xor' (S ∈ F) (symmDiff S {x} ∈ F)).card

noncomputable def edgeBoundaryOn
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (F : Finset (Finset α)) : ℝ :=
  ∑ S : Finset α, cubeWeight p S * boundaryCountOn F S

noncomputable instance fintypeNeSubtype
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : Fintype {j : ι // j ≠ i} :=
  Fintype.ofFinset (Finset.univ.erase i) (by
    intro x
    change (x ∈ (Finset.univ.erase i : Finset ι) ↔ x ≠ i)
    simp)

/-- A lower-side configuration: exactly the distinguished block is empty. -/
abbrev LowerConfig
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :=
  Σ i : ι, ∀ j : {j : ι // j ≠ i},
    {T : Finset (Fin (k j.1)) // T.Nonempty}

noncomputable def lowerSet
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (c : LowerConfig k) : Finset (Σ i, Fin (k i)) :=
  assembleBlocks fun j ↦ if h : j = c.1 then ∅ else (c.2 ⟨j, h⟩).1

lemma blockFiber_lowerSet_eq_empty
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (c : LowerConfig k) : blockFiber (lowerSet c) c.1 = ∅ := by
  simp [lowerSet]

lemma blockFiber_lowerSet_ne
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (c : LowerConfig k) (j : ι) (hj : j ≠ c.1) :
    blockFiber (lowerSet c) j = (c.2 ⟨j, hj⟩).1 := by
  simp [lowerSet, hj]

lemma lowerSet_not_mem
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (c : LowerConfig k) : lowerSet c ∉ sigmaDualTribesFamily k := by
  rw [mem_sigmaDualTribesFamily]
  push_neg
  exact ⟨c.1, by simp [blockFiber_lowerSet_eq_empty]⟩

lemma lowerSet_injective
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) : Function.Injective (lowerSet (k := k)) := by
  intro c d hcd
  have hindex : c.1 = d.1 := by
    by_contra hne
    have hdnon : (blockFiber (lowerSet d) c.1).Nonempty := by
      rw [blockFiber_lowerSet_ne d c.1 hne]
      exact (d.2 ⟨c.1, hne⟩).2
    have hcempty : blockFiber (lowerSet c) c.1 = ∅ := blockFiber_lowerSet_eq_empty c
    rw [← hcd, hcempty] at hdnon
    exact Finset.not_nonempty_empty hdnon
  cases c with
  | mk ci cf =>
    cases d with
    | mk di df =>
      dsimp at hindex
      subst di
      congr
      funext j
      apply Subtype.ext
      have hfb := congrArg (fun S ↦ blockFiber S j.1) hcd
      simpa [blockFiber_lowerSet_ne, j.2] using hfb

lemma lowerSet_boundaryCount_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (c : LowerConfig k) :
    k c.1 ≤ boundaryCountOn (sigmaDualTribesFamily k) (lowerSet c) := by
  classical
  unfold boundaryCountOn
  let emb : Fin (k c.1) ↪ (Σ i, Fin (k i)) :=
    ⟨fun x ↦ Sigma.mk c.1 x, by
      intro x y h
      cases h
      rfl⟩
  calc
    k c.1 = #((Finset.univ : Finset (Fin (k c.1))).map emb) := by simp
    _ ≤ #{x | Xor' (lowerSet c ∈ sigmaDualTribesFamily k)
        (symmDiff (lowerSet c) {x} ∈ sigmaDualTribesFamily k)} := by
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨x, _, rfl⟩ := hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [xor_def]
      apply Or.inr
      refine ⟨?_, lowerSet_not_mem c⟩
      rw [mem_sigmaDualTribesFamily]
      intro j
      by_cases hj : j = c.1
      · subst j
        refine ⟨x, ?_⟩
        rw [mem_blockFiber]
        dsimp [emb]
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        apply Or.inr
        refine ⟨trivial, ?_⟩
        intro hxS
        have hxFiber : x ∈ blockFiber (lowerSet c) c.1 :=
          (mem_blockFiber (lowerSet c) c.1 x).2 hxS
        rw [blockFiber_lowerSet_eq_empty] at hxFiber
        simp at hxFiber
      · obtain ⟨y, hy⟩ := (c.2 ⟨j, hj⟩).2
        refine ⟨y, ?_⟩
        rw [mem_blockFiber]
        have hyS : Sigma.mk j y ∈ lowerSet c := by
          rw [← mem_blockFiber]
          simpa [blockFiber_lowerSet_ne c j hj] using hy
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        exact Or.inl ⟨hyS, by
          intro heq
          exact hj (congrArg Sigma.fst heq)⟩

lemma cubeWeight_lowerSet
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
  (p : ℝ) (c : LowerConfig k) :
    cubeWeight p (lowerSet c) =
      (1 - p) ^ k c.1 * ∏ j : {j : ι // j ≠ c.1}, cubeWeight p (c.2 j).1 := by
  classical
  let f : ∀ j, Finset (Fin (k j)) :=
    fun j ↦ if h : j = c.1 then ∅ else (c.2 ⟨j, h⟩).1
  change cubeWeight p (assembleBlocks f) = _
  rw [cubeWeight_assembleBlocks]
  calc
    (∏ j, cubeWeight p (f j)) = cubeWeight p (f c.1) *
        ∏ j ∈ (Finset.univ.erase c.1), cubeWeight p (f j) :=
      (Finset.mul_prod_erase (Finset.univ : Finset ι)
        (fun j ↦ cubeWeight p (f j)) (Finset.mem_univ c.1)).symm
    _ = (1 - p) ^ k c.1 *
        ∏ j : {j : ι // j ≠ c.1}, cubeWeight p (c.2 j).1 := by
      rw [Finset.prod_subtype (p := fun j ↦ j ≠ c.1)
        (Finset.univ.erase c.1) (by intro j; simp)]
      congr 1
      · simp [f, cubeWeight_eq_card]
      · apply Finset.prod_congr rfl
        intro j _
        have hne : j.1 ≠ c.1 := j.2
        simp [f, hne]

lemma sum_nonempty_local_weights {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ T : {T : Finset α // T.Nonempty}, cubeWeight p T.1 =
      1 - (1 - p) ^ Fintype.card α :=
  sum_cubeWeight_nonempty_subtype p

lemma sum_lower_weights
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) (p : ℝ) :
    ∑ c : LowerConfig k, cubeWeight p (lowerSet c) * (k c.1 : ℝ) =
      (1 - p) * dualTribesInfluenceFormula k p := by
  classical
  rw [Fintype.sum_sigma]
  unfold dualTribesInfluenceFormula
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hprod :
      (∑ f : ∀ j : {j : ι // j ≠ i},
          {T : Finset (Fin (k j.1)) // T.Nonempty},
        ∏ j, cubeWeight p (f j).1) =
        ∏ j : {j : ι // j ≠ i}, blockHit (k j.1) p := by
    calc
      (∑ f : ∀ j : {j : ι // j ≠ i},
          {T : Finset (Fin (k j.1)) // T.Nonempty},
          ∏ j, cubeWeight p (f j).1) =
          dualTribesProductMeasure (fun j : {j : ι // j ≠ i} ↦ k j.1) p :=
        (dualTribesProductMeasure_eq_global_sum
          (fun j : {j : ι // j ≠ i} ↦ k j.1) p).symm
      _ = ∏ j : {j : ι // j ≠ i}, blockHit (k j.1) p := by
        rw [dualTribesProductMeasure_formula]
        rfl
  simp_rw [cubeWeight_lowerSet]
  rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]
  change (((1 - p) ^ k i *
      (∑ f : ∀ j : {j : ι // j ≠ i},
        {T : Finset (Fin (k j.1)) // T.Nonempty},
        ∏ j, cubeWeight p (f j).1)) * (k i : ℝ)) = _
  rw [hprod]
  rw [Finset.prod_subtype (p := fun x ↦ x ≠ i) (F := fintypeNeSubtype i)
    (Finset.univ.erase i) (by intro x; simp)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hk i))
  simp [hm, pow_succ]
  ring

/-- The lower endpoints of pivotal edges alone give `(1-p)` times the paper's influence. -/
lemma edgeBoundaryOn_sigmaDualTribes_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    (1 - p) * dualTribesInfluenceFormula k p ≤
      edgeBoundaryOn p (sigmaDualTribesFamily k) := by
  classical
  rw [← sum_lower_weights k hk p]
  unfold edgeBoundaryOn
  let e : LowerConfig k → Finset (Σ i, Fin (k i)) := lowerSet
  let g : Finset (Σ i, Fin (k i)) → ℝ := fun S ↦
    if h : S ∈ Set.range e then
      cubeWeight p S * (k (Classical.choose h).1 : ℝ)
    else 0
  have he : Function.Injective e := lowerSet_injective hk
  have hsum :
      (∑ c : LowerConfig k, cubeWeight p (lowerSet c) * (k c.1 : ℝ)) =
        ∑ S : Finset (Σ i, Fin (k i)), g S := by
    apply Fintype.sum_of_injective e he
    · intro S hS
      dsimp [g]
      rw [dif_neg hS]
    · intro c
      simp only [g]
      have hrange : e c ∈ Set.range e := ⟨c, rfl⟩
      rw [dif_pos hrange]
      congr 2
      have hchoose : e (Classical.choose hrange) = e c := Classical.choose_spec hrange
      exact congrArg (fun z : LowerConfig k ↦ k z.1) (he hchoose).symm
  rw [hsum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : S ∈ Set.range e
  · let c : LowerConfig k := Classical.choose hS
    have hc : e c = S := Classical.choose_spec hS
    have hg : g S = cubeWeight p S * (k c.1 : ℝ) := by
      dsimp [g]
      rw [dif_pos hS]
    rw [hg]
    have hcount := lowerSet_boundaryCount_ge c
    have hcountNat : k c.1 ≤
        boundaryCountOn (sigmaDualTribesFamily k) S := by
      rw [← hc]
      exact hcount
    have hcountS : (k c.1 : ℝ) ≤
        boundaryCountOn (sigmaDualTribesFamily k) S := by
      exact_mod_cast hcountNat
    exact mul_le_mul_of_nonneg_left hcountS (by
      unfold cubeWeight
      apply Finset.prod_nonneg
      intro x _
      split <;> linarith)
  · have hg : g S = 0 := by
      dsimp [g]
      rw [dif_neg hS]
    rw [hg]
    exact mul_nonneg (by
      unfold cubeWeight
      apply Finset.prod_nonneg
      intro x _
      split <;> linarith) (Nat.cast_nonneg _)

section Transport

noncomputable def transportFamily
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α)) : Finset (Finset β) :=
  F.map e.finsetCongr.toEmbedding

@[simp] lemma mem_transportFamily_map
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α)) (S : Finset α) :
    e.finsetCongr S ∈ transportFamily e F ↔ S ∈ F := by
  unfold transportFamily
  rw [Finset.mem_map]
  constructor
  · rintro ⟨T, hT, heq⟩
    have : T = S := e.finsetCongr.injective heq
    simpa [this] using hT
  · intro hS
    exact ⟨S, hS, rfl⟩

lemma finsetCongr_symmDiff
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (S T : Finset α) :
    e.finsetCongr (symmDiff S T) = symmDiff (e.finsetCongr S) (e.finsetCongr T) := by
  ext y
  simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Finset.mem_symmDiff]

@[simp] lemma finsetCongr_singleton
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x : α) :
    e.finsetCongr ({x} : Finset α) = {e x} := by
  ext y
  simp

lemma transportFamily_monotone
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α))
    (hF : IsUpperSet (↑F : Set (Finset α))) :
    IsUpperSet (↑(transportFamily e F) : Set (Finset β)) := by
  intro S T hST hS
  obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_map.1 hS
  let T₀ := e.symm.finsetCongr T
  have hsub : S₀ ⊆ T₀ := by
    intro x hx
    have : e x ∈ T := hST (by simpa using hx)
    simpa [T₀] using this
  have hT₀ : T₀ ∈ F := hF hsub hS₀
  have heT : e.finsetCongr T₀ = T := by
    ext y
    simp [T₀]
  rw [← heT]
  exact (mem_transportFamily_map e F T₀).2 hT₀

lemma cubeWeight_finsetCongr
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (p : ℝ) (S : Finset α) :
    cubeWeight p (e.finsetCongr S) = cubeWeight p S := by
  simp only [cubeWeight_eq_card, Equiv.finsetCongr_apply, Finset.card_map,
    Fintype.card_congr e]

lemma boundaryCountOn_transport
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α)) (S : Finset α) :
    boundaryCountOn (transportFamily e F) (e.finsetCongr S) = boundaryCountOn F S := by
  classical
  unfold boundaryCountOn
  let A := (Finset.univ : Finset α).filter fun x ↦
    Xor' (S ∈ F) (symmDiff S {x} ∈ F)
  let B := (Finset.univ : Finset β).filter fun y ↦
    Xor' (e.finsetCongr S ∈ transportFamily e F)
      (symmDiff (e.finsetCongr S) {y} ∈ transportFamily e F)
  have hmap : A.map e.toEmbedding = B := by
    ext y
    simp only [A, B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_transportFamily_map]
      change Xor' (S ∈ F)
        (symmDiff (e.finsetCongr S) {e x} ∈ transportFamily e F)
      have ht : symmDiff (e.finsetCongr S) {e x} =
          e.finsetCongr (symmDiff S {x}) := by
        rw [finsetCongr_symmDiff, finsetCongr_singleton]
      rw [ht, mem_transportFamily_map]
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, by simp⟩
      have hy' : Xor' (e.finsetCongr S ∈ transportFamily e F)
          (symmDiff (e.finsetCongr S) {e (e.symm y)} ∈ transportFamily e F) := by
        simpa using hy
      rw [mem_transportFamily_map] at hy'
      have ht : symmDiff (e.finsetCongr S) {e (e.symm y)} =
          e.finsetCongr (symmDiff S {e.symm y}) := by
        rw [finsetCongr_symmDiff, finsetCongr_singleton]
      rw [ht, mem_transportFamily_map] at hy'
      exact hy'
  change #B = #A
  rw [← hmap, Finset.card_map]

lemma edgeBoundaryOn_transport
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (p : ℝ) (F : Finset (Finset α)) :
    edgeBoundaryOn p (transportFamily e F) = edgeBoundaryOn p F := by
  unfold edgeBoundaryOn
  symm
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  rw [cubeWeight_finsetCongr, boundaryCountOn_transport]

end Transport

noncomputable def sigmaToFin
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    (Σ i, Fin (k i)) ≃ Fin (Fintype.card (Σ i, Fin (k i))) :=
  Fintype.equivFin _

noncomputable def finDualTribesFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    Finset (Finset (Fin (Fintype.card (Σ i, Fin (k i))))) :=
  transportFamily (sigmaToFin k) (sigmaDualTribesFamily k)

lemma mu_sigmaToFin
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (p : ℝ) (S : Finset (Σ i, Fin (k i))) :
    μ p ((sigmaToFin k).finsetCongr S) = cubeWeight p S := by
  unfold μ Mathoverflow10799.μ
  rw [cubeWeight_eq_card]
  simp only [Equiv.finsetCongr_apply, Finset.card_map]

lemma μFamily_finDualTribes_formula
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (p : ℝ) :
    μFamily p (finDualTribesFamily k) = dualTribesMeasureFormula k p := by
  classical
  calc
    μFamily p (finDualTribesFamily k) =
        ∑ S ∈ sigmaDualTribesFamily k, μ p ((sigmaToFin k).finsetCongr S) := by
      unfold μFamily Mathoverflow10799.μFamily finDualTribesFamily transportFamily
      rw [Finset.sum_map]
      rfl
    _ = sigmaDualTribesMeasure k p := by
      unfold sigmaDualTribesMeasure
      apply Finset.sum_congr rfl
      intro S _
      rw [mu_sigmaToFin]
    _ = dualTribesMeasureFormula k p := sigmaDualTribesMeasure_formula k p

lemma finDualTribesFamily_monotone
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    IsMonotoneIncreasing (finDualTribesFamily k) :=
  transportFamily_monotone (sigmaToFin k) _ (sigmaDualTribesFamily_monotone k)

lemma edgeBoundary_eq_edgeBoundaryOn {n : ℕ} (p : ℝ)
    (F : Finset (Finset (Fin n))) :
    edgeBoundary n p F = edgeBoundaryOn p F := by
  unfold edgeBoundary Mathoverflow10799.edgeBoundary edgeBoundaryOn
  unfold Mathoverflow10799.boundaryCount boundaryCountOn
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  unfold Mathoverflow10799.μ
  rw [cubeWeight_eq_card]
  simp

lemma edgeBoundary_finDualTribes_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    (1 - p) * dualTribesInfluenceFormula k p ≤
      edgeBoundary (Fintype.card (Σ i, Fin (k i))) p (finDualTribesFamily k) := by
  unfold finDualTribesFamily
  rw [edgeBoundary_eq_edgeBoundaryOn,
    edgeBoundaryOn_transport (sigmaToFin k)]
  exact edgeBoundaryOn_sigmaDualTribes_lower_bound k hk hp hp₁

section LambdaFormulas

noncomputable def pOfLambda (lam : ℝ) : ℝ := 1 - Real.exp (-lam)

lemma one_sub_pOfLambda (lam : ℝ) : 1 - pOfLambda lam = Real.exp (-lam) := by
  simp [pOfLambda]

lemma pOfLambda_pos {lam : ℝ} (hlam : 0 < lam) : 0 < pOfLambda lam := by
  unfold pOfLambda
  exact sub_pos.mpr (by simpa using Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlam))

lemma pOfLambda_lt_one (lam : ℝ) : pOfLambda lam < 1 := by
  unfold pOfLambda
  linarith [Real.exp_pos (-lam)]

lemma blockHit_pOfLambda (k : ℕ) (lam : ℝ) :
    blockHit k (pOfLambda lam) = 1 - Real.exp (-(k : ℝ) * lam) := by
  unfold blockHit
  rw [one_sub_pOfLambda, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma blockHit_pOfLambda_pos {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 < lam) :
    0 < blockHit k (pOfLambda lam) := by
  rw [blockHit_pOfLambda]
  apply sub_pos.mpr
  rw [Real.exp_lt_one_iff]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

lemma ell_blockHit (k : ℕ) (lam : ℝ) :
    ell ((k : ℝ) * lam) = Real.log (1 / blockHit k (pOfLambda lam)) := by
  rw [blockHit_pOfLambda]
  unfold ell
  congr 3
  ring

lemma speed_mul_blockHit_exp {x : ℝ} (hx : 0 < x) :
    speed x * (1 - Real.exp (-x)) = x * Real.exp (-x) := by
  have hden : Real.exp x - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold speed
  field_simp [hden]
  nlinarith

lemma speed_block_identity {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 < lam) :
    lam * Real.exp (-lam) * ((k : ℝ) * Real.exp (-lam) ^ (k - 1)) =
      speed ((k : ℝ) * lam) * blockHit k (pOfLambda lam) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [blockHit_pOfLambda]
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  have hepow : Real.exp (-lam) ^ m = Real.exp (-(m : ℝ) * lam) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hcombine : Real.exp (-lam) * Real.exp (-(m : ℝ) * lam) =
      Real.exp (-((m : ℝ) + 1) * lam) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hneg : -((m : ℝ) + 1) * lam = -(((m : ℝ) + 1) * lam) := by ring
  rw [hepow, hneg, speed_mul_blockHit_exp (by positivity)]
  calc
    lam * Real.exp (-lam) * (((m : ℝ) + 1) * Real.exp (-(m : ℝ) * lam)) =
        ((m : ℝ) + 1) * lam *
          (Real.exp (-lam) * Real.exp (-(m : ℝ) * lam)) := by ring
    _ = ((m : ℝ) + 1) * lam * Real.exp (-(((m : ℝ) + 1) * lam)) := by
      rw [hcombine, hneg]

lemma lambda_influence_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) {lam : ℝ} (hlam : 0 < lam) :
    lam * Real.exp (-lam) * dualTribesInfluenceFormula k (pOfLambda lam) =
      dualTribesMeasureFormula k (pOfLambda lam) *
        ∑ i, speed ((k i : ℝ) * lam) := by
  classical
  unfold dualTribesInfluenceFormula dualTribesMeasureFormula
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_sub_pOfLambda]
  have hbi := speed_block_identity (hk i) hlam
  have hprod := Finset.mul_prod_erase (Finset.univ : Finset ι)
    (fun j ↦ blockHit (k j) (pOfLambda lam)) (Finset.mem_univ i)
  calc
    lam * Real.exp (-lam) *
        ((∏ j ∈ Finset.univ.erase i, blockHit (k j) (pOfLambda lam)) *
          ((k i : ℝ) * Real.exp (-lam) ^ (k i - 1))) =
        (∏ j ∈ Finset.univ.erase i, blockHit (k j) (pOfLambda lam)) *
          (lam * Real.exp (-lam) *
            ((k i : ℝ) * Real.exp (-lam) ^ (k i - 1))) := by ring
    _ = (∏ j ∈ Finset.univ.erase i, blockHit (k j) (pOfLambda lam)) *
          (speed ((k i : ℝ) * lam) * blockHit (k i) (pOfLambda lam)) := by rw [hbi]
    _ = (∏ j, blockHit (k j) (pOfLambda lam)) * speed ((k i : ℝ) * lam) := by
      rw [← hprod]
      ring

lemma log_measure_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    (hk : ∀ i, 0 < k i) {lam : ℝ} (hlam : 0 < lam) :
    Real.log (1 / dualTribesMeasureFormula k (pOfLambda lam)) =
      ∑ i, ell ((k i : ℝ) * lam) := by
  classical
  unfold dualTribesMeasureFormula
  rw [one_div, ← Finset.prod_inv_distrib, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ell_blockHit]
    simp [one_div]
  · intro i _
    exact inv_ne_zero (blockHit_pOfLambda_pos (hk i) hlam).ne'

noncomputable def lambdaOfP (p : ℝ) : ℝ := -Real.log (1 - p)

lemma pOfLambda_lambdaOfP {p : ℝ} (hp₁ : p < 1) :
    pOfLambda (lambdaOfP p) = p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp₁
  unfold pOfLambda lambdaOfP
  rw [neg_neg, Real.exp_log hq]
  ring

lemma lambdaOfP_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    0 < lambdaOfP p := by
  unfold lambdaOfP
  have hq0 : 0 < 1 - p := sub_pos.mpr hp₁
  have hq1 : 1 - p < 1 := by linarith
  exact neg_pos.mpr (Real.log_neg hq0 hq1)

lemma lambdaOfP_mono {a b : ℝ} (ha : a < 1) (hab : a ≤ b) (hb : b < 1) :
    lambdaOfP a ≤ lambdaOfP b := by
  unfold lambdaOfP
  apply neg_le_neg
  apply Real.log_le_log (sub_pos.mpr hb)
  linarith

/--
The analytic output of the scale-dense dual-tribes paper, stated in a form that directly refutes
the Formal Conjectures proposition.  The family, its measure, its boundary lower bound, and the
change of variables `p = 1-exp(-lam)` are all internal to this theorem.
-/
theorem not_FCClaim_of_dualTribes_lambda_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (lamS lamT : ℝ) (hLamS : 0 < lamS) (hLamST : lamS ≤ lamT)
    (hcard : 2 ≤ Fintype.card (Σ i, Fin (k i)))
    (hhalf : dualTribesMeasureFormula k (pOfLambda lamT) = 1 / 2)
    (hratio : pOfLambda lamT / pOfLambda lamS >
      1000 * Real.log (Fintype.card (Σ i, Fin (k i))))
    (hscale : ∀ lam, lamS ≤ lam → lam ≤ lamT →
      1100 * (∑ i, ell ((k i : ℝ) * lam)) <
        ∑ i, speed ((k i : ℝ) * lam))
    (hfactor : ∀ lam, lamS ≤ lam → lam ≤ lamT →
      1000 * lam < 1100 * pOfLambda lam) :
    ¬ FCClaim := by
  let n := Fintype.card (Σ i, Fin (k i))
  let F := finDualTribesFamily k
  let s := pOfLambda lamS
  let t := pOfLambda lamT
  have hs : 0 < s := pOfLambda_pos hLamS
  have hLamT : 0 < lamT := hLamS.trans_le hLamST
  have ht : t < 1 := pOfLambda_lt_one lamT
  have hst : s ≤ t := by
    unfold s t pOfLambda
    gcongr
  have hhalfF : μFamily t F = 1 / 2 := by
    simpa only [F, t] using (μFamily_finDualTribes_formula k (pOfLambda lamT)).trans hhalf
  apply not_FCClaim_of_scale_dense_bound n hcard F
    (finDualTribesFamily_monotone k) s t hs hst ht hhalfF hratio
  intro p hsp hpt
  let lam := lambdaOfP p
  have hp : 0 < p := hs.trans_le hsp
  have hp₁ : p < 1 := hpt.trans_lt ht
  have hlam : 0 < lam := lambdaOfP_pos hp hp₁
  have hplam : pOfLambda lam = p := pOfLambda_lambdaOfP hp₁
  have hlamS : lamS ≤ lam := by
    have hs1 : s < 1 := pOfLambda_lt_one lamS
    have hm := lambdaOfP_mono hs1 hsp hp₁
    simpa only [lam, s, lambdaOfP, one_sub_pOfLambda,
      Real.log_exp, neg_neg] using hm
  have hlamT : lam ≤ lamT := by
    have hm := lambdaOfP_mono hp₁ hpt ht
    simpa only [lam, t, lambdaOfP, one_sub_pOfLambda,
      Real.log_exp, neg_neg] using hm
  let m := dualTribesMeasureFormula k p
  let S : ℝ := ∑ i, ell ((k i : ℝ) * lam)
  let V : ℝ := ∑ i, speed ((k i : ℝ) * lam)
  let I := dualTribesInfluenceFormula k p
  let E := edgeBoundary n p F
  have hmpos : 0 < m := by
    unfold m dualTribesMeasureFormula
    apply Finset.prod_pos
    intro i _
    rw [← hplam]
    exact blockHit_pOfLambda_pos (hk i) hlam
  have hSpos : 0 < S := by
    unfold S
    let i0 : ι := Classical.choice (inferInstance : Nonempty ι)
    apply Finset.sum_pos'
    · intro i _
      exact (ell_pos (mul_pos (by exact_mod_cast hk i) hlam)).le
    · exact ⟨i0, Finset.mem_univ _,
        ell_pos (mul_pos (by exact_mod_cast hk i0) hlam)⟩
  have hSV : 1100 * S < V := by
    simpa only [S, V] using hscale lam hlamS hlamT
  have hfac : 1000 * lam < 1100 * p := by
    simpa only [hplam] using hfactor lam hlamS hlamT
  have hcore : 1000 * lam * S < p * V := by
    calc
      1000 * lam * S < (1100 * p) * S :=
        mul_lt_mul_of_pos_right hfac hSpos
      _ = p * (1100 * S) := by ring
      _ < p * V := mul_lt_mul_of_pos_left hSV hp
  have hinfluence : lam * (1 - p) * I = m * V := by
    have hid := lambda_influence_identity k hk hlam
    rw [hplam] at hid
    have hq : 1 - p = Real.exp (-lam) := by
      rw [← hplam, one_sub_pOfLambda]
    rw [hq]
    simpa only [m, V, I] using hid
  have hboundary : (1 - p) * I ≤ E := by
    simpa only [n, F, I, E] using
      edgeBoundary_finDualTribes_lower_bound k hk hp.le hp₁.le
  have hlog : Real.log (1 / m) = S := by
    have hid := log_measure_identity k hk hlam
    rw [hplam] at hid
    simpa only [m, S] using hid
  rw [μFamily_finDualTribes_formula]
  change 1000 * m * Real.log (1 / m) < p * E
  rw [hlog]
  have hscaled : lam * (1000 * m * S) < lam * (p * E) := by
    calc
      lam * (1000 * m * S) = m * (1000 * lam * S) := by ring
      _ < m * (p * V) := mul_lt_mul_of_pos_left hcore hmpos
      _ = p * (m * V) := by ring
      _ = p * (lam * (1 - p) * I) := by rw [hinfluence]
      _ = p * (lam * ((1 - p) * I)) := by ring
      _ ≤ p * (lam * E) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hboundary hlam.le) hp.le
      _ = lam * (p * E) := by ring
  exact lt_of_mul_lt_mul_left hscaled hlam.le

section IntegralGeometricScales

/-!
Choosing `r = (N+1)/N` lets us absorb every denominator into the initial block size.
Thus this is a genuine finite family with integer block sizes and multiplicities, with no
`floor`/`ceil` error terms.
-/

def geomBlockSize (N J j : ℕ) : ℕ := N ^ (J - j) * (N + 1) ^ j

def geomMultiplicity (D N J j : ℕ) : ℕ :=
  N ^ (D * (J - j)) * (N + 1) ^ (D * j)

abbrev GeomIndex (D N J : ℕ) :=
  Σ j : Fin (J + 1), Fin (geomMultiplicity D N J j)

def geomSizes (D N J : ℕ) : GeomIndex D N J → ℕ :=
  fun i ↦ geomBlockSize N J i.1

noncomputable def geomRatio (N : ℕ) : ℝ := (N + 1 : ℝ) / N

lemma geomRatio_gt_one {N : ℕ} (hN : 0 < N) : 1 < geomRatio N := by
  unfold geomRatio
  rw [one_lt_div (by exact_mod_cast hN)]
  norm_num

lemma geomBlockSize_pos {N J j : ℕ} (hN : 0 < N) :
    0 < geomBlockSize N J j := by
  unfold geomBlockSize
  positivity

lemma geomMultiplicity_pos {D N J j : ℕ} (hN : 0 < N) :
    0 < geomMultiplicity D N J j := by
  unfold geomMultiplicity
  positivity

lemma geomBlockSize_cast {N J : ℕ} (hN : 0 < N) (j : Fin (J + 1)) :
    (geomBlockSize N J j : ℝ) =
      (N : ℝ) ^ J * geomRatio N ^ (j : ℕ) := by
  have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.mp j.isLt
  have hadd : J - (j : ℕ) + (j : ℕ) = J := Nat.sub_add_cancel hj
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold geomBlockSize geomRatio
  push_cast
  rw [div_pow]
  field_simp [hNR]
  rw [← pow_add, hadd]

lemma geomMultiplicity_cast {D N J : ℕ} (hN : 0 < N) (j : Fin (J + 1)) :
    (geomMultiplicity D N J j : ℝ) =
      (N : ℝ) ^ (D * J) * (geomRatio N ^ D) ^ (j : ℕ) := by
  have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.mp j.isLt
  have hadd : D * (J - (j : ℕ)) + D * (j : ℕ) = D * J := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold geomMultiplicity geomRatio
  push_cast
  rw [← pow_mul, div_pow]
  field_simp [hNR]
  rw [← pow_add, hadd]

lemma sum_geomIndex {D N J : ℕ} (f : Fin (J + 1) → ℝ) :
    (∑ i : GeomIndex D N J, f i.1) =
      ∑ j : Fin (J + 1), (geomMultiplicity D N J j : ℝ) * f j := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp

lemma sum_fin_eq_range {J : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin (J + 1), f j) = ∑ j ∈ Finset.range (J + 1), f j := by
  exact Fin.sum_univ_eq_sum_range f (J + 1)

lemma geom_ell_sum_eq_scaleS {D N J : ℕ} (hN : 0 < N) (lam : ℝ) :
    (∑ i : GeomIndex D N J, ell ((geomSizes D N J i : ℝ) * lam)) =
      (N : ℝ) ^ (D * J) *
        scaleS D J (geomRatio N) ((N : ℝ) ^ J * lam) := by
  unfold geomSizes
  change (∑ i : GeomIndex D N J,
    (fun j : Fin (J + 1) ↦ ell ((geomBlockSize N J j : ℝ) * lam)) i.1) = _
  calc
    _ = ∑ j : Fin (J + 1), (geomMultiplicity D N J j : ℝ) *
        ell ((geomBlockSize N J j : ℝ) * lam) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      simp
    _ = (N : ℝ) ^ (D * J) *
        scaleS D J (geomRatio N) ((N : ℝ) ^ J * lam) := by
      unfold scaleS
      rw [Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ (geomMultiplicity D N J j : ℝ) *
          ell ((geomBlockSize N J j : ℝ) * lam)) (J + 1)]
      apply Finset.sum_congr rfl
      intro j hj
      let jf : Fin (J + 1) := ⟨j, by simpa using hj⟩
      rw [show (geomMultiplicity D N J jf : ℝ) =
          (N : ℝ) ^ (D * J) * (geomRatio N ^ D) ^ j by
            exact geomMultiplicity_cast hN jf]
      rw [show (geomBlockSize N J jf : ℝ) =
          (N : ℝ) ^ J * geomRatio N ^ j by
            exact geomBlockSize_cast hN jf]
      simp only [pow_mul]
      have harg : (N : ℝ) ^ J * geomRatio N ^ j * lam =
          (N : ℝ) ^ J * lam * geomRatio N ^ j := by ring
      rw [harg]
      ring

lemma geom_speed_sum_eq_scaleV {D N J : ℕ} (hN : 0 < N) (lam : ℝ) :
    (∑ i : GeomIndex D N J, speed ((geomSizes D N J i : ℝ) * lam)) =
      (N : ℝ) ^ (D * J) *
        scaleV D J (geomRatio N) ((N : ℝ) ^ J * lam) := by
  unfold geomSizes
  change (∑ i : GeomIndex D N J,
    (fun j : Fin (J + 1) ↦ speed ((geomBlockSize N J j : ℝ) * lam)) i.1) = _
  calc
    _ = ∑ j : Fin (J + 1), (geomMultiplicity D N J j : ℝ) *
        speed ((geomBlockSize N J j : ℝ) * lam) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      simp
    _ = (N : ℝ) ^ (D * J) *
        scaleV D J (geomRatio N) ((N : ℝ) ^ J * lam) := by
      unfold scaleV
      rw [Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ (geomMultiplicity D N J j : ℝ) *
          speed ((geomBlockSize N J j : ℝ) * lam)) (J + 1)]
      apply Finset.sum_congr rfl
      intro j hj
      let jf : Fin (J + 1) := ⟨j, by simpa using hj⟩
      rw [show (geomMultiplicity D N J jf : ℝ) =
          (N : ℝ) ^ (D * J) * (geomRatio N ^ D) ^ j by
            exact geomMultiplicity_cast hN jf]
      rw [show (geomBlockSize N J jf : ℝ) =
          (N : ℝ) ^ J * geomRatio N ^ j by
            exact geomBlockSize_cast hN jf]
      simp only [pow_mul]
      have harg : (N : ℝ) ^ J * geomRatio N ^ j * lam =
          (N : ℝ) ^ J * lam * geomRatio N ^ j := by ring
      rw [harg]
      ring

lemma geom_scale_inequality
    {D N J : ℕ} (hD : 0 < D) (hN : 0 < N) {Z lam : ℝ}
    (hlam : 0 < lam) (hZ : Real.log 2 ≤ Z)
    (hlast : Z ≤ (N : ℝ) ^ J * lam * geomRatio N ^ J)
    (hgap :
      (geomRatio N ^ D) * (geomRatio N - 1) * 1100 +
          (geomRatio N ^ D) *
            (2 * Real.exp (-(geomRatio N - 1) * Z)) <
        geomRatio N ^ D - 1) :
    1100 * (∑ i : GeomIndex D N J,
        ell ((geomSizes D N J i : ℝ) * lam)) <
      ∑ i : GeomIndex D N J,
        speed ((geomSizes D N J i : ℝ) * lam) := by
  rw [geom_ell_sum_eq_scaleS hN, geom_speed_sum_eq_scaleV hN]
  have hA : 0 < (N : ℝ) ^ (D * J) := by positivity
  have hs := scale_ratio_gt (D := D) (J := J)
    (r := geomRatio N) (y := (N : ℝ) ^ J * lam) (Z := Z) (c := 1100)
    hD (geomRatio_gt_one hN) (by positivity) hZ hlast hgap
  nlinarith

lemma continuous_dualTribes_lambda
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    Continuous (fun lam ↦ dualTribesMeasureFormula k (pOfLambda lam)) := by
  unfold dualTribesMeasureFormula blockHit pOfLambda
  apply continuous_finset_prod
  intro i _
  fun_prop

lemma exists_lambda_measure_half
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ)
    {a b : ℝ} (hab : a ≤ b)
    (ha : dualTribesMeasureFormula k (pOfLambda a) ≤ 1 / 2)
    (hb : 1 / 2 ≤ dualTribesMeasureFormula k (pOfLambda b)) :
    ∃ lam ∈ Set.Icc a b,
      dualTribesMeasureFormula k (pOfLambda lam) = 1 / 2 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc
      (dualTribesMeasureFormula k (pOfLambda a))
      (dualTribesMeasureFormula k (pOfLambda b)) := ⟨ha, hb⟩
  obtain ⟨lam, hlam, heq⟩ :=
    intermediate_value_Icc hab (continuous_dualTribes_lambda k).continuousOn hmem
  exact ⟨lam, hlam, heq⟩

lemma pOfLambda_mono {a b : ℝ} (hab : a ≤ b) :
    pOfLambda a ≤ pOfLambda b := by
  unfold pOfLambda
  gcongr

lemma measure_le_half_of_log_ge_one {m : ℝ} (hm : 0 < m)
    (hlog : 1 ≤ Real.log (1 / m)) : m ≤ 1 / 2 := by
  have hexp : Real.exp 1 ≤ 1 / m := by
    calc
      Real.exp 1 ≤ Real.exp (Real.log (1 / m)) := Real.exp_le_exp.mpr hlog
      _ = 1 / m := Real.exp_log (one_div_pos.mpr hm)
  have htwo : (2 : ℝ) < 1 / m := Real.exp_one_gt_two.trans_le hexp
  have hmul : 2 * m < 1 := (lt_div_iff₀ hm).1 htwo
  nlinarith

lemma measure_ge_half_of_log_le_log_two {m : ℝ} (hm : 0 < m)
    (hlog : Real.log (1 / m) ≤ Real.log 2) : 1 / 2 ≤ m := by
  have hexp : 1 / m ≤ (2 : ℝ) := by
    calc
      1 / m = Real.exp (Real.log (1 / m)) :=
        (Real.exp_log (one_div_pos.mpr hm)).symm
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = 2 := Real.exp_log (by norm_num)
  have hmul : 1 ≤ 2 * m := (div_le_iff₀ hm).1 hexp
  nlinarith

lemma scaleS_lower_base {D J : ℕ} {r Z A : ℝ}
    (hr : 0 < r) (hZ : Real.log 2 ≤ Z) (hA : 0 ≤ A)
    (hAZ : A * Real.exp (-Z) = 1) :
    1 ≤ A * scaleS D J r Z := by
  have hZpos : 0 < Z := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hZ
  have hterm : Real.exp (-Z) ≤ scaleS D J r Z := by
    unfold scaleS
    have hnonneg : ∀ j ∈ Finset.range (J + 1),
        0 ≤ (r ^ D) ^ j * ell (Z * r ^ j) := by
      intro j _
      exact mul_nonneg (pow_nonneg (pow_nonneg hr.le _) _)
        (ell_pos (mul_pos hZpos (pow_pos hr j))).le
    have hzero := Finset.single_le_sum hnonneg
      (by simp : 0 ∈ Finset.range (J + 1))
    have hzero' : ell Z ≤
        ∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j * ell (Z * r ^ j) := by
      simpa using hzero
    exact (ell_bounds hZ).1.trans hzero'
  calc
    1 = A * Real.exp (-Z) := hAZ.symm
    _ ≤ A * scaleS D J r Z := mul_le_mul_of_nonneg_left hterm hA

lemma scaleS_upper_crude {D J : ℕ} {r Z : ℝ}
    (hr : 1 ≤ r) (hZ : Real.log 2 ≤ Z) :
    scaleS D J r (2 * Z) ≤
      (J + 1 : ℝ) * (r ^ D) ^ J * (2 * Real.exp (-(2 * Z))) := by
  have hZpos : 0 < Z := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hZ
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  unfold scaleS
  calc
    (∑ j ∈ Finset.range (J + 1), (r ^ D) ^ j * ell (2 * Z * r ^ j)) ≤
        ∑ _j ∈ Finset.range (J + 1),
          (r ^ D) ^ J * (2 * Real.exp (-(2 * Z))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjle : j ≤ J := by simpa using hj
      have hrpow : 1 ≤ r ^ j := one_le_pow₀ hr
      have hxlog : Real.log 2 ≤ 2 * Z * r ^ j := by
        calc
          Real.log 2 ≤ Z := hZ
          _ ≤ 2 * Z * r ^ j := by nlinarith
      have hRpow : (r ^ D) ^ j ≤ (r ^ D) ^ J := by
        exact pow_le_pow_right₀ (one_le_pow₀ hr) hjle
      have hexp : Real.exp (-(2 * Z * r ^ j)) ≤ Real.exp (-(2 * Z)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc
        (r ^ D) ^ j * ell (2 * Z * r ^ j) ≤
            (r ^ D) ^ j * (2 * Real.exp (-(2 * Z * r ^ j))) :=
          mul_le_mul_of_nonneg_left (ell_bounds hxlog).2
            (pow_nonneg (pow_nonneg hr0.le _) _)
        _ ≤ (r ^ D) ^ J * (2 * Real.exp (-(2 * Z))) := by
          gcongr
    _ = (J + 1 : ℝ) * (r ^ D) ^ J * (2 * Real.exp (-(2 * Z))) := by
      simp
      ring

lemma pOfLambda_lower {lam : ℝ} (hlam : 0 ≤ lam) :
    lam * Real.exp (-lam) ≤ pOfLambda lam := by
  have hmain := Real.add_one_le_exp lam
  have hpos := Real.exp_pos (-lam)
  have hinv : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold pOfLambda
  nlinarith [mul_le_mul_of_nonneg_right hmain hpos.le]

lemma factor_bound_of_small {lam : ℝ} (hlam : 0 < lam) (hsmall : lam ≤ 1 / 20) :
    1000 * lam < 1100 * pOfLambda lam := by
  have hexp : 19 / 20 ≤ Real.exp (-lam) := by
    calc
      (19 : ℝ) / 20 ≤ 1 - lam := by linarith
      _ ≤ Real.exp (-lam) := by
        linarith [Real.add_one_le_exp (-lam)]
  have hp := pOfLambda_lower hlam.le
  nlinarith

lemma geom_measure_low
    {D N J : ℕ} (hN : 0 < N) {Z : ℝ}
    (hZ : Real.log 2 ≤ Z)
    (hAZ : (N : ℝ) ^ (D * J) * Real.exp (-Z) = 1) :
    dualTribesMeasureFormula (geomSizes D N J)
        (pOfLambda (Z / (N : ℝ) ^ J)) ≤ 1 / 2 := by
  let lam := Z / (N : ℝ) ^ J
  let m := dualTribesMeasureFormula (geomSizes D N J) (pOfLambda lam)
  have hZpos : 0 < Z := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hZ
  have hK : 0 < (N : ℝ) ^ J := pow_pos (by exact_mod_cast hN) J
  have hlam : 0 < lam := div_pos hZpos hK
  have hm : 0 < m := by
    unfold m dualTribesMeasureFormula
    apply Finset.prod_pos
    intro i _
    exact blockHit_pOfLambda_pos (geomBlockSize_pos hN) hlam
  have hy : (N : ℝ) ^ J * lam = Z := by
    dsimp [lam]
    rw [mul_comm, div_mul_cancel₀ Z hK.ne']
  have hlog : Real.log (1 / m) =
      (N : ℝ) ^ (D * J) * scaleS D J (geomRatio N) Z := by
    have hid := log_measure_identity (geomSizes D N J)
      (fun i ↦ geomBlockSize_pos hN) hlam
    rw [geom_ell_sum_eq_scaleS hN] at hid
    rw [hy] at hid
    exact hid
  apply measure_le_half_of_log_ge_one hm
  rw [hlog]
  exact scaleS_lower_base (zero_lt_one.trans (geomRatio_gt_one hN)) hZ
    (by positivity) hAZ

lemma geom_measure_high
    {D N J : ℕ} (hN : 0 < N) {Z : ℝ}
    (hZ : Real.log 2 ≤ Z)
    (htail : (N : ℝ) ^ (D * J) *
        ((J + 1 : ℝ) * (geomRatio N ^ D) ^ J *
          (2 * Real.exp (-(2 * Z)))) ≤ Real.log 2) :
    1 / 2 ≤ dualTribesMeasureFormula (geomSizes D N J)
      (pOfLambda (2 * Z / (N : ℝ) ^ J)) := by
  let lam := 2 * Z / (N : ℝ) ^ J
  let m := dualTribesMeasureFormula (geomSizes D N J) (pOfLambda lam)
  have hZpos : 0 < Z := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hZ
  have hK : 0 < (N : ℝ) ^ J := pow_pos (by exact_mod_cast hN) J
  have hlam : 0 < lam := div_pos (by positivity) hK
  have hm : 0 < m := by
    unfold m dualTribesMeasureFormula
    apply Finset.prod_pos
    intro i _
    exact blockHit_pOfLambda_pos (geomBlockSize_pos hN) hlam
  have hy : (N : ℝ) ^ J * lam = 2 * Z := by
    dsimp [lam]
    rw [mul_comm, div_mul_cancel₀ (2 * Z) hK.ne']
  have hlog : Real.log (1 / m) =
      (N : ℝ) ^ (D * J) * scaleS D J (geomRatio N) (2 * Z) := by
    have hid := log_measure_identity (geomSizes D N J)
      (fun i ↦ geomBlockSize_pos hN) hlam
    rw [geom_ell_sum_eq_scaleS hN] at hid
    rw [hy] at hid
    exact hid
  apply measure_ge_half_of_log_le_log_two hm
  rw [hlog]
  exact (mul_le_mul_of_nonneg_left
    (scaleS_upper_crude (geomRatio_gt_one hN).le hZ)
    (by positivity)).trans htail

/--
A complete finite counterexample constructor from the paper's explicit endpoint estimates.
Unlike the preceding analytic bridge, this theorem fixes the actual integer block family:
`geomBlockSize` and `geomMultiplicity` are the denominator-cleared geometric scales.
-/
theorem not_FCClaim_of_integral_geometric_parameters
    {D N J : ℕ} (hD : 0 < D) (hN : 0 < N)
    {Z lamLo lamHi : ℝ}
    (hZ : Real.log 2 ≤ Z) (hLo : 0 < lamLo) (hLoHi : lamLo ≤ lamHi)
    (hstart : Z / ((N : ℝ) ^ J * geomRatio N ^ J) ≤ lamLo)
    (hgap :
      (geomRatio N ^ D) * (geomRatio N - 1) * 1100 +
          (geomRatio N ^ D) *
            (2 * Real.exp (-(geomRatio N - 1) * Z)) <
        geomRatio N ^ D - 1)
    (hlowMeasure :
      dualTribesMeasureFormula (geomSizes D N J) (pOfLambda lamLo) ≤ 1 / 2)
    (hhighMeasure :
      1 / 2 ≤ dualTribesMeasureFormula (geomSizes D N J) (pOfLambda lamHi))
    (hcard : 2 ≤ Fintype.card
      (Σ i : GeomIndex D N J, Fin (geomSizes D N J i)))
    (hratioLo : pOfLambda lamLo /
        pOfLambda (Z / ((N : ℝ) ^ J * geomRatio N ^ J)) >
      1000 * Real.log (Fintype.card
        (Σ i : GeomIndex D N J, Fin (geomSizes D N J i))))
    (hfactor : ∀ lam, 0 < lam → lam ≤ lamHi →
      1000 * lam < 1100 * pOfLambda lam) :
    ¬ FCClaim := by
  let lamS := Z / ((N : ℝ) ^ J * geomRatio N ^ J)
  have hZpos : 0 < Z := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hZ
  have hrpos : 0 < geomRatio N := zero_lt_one.trans (geomRatio_gt_one hN)
  have hden : 0 < (N : ℝ) ^ J * geomRatio N ^ J := by
    exact mul_pos (pow_pos (by exact_mod_cast hN) J) (pow_pos hrpos J)
  have hlamS : 0 < lamS := div_pos hZpos hden
  obtain ⟨lamT, hLamT, hhalf⟩ :=
    exists_lambda_measure_half (geomSizes D N J) hLoHi hlowMeasure hhighMeasure
  have hLamST : lamS ≤ lamT := hstart.trans hLamT.1
  let i0 : GeomIndex D N J :=
    ⟨⟨0, by omega⟩, ⟨0, geomMultiplicity_pos hN⟩⟩
  letI : Nonempty (GeomIndex D N J) := ⟨i0⟩
  apply not_FCClaim_of_dualTribes_lambda_bounds
    (geomSizes D N J) (fun i ↦ geomBlockSize_pos hN)
    lamS lamT hlamS hLamST hcard hhalf
  · calc
      pOfLambda lamT / pOfLambda lamS ≥ pOfLambda lamLo / pOfLambda lamS :=
        div_le_div_of_nonneg_right (pOfLambda_mono hLamT.1)
          (pOfLambda_pos hlamS).le
      _ > 1000 * Real.log (Fintype.card
          (Σ i : GeomIndex D N J, Fin (geomSizes D N J i))) := by
        simpa only [lamS] using hratioLo
  · intro lam hlamLower hlamUpper
    apply geom_scale_inequality hD hN (Z := Z) (lam := lam)
      (hlamS.trans_le hlamLower) hZ
    · have hbase : Z = ((N : ℝ) ^ J * geomRatio N ^ J) * lamS := by
        dsimp [lamS]
        rw [mul_comm, div_mul_cancel₀ Z hden.ne']
      nlinarith [mul_le_mul_of_nonneg_left hlamLower hden.le]
    · exact hgap
  · intro lam hlamLower hlamUpper
    exact hfactor lam (hlamS.trans_le hlamLower) (hlamUpper.trans hLamT.2)

/--
The paper's counterexample with the probability endpoint estimates discharged.  The remaining
hypotheses are explicit scalar inequalities in `D,N,J,Z` (gap, tail, size and interval ratio),
not assertions about a set family or a probability measure.
-/
theorem not_FCClaim_of_explicit_geometric_bounds
    {D N J : ℕ} (hD : 0 < D) (hN : 0 < N)
    {Z : ℝ} (hZ : Real.log 2 ≤ Z)
    (hAZ : (N : ℝ) ^ (D * J) * Real.exp (-Z) = 1)
    (hgap :
      (geomRatio N ^ D) * (geomRatio N - 1) * 1100 +
          (geomRatio N ^ D) *
            (2 * Real.exp (-(geomRatio N - 1) * Z)) <
        geomRatio N ^ D - 1)
    (htail : (N : ℝ) ^ (D * J) *
        ((J + 1 : ℝ) * (geomRatio N ^ D) ^ J *
          (2 * Real.exp (-(2 * Z)))) ≤ Real.log 2)
    (hsmall : 2 * Z / (N : ℝ) ^ J ≤ 1 / 20)
    (hcard : 2 ≤ Fintype.card
      (Σ i : GeomIndex D N J, Fin (geomSizes D N J i)))
    (hratio : pOfLambda (Z / (N : ℝ) ^ J) /
        pOfLambda (Z / ((N : ℝ) ^ J * geomRatio N ^ J)) >
      1000 * Real.log (Fintype.card
        (Σ i : GeomIndex D N J, Fin (geomSizes D N J i)))) :
    ¬ FCClaim := by
  have hZpos : 0 < Z := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hZ
  have hK : 0 < (N : ℝ) ^ J := pow_pos (by exact_mod_cast hN) J
  have hLo : 0 < Z / (N : ℝ) ^ J := div_pos hZpos hK
  have hLoHi : Z / (N : ℝ) ^ J ≤ 2 * Z / (N : ℝ) ^ J := by
    apply div_le_div_of_nonneg_right (by linarith) hK.le
  apply not_FCClaim_of_integral_geometric_parameters hD hN hZ hLo hLoHi
  · have hrpow : 1 ≤ geomRatio N ^ J := one_le_pow₀ (geomRatio_gt_one hN).le
    apply div_le_div_of_nonneg_left hZpos.le hK
    nlinarith [mul_le_mul_of_nonneg_left hrpow hK.le]
  · exact hgap
  · exact geom_measure_low hN hZ hAZ
  · exact geom_measure_high hN hZ htail
  · exact hcard
  · exact hratio
  · intro lam hlam hlamHi
    apply factor_bound_of_small hlam
    exact hlamHi.trans hsmall

/-! ### Closing the asymptotic estimates with fixed paper parameters -/

/-- We take `D = 4000` and denominator `N = 10^6`.  Thus consecutive scales have
ratio `1 + 10⁻⁶`, while the multiplicities change by its `4000`th power. -/
def paperD : ℕ := 4000

def paperN : ℕ := 1000000

/-- The normalizing logarithmic parameter; by construction `N^(D*J) exp(-Z) = 1`. -/
noncomputable def paperZ (J : ℕ) : ℝ :=
  Real.log ((paperN : ℝ) ^ (paperD * J))

lemma paper_ratio_eq : geomRatio paperN = 1 + (1 : ℝ) / 1000000 := by
  norm_num [geomRatio, paperN]

lemma paper_ratio_pow_lt_two : geomRatio paperN ^ paperD < 2 := by
  have hbase : geomRatio paperN ≤ Real.exp ((1 : ℝ) / 1000000) := by
    rw [paper_ratio_eq]
    simpa [add_comm] using Real.add_one_le_exp ((1 : ℝ) / 1000000)
  calc
    geomRatio paperN ^ paperD ≤ Real.exp ((1 : ℝ) / 1000000) ^ paperD := by
      exact pow_le_pow_left₀ (by rw [paper_ratio_eq]; positivity) hbase paperD
    _ = Real.exp ((4000 : ℝ) * ((1 : ℝ) / 1000000)) := by
      rw [← Real.exp_nat_mul]
      norm_num [paperD]
    _ < Real.exp (Real.log 2) := by
      apply Real.exp_lt_exp.mpr
      linarith [Real.log_two_gt_d9]
    _ = 2 := Real.exp_log (by norm_num)

lemma paper_ratio_pow_sub_one_lower :
    (1 : ℝ) / 250 ≤ geomRatio paperN ^ paperD - 1 := by
  rw [paper_ratio_eq]
  have hbern := one_add_mul_le_pow
    (a := (1 : ℝ) / 1000000) (by norm_num : (-2 : ℝ) ≤ 1 / 1000000) paperD
  calc
    (1 : ℝ) / 250 =
        (1 + (paperD : ℝ) * ((1 : ℝ) / 1000000)) - 1 := by
      norm_num [paperD]
    _ ≤ (1 + (1 : ℝ) / 1000000) ^ paperD - 1 :=
      sub_le_sub_right hbern 1

lemma paper_gap_fixed_part :
    (geomRatio paperN ^ paperD) * (geomRatio paperN - 1) * 1100 <
      (11 : ℝ) / 5000 := by
  have hR := paper_ratio_pow_lt_two
  have hdiff : geomRatio paperN - 1 = (1 : ℝ) / 1000000 := by
    rw [paper_ratio_eq]
    norm_num
  rw [hdiff]
  have hc : (0 : ℝ) < (1 / 1000000) * 1100 := by norm_num
  have hmul := mul_lt_mul_of_pos_right hR hc
  norm_num at hmul ⊢
  nlinarith

lemma paperZ_eq (J : ℕ) :
    paperZ J = (paperD : ℝ) * (J : ℝ) * Real.log (paperN : ℝ) := by
  rw [paperZ, Real.log_pow]
  norm_num [paperD]

lemma paper_normalization (J : ℕ) :
    (paperN : ℝ) ^ (paperD * J) * Real.exp (-paperZ J) = 1 := by
  have hA : 0 < (paperN : ℝ) ^ (paperD * J) := by
    norm_num [paperN]
  rw [paperZ, Real.exp_neg, Real.exp_log hA]
  exact mul_inv_cancel₀ hA.ne'

lemma tendsto_paperZ_atTop : Filter.Tendsto paperZ Filter.atTop Filter.atTop := by
  change Filter.Tendsto (fun J : ℕ ↦ paperZ J) Filter.atTop Filter.atTop
  have hc : 0 < (paperD : ℝ) * Real.log (paperN : ℝ) := by
    exact mul_pos (by norm_num [paperD]) (Real.log_pos (by norm_num [paperN]))
  have h := (tendsto_natCast_atTop_atTop :
    Filter.Tendsto (fun J : ℕ ↦ (J : ℝ)) Filter.atTop Filter.atTop).atTop_mul_const hc
  simpa only [paperZ_eq, mul_assoc, mul_comm, mul_left_comm] using h

lemma tendsto_paper_gap_decay :
    Filter.Tendsto
      (fun J : ℕ ↦ Real.exp (-(geomRatio paperN - 1) * paperZ J))
      Filter.atTop (nhds 0) := by
  have hc : -(geomRatio paperN - 1) < 0 := by
    linarith [geomRatio_gt_one (by norm_num [paperN] : 0 < paperN)]
  have hbot := tendsto_paperZ_atTop.atTop_mul_const_of_neg hc
  apply Real.tendsto_exp_atBot.comp
  simpa only [mul_comm] using hbot

lemma eventually_paper_gap :
    ∀ᶠ J in Filter.atTop,
      (geomRatio paperN ^ paperD) * (geomRatio paperN - 1) * 1100 +
          (geomRatio paperN ^ paperD) *
            (2 * Real.exp (-(geomRatio paperN - 1) * paperZ J)) <
        geomRatio paperN ^ paperD - 1 := by
  have hdecay : ∀ᶠ J in Filter.atTop,
      Real.exp (-(geomRatio paperN - 1) * paperZ J) < (9 : ℝ) / 20000 :=
    (tendsto_order.1 tendsto_paper_gap_decay).2 _ (by norm_num)
  filter_upwards [hdecay] with J hJ
  have hRpos : 0 < geomRatio paperN ^ paperD :=
    pow_pos (zero_lt_one.trans (geomRatio_gt_one (by norm_num [paperN]))) _
  have hexp : 0 < Real.exp (-(geomRatio paperN - 1) * paperZ J) := Real.exp_pos _
  have htail : (geomRatio paperN ^ paperD) *
      (2 * Real.exp (-(geomRatio paperN - 1) * paperZ J)) < (9 : ℝ) / 5000 := by
    nlinarith [paper_ratio_pow_lt_two]
  nlinarith [paper_gap_fixed_part, paper_ratio_pow_sub_one_lower]

noncomputable def paperTailBase : ℝ :=
  geomRatio paperN ^ paperD / (paperN : ℝ) ^ paperD

lemma paperTailBase_nonneg : 0 ≤ paperTailBase := by
  unfold paperTailBase
  exact div_nonneg
    (pow_nonneg (zero_lt_one.trans (geomRatio_gt_one (by norm_num [paperN]))).le _)
    (pow_nonneg (by norm_num [paperN]) _)

lemma paperTailBase_lt_one : paperTailBase < 1 := by
  have hden : (2 : ℝ) < (paperN : ℝ) ^ paperD := by
    have hself : (paperN : ℝ) ≤ (paperN : ℝ) ^ paperD :=
      le_self_pow₀ (by norm_num [paperN]) (by norm_num [paperD])
    exact (by norm_num [paperN] : (2 : ℝ) < paperN).trans_le hself
  exact (div_lt_one (by positivity)).2 (paper_ratio_pow_lt_two.trans hden)

lemma paper_exp_neg_eq_inv (J : ℕ) :
    Real.exp (-paperZ J) = ((paperN : ℝ) ^ (paperD * J))⁻¹ := by
  have hA : 0 < (paperN : ℝ) ^ (paperD * J) :=
    pow_pos (by norm_num [paperN]) _
  rw [paperZ, Real.exp_neg, Real.exp_log hA]

lemma paper_tail_rewrite (J : ℕ) :
    (paperN : ℝ) ^ (paperD * J) *
        ((J + 1 : ℝ) * (geomRatio paperN ^ paperD) ^ J *
          (2 * Real.exp (-(2 * paperZ J)))) =
      2 * ((J : ℝ) + 1) * paperTailBase ^ J := by
  have hB : (paperN : ℝ) ^ paperD ≠ 0 :=
    (pow_pos (by norm_num [paperN]) _).ne'
  rw [show -(2 * paperZ J) = -paperZ J + -paperZ J by ring, Real.exp_add,
    paper_exp_neg_eq_inv]
  rw [show (paperN : ℝ) ^ (paperD * J) =
      ((paperN : ℝ) ^ paperD) ^ J by rw [pow_mul]]
  rw [paperTailBase, div_pow]
  field_simp [hB]
  <;> ring

lemma tendsto_paper_tail_zero :
    Filter.Tendsto
      (fun J : ℕ ↦ 2 * ((J : ℝ) + 1) * paperTailBase ^ J)
      Filter.atTop (nhds 0) := by
  have hlinear := tendsto_pow_const_mul_const_pow_of_lt_one
    1 paperTailBase_nonneg paperTailBase_lt_one
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    paperTailBase_nonneg paperTailBase_lt_one
  have hsum := hlinear.add hpow
  have hscaled := hsum.const_mul (2 : ℝ)
  have heq :
      (fun J : ℕ ↦ 2 * ((J : ℝ) + 1) * paperTailBase ^ J) =
        (fun J : ℕ ↦ 2 * ((J : ℝ) ^ 1 * paperTailBase ^ J + paperTailBase ^ J)) := by
    funext J
    ring
  rw [heq]
  simpa using hscaled

lemma eventually_paper_tail :
    ∀ᶠ J : ℕ in Filter.atTop,
      (paperN : ℝ) ^ (paperD * J) *
        ((J + 1 : ℝ) * (geomRatio paperN ^ paperD) ^ J *
          (2 * Real.exp (-(2 * paperZ J)))) ≤ Real.log 2 := by
  have hevent : ∀ᶠ J : ℕ in Filter.atTop,
      2 * ((J : ℝ) + 1) * paperTailBase ^ J < Real.log 2 :=
    (tendsto_order.1 tendsto_paper_tail_zero).2 _
      (show 0 < Real.log 2 from Real.log_pos (by norm_num))
  filter_upwards [hevent] with J hJ
  rw [paper_tail_rewrite]
  exact hJ.le

lemma tendsto_paper_small_zero :
    Filter.Tendsto
      (fun J : ℕ ↦ 2 * paperZ J / (paperN : ℝ) ^ J)
      Filter.atTop (nhds 0) := by
  have hbase := tendsto_pow_const_div_const_pow_of_one_lt
    1 (by norm_num [paperN] : (1 : ℝ) < paperN)
  have hscaled := hbase.const_mul
    (2 * (paperD : ℝ) * Real.log (paperN : ℝ))
  have heq :
      (fun J : ℕ ↦ 2 * paperZ J / (paperN : ℝ) ^ J) =
        (fun J : ℕ ↦
          (2 * (paperD : ℝ) * Real.log (paperN : ℝ)) *
            ((J : ℝ) ^ 1 / (paperN : ℝ) ^ J)) := by
    funext J
    rw [paperZ_eq]
    simp only [pow_one]
    ring
  rw [heq]
  simpa using hscaled

lemma eventually_paper_small :
    ∀ᶠ J in Filter.atTop,
      2 * paperZ J / (paperN : ℝ) ^ J ≤ 1 / 20 := by
  have hevent : ∀ᶠ J in Filter.atTop,
      2 * paperZ J / (paperN : ℝ) ^ J < (1 : ℝ) / 20 :=
    (tendsto_order.1 tendsto_paper_small_zero).2 _ (by norm_num)
  exact hevent.mono fun _ h ↦ h.le

lemma geomBlockSize_le_uniform {N J : ℕ} (j : Fin (J + 1)) :
    geomBlockSize N J j ≤ (N + 1) ^ J := by
  have hj : (j : ℕ) ≤ J := Nat.le_of_lt_succ j.isLt
  unfold geomBlockSize
  calc
    N ^ (J - (j : ℕ)) * (N + 1) ^ (j : ℕ) ≤
        (N + 1) ^ (J - (j : ℕ)) * (N + 1) ^ (j : ℕ) := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ N) _)
    _ = (N + 1) ^ J := by
      rw [← pow_add, Nat.sub_add_cancel hj]

lemma geomMultiplicity_le_uniform {D N J : ℕ} (j : Fin (J + 1)) :
    geomMultiplicity D N J j ≤ (N + 1) ^ (D * J) := by
  have hj : (j : ℕ) ≤ J := Nat.le_of_lt_succ j.isLt
  unfold geomMultiplicity
  calc
    N ^ (D * (J - (j : ℕ))) * (N + 1) ^ (D * (j : ℕ)) ≤
        (N + 1) ^ (D * (J - (j : ℕ))) * (N + 1) ^ (D * (j : ℕ)) := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ N) _)
    _ = (N + 1) ^ (D * J) := by
      rw [← pow_add]
      rw [← Nat.mul_add, Nat.sub_add_cancel hj]

lemma geom_coordinate_product_le_uniform {D N J : ℕ} (j : Fin (J + 1)) :
    geomMultiplicity D N J j * geomBlockSize N J j ≤
      (N + 1) ^ ((D + 1) * J) := by
  calc
    geomMultiplicity D N J j * geomBlockSize N J j ≤
        (N + 1) ^ (D * J) * (N + 1) ^ J :=
      Nat.mul_le_mul (geomMultiplicity_le_uniform j) (geomBlockSize_le_uniform j)
    _ = (N + 1) ^ ((D + 1) * J) := by
      rw [← pow_add]
      rw [Nat.add_mul]
      simp

lemma geom_card_cast_eq_sum {D N J : ℕ} :
    (Fintype.card (Σ i : GeomIndex D N J, Fin (geomSizes D N J i)) : ℝ) =
      ∑ j : Fin (J + 1),
        (geomMultiplicity D N J j : ℝ) * (geomBlockSize N J j : ℝ) := by
  calc
    (Fintype.card (Σ i : GeomIndex D N J, Fin (geomSizes D N J i)) : ℝ) =
        ∑ i : GeomIndex D N J, (geomSizes D N J i : ℝ) := by
      simp [Fintype.card_sigma]
    _ = ∑ j : Fin (J + 1),
        (geomMultiplicity D N J j : ℝ) * (geomBlockSize N J j : ℝ) := by
      simpa only [geomSizes] using
        (sum_geomIndex (D := D) (N := N) (J := J)
          (fun j ↦ (geomBlockSize N J j : ℝ)))

lemma geom_card_cast_upper {D N J : ℕ} :
    (Fintype.card (Σ i : GeomIndex D N J, Fin (geomSizes D N J i)) : ℝ) ≤
      (J + 1 : ℝ) * ((N + 1 : ℕ) ^ ((D + 1) * J) : ℝ) := by
  rw [geom_card_cast_eq_sum]
  calc
    (∑ j : Fin (J + 1),
        (geomMultiplicity D N J j : ℝ) * (geomBlockSize N J j : ℝ)) ≤
        ∑ _j : Fin (J + 1),
          (((N + 1 : ℕ) ^ ((D + 1) * J) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact_mod_cast geom_coordinate_product_le_uniform j
    _ = (J + 1 : ℝ) * ((N + 1 : ℕ) ^ ((D + 1) * J) : ℝ) := by
      simp

lemma paper_geom_card_pos (J : ℕ) :
    0 < Fintype.card
      (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i)) := by
  let i0 : GeomIndex paperD paperN J :=
    ⟨⟨0, by omega⟩, ⟨0, geomMultiplicity_pos (by norm_num [paperN])⟩⟩
  let x0 : Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i) :=
    ⟨i0, ⟨0, geomBlockSize_pos (by norm_num [paperN])⟩⟩
  letI : Nonempty
      (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i)) := ⟨x0⟩
  exact Fintype.card_pos

lemma paper_geom_card_two_le {J : ℕ} (hJ : 1 ≤ J) :
    2 ≤ Fintype.card
      (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i)) := by
  let i0 : GeomIndex paperD paperN J :=
    ⟨⟨0, by omega⟩, ⟨0, geomMultiplicity_pos (by norm_num [paperN])⟩⟩
  have hsize : 2 ≤ geomSizes paperD paperN J i0 := by
    have hpow : paperN ≤ paperN ^ J :=
      le_self_pow (by norm_num [paperN]) (by omega)
    simpa [i0, geomSizes, geomBlockSize] using
      (show 2 ≤ paperN ^ J from
        (show 2 ≤ paperN by norm_num [paperN]).trans hpow)
  let f : Fin 2 →
      (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i)) :=
    fun a ↦ ⟨i0, ⟨a, a.isLt.trans_le hsize⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    simpa [f] using congrArg (fun x ↦ (x.2 : ℕ)) hab
  simpa using Fintype.card_le_of_injective f hf

noncomputable def paperLogSlope : ℝ :=
  1 + (paperD + 1 : ℕ) * Real.log (paperN + 1 : ℕ)

lemma paperLogSlope_pos : 0 < paperLogSlope := by
  unfold paperLogSlope
  have hlog : 0 < Real.log (paperN + 1 : ℕ) :=
    Real.log_pos (by norm_num [paperN])
  positivity

lemma paper_log_card_upper {J : ℕ} (hJ : 1 ≤ J) :
    Real.log (Fintype.card
      (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i))) ≤
      (J : ℝ) * paperLogSlope := by
  let cardJ := Fintype.card
    (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i))
  let upper : ℝ :=
    (J + 1 : ℝ) * ((paperN + 1 : ℕ) ^ ((paperD + 1) * J) : ℝ)
  have hcardpos : (0 : ℝ) < cardJ := by
    exact_mod_cast paper_geom_card_pos J
  have huppos : 0 < upper := by
    unfold upper
    positivity
  have hcardle : (cardJ : ℝ) ≤ upper := by
    simpa only [cardJ, upper] using
      (geom_card_cast_upper (D := paperD) (N := paperN) (J := J))
  calc
    Real.log cardJ ≤ Real.log upper := Real.log_le_log hcardpos hcardle
    _ = Real.log (J + 1 : ℝ) +
        (((paperD + 1) * J : ℕ) : ℝ) * Real.log (paperN + 1 : ℕ) := by
      unfold upper
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ (J : ℝ) +
        (((paperD + 1) * J : ℕ) : ℝ) * Real.log (paperN + 1 : ℕ) := by
      gcongr
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < J + 1 by positivity)
      norm_num at this ⊢
      exact this
    _ = (J : ℝ) * paperLogSlope := by
      unfold paperLogSlope
      push_cast
      ring

lemma paperZ_ge_log_two {J : ℕ} (hJ : 1 ≤ J) :
    Real.log 2 ≤ paperZ J := by
  have hlogN : Real.log 2 < Real.log (paperN : ℝ) :=
    Real.strictMonoOn_log (by norm_num) (by norm_num [paperN])
      (by norm_num [paperN])
  have hlogNpos : 0 < Real.log (paperN : ℝ) := Real.log_pos (by norm_num [paperN])
  rw [paperZ_eq]
  have hJcast : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  norm_num [paperD]
  nlinarith

lemma paper_p_ratio_lower {J : ℕ} (hJ : 1 ≤ J)
    (hsmall : 2 * paperZ J / (paperN : ℝ) ^ J ≤ 1 / 20) :
    (19 : ℝ) / 20 * geomRatio paperN ^ J ≤
      pOfLambda (paperZ J / (paperN : ℝ) ^ J) /
        pOfLambda
          (paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)) := by
  let lo := paperZ J / (paperN : ℝ) ^ J
  let st := paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)
  have hZpos : 0 < paperZ J :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (paperZ_ge_log_two hJ)
  have hNpow : 0 < (paperN : ℝ) ^ J := pow_pos (by norm_num [paperN]) _
  have hrpow : 0 < geomRatio paperN ^ J :=
    pow_pos (zero_lt_one.trans (geomRatio_gt_one (by norm_num [paperN]))) _
  have hlo : 0 < lo := div_pos hZpos hNpow
  have hst : 0 < st := div_pos hZpos (mul_pos hNpow hrpow)
  have hloSmall : lo ≤ (1 : ℝ) / 20 := by
    have htwo : 2 * lo ≤ (1 : ℝ) / 20 := by
      calc
        2 * lo = 2 * paperZ J / (paperN : ℝ) ^ J := by
          dsimp [lo]
          ring
        _ ≤ 1 / 20 := hsmall
    linarith
  have hexp : (19 : ℝ) / 20 ≤ Real.exp (-lo) := by
    calc
      (19 : ℝ) / 20 ≤ 1 - lo := by linarith
      _ ≤ Real.exp (-lo) := by linarith [Real.add_one_le_exp (-lo)]
  have hpSt : 0 < pOfLambda st := pOfLambda_pos hst
  apply (le_div_iff₀ hpSt).2
  have hpStUpper : pOfLambda st ≤ st := by
    simpa only [pOfLambda] using one_sub_exp_neg_le st
  have hmul : (19 : ℝ) / 20 * geomRatio paperN ^ J * pOfLambda st ≤
      (19 : ℝ) / 20 * geomRatio paperN ^ J * st :=
    mul_le_mul_of_nonneg_left hpStUpper (by positivity)
  have heq : (19 : ℝ) / 20 * geomRatio paperN ^ J * st =
      lo * ((19 : ℝ) / 20) := by
    dsimp [lo, st]
    field_simp [hNpow.ne', hrpow.ne']
    <;> ring
  calc
    (19 : ℝ) / 20 * geomRatio paperN ^ J * pOfLambda st ≤
        (19 : ℝ) / 20 * geomRatio paperN ^ J * st := hmul
    _ = lo * ((19 : ℝ) / 20) := heq
    _ ≤ lo * Real.exp (-lo) := mul_le_mul_of_nonneg_left hexp hlo.le
    _ ≤ pOfLambda lo := pOfLambda_lower hlo.le
    _ = pOfLambda (paperZ J / (paperN : ℝ) ^ J) := by rfl

lemma tendsto_paper_linear_over_ratio_zero :
    Filter.Tendsto
      (fun J : ℕ ↦
        1000 * paperLogSlope * (J : ℝ) / geomRatio paperN ^ J)
      Filter.atTop (nhds 0) := by
  have hbase := tendsto_pow_const_div_const_pow_of_one_lt
    1 (geomRatio_gt_one (by norm_num [paperN] : 0 < paperN))
  have hscaled := hbase.const_mul (1000 * paperLogSlope)
  have heq :
      (fun J : ℕ ↦ 1000 * paperLogSlope * (J : ℝ) /
          geomRatio paperN ^ J) =
        (fun J : ℕ ↦
          (1000 * paperLogSlope) *
            ((J : ℝ) ^ 1 / geomRatio paperN ^ J)) := by
    funext J
    simp only [pow_one]
    ring
  rw [heq]
  simpa using hscaled

lemma eventually_paper_interval_ratio :
    ∀ᶠ J : ℕ in Filter.atTop,
      pOfLambda (paperZ J / (paperN : ℝ) ^ J) /
          pOfLambda
            (paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)) >
        1000 * Real.log (Fintype.card
          (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i))) := by
  have hdomEvent : ∀ᶠ J : ℕ in Filter.atTop,
      1000 * paperLogSlope * (J : ℝ) / geomRatio paperN ^ J < (19 : ℝ) / 20 :=
    (tendsto_order.1 tendsto_paper_linear_over_ratio_zero).2 _ (by norm_num)
  have hlarge : ∀ᶠ J : ℕ in Filter.atTop, 1 ≤ J :=
    Filter.eventually_atTop.2 ⟨1, fun _ h ↦ h⟩
  filter_upwards [hdomEvent, hlarge, eventually_paper_small] with J hdom hJ hsmall
  have hrpow : 0 < geomRatio paperN ^ J :=
    pow_pos (zero_lt_one.trans (geomRatio_gt_one (by norm_num [paperN]))) _
  have hdom' : 1000 * (J : ℝ) * paperLogSlope <
      (19 : ℝ) / 20 * geomRatio paperN ^ J := by
    have := (div_lt_iff₀ hrpow).1 hdom
    nlinarith
  have hlog := paper_log_card_upper hJ
  have hp := paper_p_ratio_lower hJ hsmall
  calc
    1000 * Real.log (Fintype.card
        (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i))) ≤
        1000 * ((J : ℝ) * paperLogSlope) := by nlinarith
    _ < (19 : ℝ) / 20 * geomRatio paperN ^ J := by
      nlinarith
    _ ≤ pOfLambda (paperZ J / (paperN : ℝ) ^ J) /
          pOfLambda
            (paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)) := hp

/--
The Formal Conjectures fixed-`1000` statement is false.  This is an unconditional theorem:
the finite counterexample family, its measure, its boundary lower bound, and every asymptotic
parameter choice have all been constructed above in Lean.
-/
theorem formalConjectures_claim_is_false :
    ¬ (∀ (n : ℕ) (_ : 2 ≤ n)
      (F : Finset (Finset (Fin n))) (_ : IsMonotoneIncreasing F)
      (s t : ℝ) (_ : 0 < s) (_ : s ≤ t) (_ : t < 1)
      (_ : μFamily t F = 1 / 2)
      (_ : t / s > 1000 * Real.log n),
      ∃ p, s ≤ p ∧ p ≤ t ∧ IsOptimal p F) := by
  have hlarge : ∀ᶠ J : ℕ in Filter.atTop, 1 ≤ J :=
    Filter.eventually_atTop.2 ⟨1, fun _ h ↦ h⟩
  have hall : ∀ᶠ J : ℕ in Filter.atTop,
      ((geomRatio paperN ^ paperD) * (geomRatio paperN - 1) * 1100 +
          (geomRatio paperN ^ paperD) *
            (2 * Real.exp (-(geomRatio paperN - 1) * paperZ J)) <
        geomRatio paperN ^ paperD - 1) ∧
      ((paperN : ℝ) ^ (paperD * J) *
        ((J + 1 : ℝ) * (geomRatio paperN ^ paperD) ^ J *
          (2 * Real.exp (-(2 * paperZ J)))) ≤ Real.log 2) ∧
      (2 * paperZ J / (paperN : ℝ) ^ J ≤ 1 / 20) ∧
      (pOfLambda (paperZ J / (paperN : ℝ) ^ J) /
          pOfLambda
            (paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)) >
        1000 * Real.log (Fintype.card
          (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i)))) ∧
      1 ≤ J := by
    filter_upwards [eventually_paper_gap, eventually_paper_tail,
      eventually_paper_small, eventually_paper_interval_ratio, hlarge] with
      J hgap htail hsmall hratio hJ
    exact ⟨hgap, htail, hsmall, hratio, hJ⟩
  obtain ⟨J, hgap, htail, hsmall, hratio, hJ⟩ := hall.exists
  exact not_FCClaim_of_explicit_geometric_bounds
    (D := paperD) (N := paperN) (J := J)
    (by norm_num [paperD]) (by norm_num [paperN])
    (paperZ_ge_log_two hJ) (paper_normalization J)
    hgap htail hsmall (paper_geom_card_two_le hJ) hratio

/-- Pointwise analytic conclusion of the paper: every probability in the covered scale interval
has normalized influence strictly larger than `1000`. -/
lemma dualTribes_strict_entropy_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (lamS lamT : ℝ) (hLamS : 0 < lamS) (hLamST : lamS ≤ lamT)
    (hscale : ∀ lam, lamS ≤ lam → lam ≤ lamT →
      1100 * (∑ i, ell ((k i : ℝ) * lam)) <
        ∑ i, speed ((k i : ℝ) * lam))
    (hfactor : ∀ lam, lamS ≤ lam → lam ≤ lamT →
      1000 * lam < 1100 * pOfLambda lam)
    {p : ℝ} (hsp : pOfLambda lamS ≤ p) (hpt : p ≤ pOfLambda lamT) :
    1000 * (1 / p * μFamily p (finDualTribesFamily k) *
        Real.log (1 / μFamily p (finDualTribesFamily k))) <
      edgeBoundary (Fintype.card (Σ i, Fin (k i))) p (finDualTribesFamily k) := by
  let lam := lambdaOfP p
  have hp : 0 < p := (pOfLambda_pos hLamS).trans_le hsp
  have hLamT : 0 < lamT := hLamS.trans_le hLamST
  have hp₁ : p < 1 := hpt.trans_lt (pOfLambda_lt_one lamT)
  have hlam : 0 < lam := lambdaOfP_pos hp hp₁
  have hplam : pOfLambda lam = p := pOfLambda_lambdaOfP hp₁
  have hlamS : lamS ≤ lam := by
    have hm := lambdaOfP_mono (pOfLambda_lt_one lamS) hsp hp₁
    simpa only [lam, lambdaOfP, one_sub_pOfLambda,
      Real.log_exp, neg_neg] using hm
  have hlamT : lam ≤ lamT := by
    have hm := lambdaOfP_mono hp₁ hpt (pOfLambda_lt_one lamT)
    simpa only [lam, lambdaOfP, one_sub_pOfLambda,
      Real.log_exp, neg_neg] using hm
  let m := dualTribesMeasureFormula k p
  let S : ℝ := ∑ i, ell ((k i : ℝ) * lam)
  let V : ℝ := ∑ i, speed ((k i : ℝ) * lam)
  let I := dualTribesInfluenceFormula k p
  let E := edgeBoundary (Fintype.card (Σ i, Fin (k i))) p (finDualTribesFamily k)
  have hmpos : 0 < m := by
    unfold m dualTribesMeasureFormula
    apply Finset.prod_pos
    intro i _
    rw [← hplam]
    exact blockHit_pOfLambda_pos (hk i) hlam
  have hSpos : 0 < S := by
    unfold S
    let i0 : ι := Classical.choice (inferInstance : Nonempty ι)
    apply Finset.sum_pos'
    · intro i _
      exact (ell_pos (mul_pos (by exact_mod_cast hk i) hlam)).le
    · exact ⟨i0, Finset.mem_univ _,
        ell_pos (mul_pos (by exact_mod_cast hk i0) hlam)⟩
  have hSV : 1100 * S < V := by
    simpa only [S, V] using hscale lam hlamS hlamT
  have hfac : 1000 * lam < 1100 * p := by
    simpa only [hplam] using hfactor lam hlamS hlamT
  have hcore : 1000 * lam * S < p * V := by
    calc
      1000 * lam * S < (1100 * p) * S := mul_lt_mul_of_pos_right hfac hSpos
      _ = p * (1100 * S) := by ring
      _ < p * V := mul_lt_mul_of_pos_left hSV hp
  have hinfluence : lam * (1 - p) * I = m * V := by
    have hid := lambda_influence_identity k hk hlam
    rw [hplam] at hid
    have hq : 1 - p = Real.exp (-lam) := by
      rw [← hplam, one_sub_pOfLambda]
    rw [hq]
    simpa only [m, V, I] using hid
  have hboundary : (1 - p) * I ≤ E := by
    simpa only [I, E] using
      edgeBoundary_finDualTribes_lower_bound k hk hp.le hp₁.le
  have hlog : Real.log (1 / m) = S := by
    have hid := log_measure_identity k hk hlam
    rw [hplam] at hid
    simpa only [m, S] using hid
  have hraw : 1000 * m * S < p * E := by
    have hscaled : lam * (1000 * m * S) < lam * (p * E) := by
      calc
        lam * (1000 * m * S) = m * (1000 * lam * S) := by ring
        _ < m * (p * V) := mul_lt_mul_of_pos_left hcore hmpos
        _ = p * (m * V) := by ring
        _ = p * (lam * (1 - p) * I) := by rw [hinfluence]
        _ = p * (lam * ((1 - p) * I)) := by ring
        _ ≤ p * (lam * E) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hboundary hlam.le) hp.le
        _ = lam * (p * E) := by ring
    exact lt_of_mul_lt_mul_left hscaled hlam.le
  rw [μFamily_finDualTribes_formula]
  change 1000 * (1 / p * m * Real.log (1 / m)) < E
  rw [hlog]
  rw [show 1000 * (1 / p * m * S) = (1000 * m * S) / p by
    field_simp [hp.ne'] <;> ring]
  exact (div_lt_iff₀ hp).2 (by simpa [mul_comm] using hraw)

lemma eventually_paper_interval_ratio_const (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ J : ℕ in Filter.atTop,
      pOfLambda (paperZ J / (paperN : ℝ) ^ J) /
          pOfLambda
            (paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)) >
        A * Real.log (Fintype.card
          (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i))) := by
  have hbase := tendsto_pow_const_div_const_pow_of_one_lt
    1 (geomRatio_gt_one (by norm_num [paperN] : 0 < paperN))
  have hscaled := hbase.const_mul (A * paperLogSlope)
  have htendsto : Filter.Tendsto
      (fun J : ℕ ↦ A * paperLogSlope * (J : ℝ) / geomRatio paperN ^ J)
      Filter.atTop (nhds 0) := by
    have heq :
        (fun J : ℕ ↦ A * paperLogSlope * (J : ℝ) / geomRatio paperN ^ J) =
          (fun J : ℕ ↦
            (A * paperLogSlope) * ((J : ℝ) ^ 1 / geomRatio paperN ^ J)) := by
      funext J
      simp only [pow_one]
      ring
    rw [heq]
    simpa using hscaled
  have hdomEvent : ∀ᶠ J : ℕ in Filter.atTop,
      A * paperLogSlope * (J : ℝ) / geomRatio paperN ^ J < (19 : ℝ) / 20 :=
    (tendsto_order.1 htendsto).2 _ (by norm_num)
  have hlarge : ∀ᶠ J : ℕ in Filter.atTop, 1 ≤ J :=
    Filter.eventually_atTop.2 ⟨1, fun _ h ↦ h⟩
  filter_upwards [hdomEvent, hlarge, eventually_paper_small] with J hdom hJ hsmall
  have hrpow : 0 < geomRatio paperN ^ J :=
    pow_pos (zero_lt_one.trans (geomRatio_gt_one (by norm_num [paperN]))) _
  have hdom' : A * ((J : ℝ) * paperLogSlope) <
      (19 : ℝ) / 20 * geomRatio paperN ^ J := by
    have := (div_lt_iff₀ hrpow).1 hdom
    nlinarith
  have hlog := paper_log_card_upper hJ
  have hp := paper_p_ratio_lower hJ hsmall
  calc
    A * Real.log (Fintype.card
        (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i))) ≤
        A * ((J : ℝ) * paperLogSlope) := mul_le_mul_of_nonneg_left hlog hA
    _ < (19 : ℝ) / 20 * geomRatio paperN ^ J := hdom'
    _ ≤ pOfLambda (paperZ J / (paperN : ℝ) ^ J) /
          pOfLambda
            (paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)) := hp

/-- The quantifier pattern of Kahn--Kalai Conjecture 7 in the original paper.  Unlike `FCClaim`,
the constant is universally quantified and `ε` is selected before the finite family. -/
def KahnKalaiConjecture7 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (F : Finset (Finset (Fin n))), IsMonotoneIncreasing F →
    ∀ (t : ℝ), 0 < t → t < 1 → μFamily t F = 1 / 2 →
      ∃ p : ℝ,
        ε * t / Real.log n ≤ p ∧ p ≤ t ∧
        edgeBoundary n p F ≤
          C * (1 / p * μFamily p F * Real.log (1 / μFamily p F))

/-- The same scale-dense finite families also refute the original Conjecture 7, including its
`for every C, there exists ε` quantifier order. -/
theorem kahnKalai_conjecture7_is_false : ¬ KahnKalaiConjecture7 := by
  intro hconj
  obtain ⟨ε, hε, hclaim⟩ := hconj 1000 (by norm_num)
  have hratioEvent := eventually_paper_interval_ratio_const (1 / ε) (by positivity)
  have hlarge : ∀ᶠ J : ℕ in Filter.atTop, 1 ≤ J :=
    Filter.eventually_atTop.2 ⟨1, fun _ h ↦ h⟩
  have hall : ∀ᶠ J : ℕ in Filter.atTop,
      ((geomRatio paperN ^ paperD) * (geomRatio paperN - 1) * 1100 +
          (geomRatio paperN ^ paperD) *
            (2 * Real.exp (-(geomRatio paperN - 1) * paperZ J)) <
        geomRatio paperN ^ paperD - 1) ∧
      ((paperN : ℝ) ^ (paperD * J) *
        ((J + 1 : ℝ) * (geomRatio paperN ^ paperD) ^ J *
          (2 * Real.exp (-(2 * paperZ J)))) ≤ Real.log 2) ∧
      (2 * paperZ J / (paperN : ℝ) ^ J ≤ 1 / 20) ∧
      (pOfLambda (paperZ J / (paperN : ℝ) ^ J) /
          pOfLambda
            (paperZ J / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)) >
        (1 / ε) * Real.log (Fintype.card
          (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i)))) ∧
      1 ≤ J := by
    filter_upwards [eventually_paper_gap, eventually_paper_tail,
      eventually_paper_small, hratioEvent, hlarge] with
      J hgap htail hsmall hratio hJ
    exact ⟨hgap, htail, hsmall, hratio, hJ⟩
  obtain ⟨J, hgap, htail, hsmall, hratio, hJ⟩ := hall.exists
  let Z := paperZ J
  let lamLo := Z / (paperN : ℝ) ^ J
  let lamHi := 2 * Z / (paperN : ℝ) ^ J
  let lamS := Z / ((paperN : ℝ) ^ J * geomRatio paperN ^ J)
  have hZ : Real.log 2 ≤ Z := paperZ_ge_log_two hJ
  have hZpos : 0 < Z :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hZ
  have hK : 0 < (paperN : ℝ) ^ J := pow_pos (by norm_num [paperN]) _
  have hrpow : 0 < geomRatio paperN ^ J :=
    pow_pos (zero_lt_one.trans (geomRatio_gt_one (by norm_num [paperN]))) _
  have hLo : 0 < lamLo := div_pos hZpos hK
  have hLoHi : lamLo ≤ lamHi := by
    dsimp [lamLo, lamHi]
    apply div_le_div_of_nonneg_right (by linarith) hK.le
  have hlow : dualTribesMeasureFormula (geomSizes paperD paperN J)
      (pOfLambda lamLo) ≤ 1 / 2 := by
    simpa only [Z, lamLo] using
      geom_measure_low (D := paperD) (N := paperN) (J := J)
        (by norm_num [paperN]) hZ (paper_normalization J)
  have hhigh : 1 / 2 ≤ dualTribesMeasureFormula (geomSizes paperD paperN J)
      (pOfLambda lamHi) := by
    simpa only [Z, lamHi] using
      geom_measure_high (D := paperD) (N := paperN) (J := J)
        (by norm_num [paperN]) hZ htail
  obtain ⟨lamT, hLamT, hhalf⟩ :=
    exists_lambda_measure_half (geomSizes paperD paperN J) hLoHi hlow hhigh
  have hLamS : 0 < lamS := div_pos hZpos (mul_pos hK hrpow)
  have hLamSLow : lamS ≤ lamLo := by
    have hrpowOne : 1 ≤ geomRatio paperN ^ J :=
      one_le_pow₀ (geomRatio_gt_one (by norm_num [paperN])).le
    dsimp [lamS, lamLo]
    apply div_le_div_of_nonneg_left hZpos.le hK
    nlinarith [mul_le_mul_of_nonneg_left hrpowOne hK.le]
  have hLamST : lamS ≤ lamT := hLamSLow.trans hLamT.1
  have hscale : ∀ lam, lamS ≤ lam → lam ≤ lamT →
      1100 * (∑ i : GeomIndex paperD paperN J,
        ell ((geomSizes paperD paperN J i : ℝ) * lam)) <
      ∑ i : GeomIndex paperD paperN J,
        speed ((geomSizes paperD paperN J i : ℝ) * lam) := by
    intro lam hlamLower hlamUpper
    apply geom_scale_inequality (by norm_num [paperD]) (by norm_num [paperN])
      (Z := Z) (lam := lam) (hLamS.trans_le hlamLower) hZ
    · have hden : 0 < (paperN : ℝ) ^ J * geomRatio paperN ^ J :=
        mul_pos hK hrpow
      have hbase : Z =
          ((paperN : ℝ) ^ J * geomRatio paperN ^ J) * lamS := by
        dsimp [lamS]
        rw [mul_comm, div_mul_cancel₀ Z hden.ne']
      nlinarith [mul_le_mul_of_nonneg_left hlamLower hden.le]
    · exact hgap
  have hfactor : ∀ lam, lamS ≤ lam → lam ≤ lamT →
      1000 * lam < 1100 * pOfLambda lam := by
    intro lam hlamLower hlamUpper
    apply factor_bound_of_small (hLamS.trans_le hlamLower)
    have hlamHi : lam ≤ lamHi := hlamUpper.trans hLamT.2
    have hHiSmall : lamHi ≤ (1 : ℝ) / 20 := by
      dsimp [lamHi, Z]
      exact hsmall
    exact hlamHi.trans hHiSmall
  let n := Fintype.card
    (Σ i : GeomIndex paperD paperN J, Fin (geomSizes paperD paperN J i))
  let F := finDualTribesFamily (geomSizes paperD paperN J)
  let s := pOfLambda lamS
  let t := pOfLambda lamT
  have hn : 2 ≤ n := paper_geom_card_two_le hJ
  have hs : 0 < s := pOfLambda_pos hLamS
  have ht : 0 < t := pOfLambda_pos (hLamS.trans_le hLamST)
  have htOne : t < 1 := pOfLambda_lt_one lamT
  have hhalfF : μFamily t F = 1 / 2 := by
    simpa only [F, t] using
      (μFamily_finDualTribes_formula (geomSizes paperD paperN J)
        (pOfLambda lamT)).trans hhalf
  have hlogn : 0 < Real.log n := by
    apply Real.log_pos
    exact_mod_cast (Nat.one_lt_two.trans_le hn)
  have hpLoT : pOfLambda lamLo ≤ t := by
    simpa only [t] using pOfLambda_mono hLamT.1
  have hratio' : pOfLambda lamLo / s > (1 / ε) * Real.log n := by
    simpa only [Z, lamLo, lamS, s, n] using hratio
  have hcross : (1 / ε) * Real.log n * s < pOfLambda lamLo :=
    (lt_div_iff₀ hs).1 hratio'
  have hcrossε := mul_lt_mul_of_pos_left hcross hε
  have hcancel : ε * ((1 / ε) * Real.log n * s) = Real.log n * s := by
    field_simp [hε.ne']
    <;> ring
  rw [hcancel] at hcrossε
  have hcrossT : Real.log n * s < ε * t :=
    hcrossε.trans_le (mul_le_mul_of_nonneg_left hpLoT hε.le)
  have hsLower : s < ε * t / Real.log n := by
    apply (lt_div_iff₀ hlogn).2
    simpa [mul_comm] using hcrossT
  obtain ⟨p, hpLower, hpUpper, hpOptimal⟩ :=
    hclaim n hn F (finDualTribesFamily_monotone _) t ht htOne hhalfF
  have hsp : s ≤ p := hsLower.le.trans hpLower
  let i0 : GeomIndex paperD paperN J :=
    ⟨⟨0, by omega⟩, ⟨0, geomMultiplicity_pos (by norm_num [paperN])⟩⟩
  letI : Nonempty (GeomIndex paperD paperN J) := ⟨i0⟩
  have hstrict := dualTribes_strict_entropy_bound
    (geomSizes paperD paperN J) (fun i ↦ geomBlockSize_pos (by norm_num [paperN]))
    lamS lamT hLamS hLamST hscale hfactor hsp hpUpper
  exact (not_lt_of_ge hpOptimal) hstrict

end IntegralGeometricScales

end LambdaFormulas

end SigmaBlocks

/-- The family of sets meeting every member of a finite block system. -/
def hitsEveryBlock {n : ℕ} (blocks : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ ∀ B ∈ blocks, (S ∩ B).Nonempty

/-- Dual-tribes families are increasing; disjointness of the blocks is not needed here. -/
lemma hitsEveryBlock_monotone {n : ℕ} (blocks : Finset (Finset (Fin n))) :
    IsMonotoneIncreasing (hitsEveryBlock blocks) := by
  intro S T hST hS
  simp only [hitsEveryBlock, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and] at hS ⊢
  intro B hB
  obtain ⟨x, hx⟩ := hS B hB
  obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
  exact ⟨x, Finset.mem_inter.mpr ⟨hST hxS, hxB⟩⟩

end MO10799

/--
The literal negation of the proposition on the right-hand side of the Formal Conjectures entry.
The statement deliberately repeats the FC formula instead of hiding it behind a local definition.
-/
theorem Mathoverflow10799.mathoverflow_10799.variants.kahn_kalai_conjecture_7_is_false :
    ¬ (∀ (n : ℕ) (_ : 2 ≤ n)
      (F : Finset (Finset (Fin n))) (_ : Mathoverflow10799.IsMonotoneIncreasing F)
      (s t : ℝ) (_ : 0 < s) (_ : s ≤ t) (_ : t < 1)
      (_ : Mathoverflow10799.μFamily t F = 1 / 2)
      (_ : t / s > 1000 * Real.log n),
      ∃ p, s ≤ p ∧ p ≤ t ∧ Mathoverflow10799.IsOptimal p F) := by
  exact MO10799.formalConjectures_claim_is_false

/-- Solved `answer(False)` form of the fixed-`1000` Formal Conjectures entry. -/
theorem mathoverflow_10799_kahn_kalai_conjecture_7_solved :
    answer(False) ↔
      ∀ (n : ℕ) (_ : 2 ≤ n)
      (F : Finset (Finset (Fin n))) (_ : Mathoverflow10799.IsMonotoneIncreasing F)
      (s t : ℝ) (_ : 0 < s) (_ : s ≤ t) (_ : t < 1)
      (_ : Mathoverflow10799.μFamily t F = 1 / 2)
      (_ : t / s > 1000 * Real.log n),
      ∃ p, s ≤ p ∧ p ≤ t ∧ Mathoverflow10799.IsOptimal p F := by
  constructor
  · intro h
    exact h.elim
  · intro h
    exact
      (Mathoverflow10799.mathoverflow_10799.variants.kahn_kalai_conjecture_7_is_false h).elim

#check MO10799.formalConjectures_claim_is_false
#check MO10799.kahnKalai_conjecture7_is_false
#check Mathoverflow10799.mathoverflow_10799.variants.kahn_kalai_conjecture_7_is_false
#check mathoverflow_10799_kahn_kalai_conjecture_7_solved

#print axioms MO10799.formalConjectures_claim_is_false
#print axioms MO10799.kahnKalai_conjecture7_is_false
#print axioms Mathoverflow10799.mathoverflow_10799.variants.kahn_kalai_conjecture_7_is_false
#print axioms mathoverflow_10799_kahn_kalai_conjecture_7_solved
