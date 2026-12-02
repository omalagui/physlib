module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Calculus helpers for thermodynamic state functions

Calculus lemmas and simplification tools for total differentials and state variations.

## i. Overview

`differentiableAt_differential` proves that `fderiv ℝ stateFunction` is differentiable at
`state` when `stateFunction` is C² at `state`. The lemma `fderiv_eq_of_eqOn` proves that
functions agreeing throughout an open `domain` have equal differentials at every
`state ∈ domain`.

`differentiableAt_stateFunction_div` proves that a quotient is differentiable at `state`
when the numerator and denominator functions are differentiable at `state` and the
denominator is nonzero at `state`. `fderiv_fun_div` expresses the total differential of
the quotient in terms of the numerator's and denominator's total differentials using the
quotient rule. `fderiv_fun_div_apply` evaluates both sides of the quotient rule on `direction`.

`simp_differential [facts]` simplifies differentials and their evaluations using a fixed
list of calculus rules and the supplied `facts` (additional rules for rewriting expressions or
unfolding definitions). The tactic attempts to prove the calculus rules' differentiability and
nonzero conditions using local assumptions, `facts`, and `fun_prop`.

`integrate_from_reference_state` expresses `stateFunction₁ state` as `stateFunction₁ state₀` plus
the change in `stateFunction₂` from the reference state `state₀` to `state`. This lemma assumes that
`stateFunction₁` and `stateFunction₂` are differentiable and have equal differentials throughout an
open preconnected `domain` containing `state` and `state₀`. The proof of this lemma obtains an additive
constant and eliminates the constant using the reference state `state₀`.

`differential_along_straight_variation` proves that the total differential of `stateFunction`
at `state`, applied to `δstate`, equals the derivative of `stateFunction (state + ε • δstate)` with
respect to `ε` at `ε = 0`. The lemma `variation_of_subsystem_sum` proves that the differential of the
sum of subsystem state functions, applied to `δstate`, equals the sum of each subsystem function's
differential applied to the corresponding variation `δstate i`.

## ii. Key results

- `differentiableAt_differential` proves that a twice continuously differentiable function
  has a differentiable total differential.
- `fderiv_eq_of_eqOn` proves that functions equal on an open domain have equal
  total differentials throughout that domain.
- `differentiableAt_stateFunction_div` proves differentiability of a quotient at a state
  where the numerator and denominator are differentiable and the denominator is nonzero.
- `fderiv_fun_div` proves the quotient rule for total differentials.
  `fderiv_fun_div_apply` evaluates both sides of the quotient rule on a direction.
- `simp_differential [facts]` simplifies differential expressions using calculus rules
  and the additional simplification rules in `[facts]`.
- `integrate_from_reference_state` proves that differentiable functions with equal
  differentials on an open preconnected domain change by the same amount between
  states in that domain.
- `differential_along_straight_variation` proves that `d stateFunction state δstate` equals
  the derivative of `stateFunction (state + ε • δstate)` with respect to `ε` at `ε = 0`.
- `variation_of_subsystem_sum` proves that the differential of a finite subsystem sum,
  applied to `δstate`, equals the sum of the subsystem differentials applied to `δstate i`.

## iii. Table of contents

- A. Differentiability of total differentials
- B. Equal differentials for functions equal on an open domain
- C. The quotient rule for total differentials
- D. Simplifying total differentials
- E. Recovering changes from a reference state
- F. Differentials along state variations

## iv. References

Mathlib calculus documentation, https://leanprover-community.github.io/mathlib4_docs/.

* `Mathlib.Analysis.Calculus.ContDiff.Comp`: differentiability of the total differential
  from twice continuous differentiability, particularly `ContDiffAt.fderiv_right_succ`.
* `Mathlib.Analysis.Calculus.FDeriv.Congr`: equal differentials for functions that agree
  near a state, particularly `Filter.EventuallyEq.fderiv_eq`.
* `Mathlib.Analysis.Calculus.Deriv.Inv`, `Mathlib.Analysis.Calculus.FDeriv.Mul`, and
  `Mathlib.Analysis.Calculus.FDeriv.Comp`: the inverse, product, and chain rules used in
  the quotient-rule proof.
* `Mathlib.Analysis.Calculus.MeanValue`: functions with equal differentials on an open
  preconnected domain, particularly `IsOpen.exists_eq_add_of_fderiv_eq`.
* `Mathlib.Analysis.Calculus.LineDeriv.Basic`: directional derivatives and total differentials,
  particularly `DifferentiableAt.lineDeriv_eq_fderiv`.
* `Mathlib.Analysis.Calculus.FDeriv.Add` and `Mathlib.Analysis.Calculus.FDeriv.Prod`:
  `HasFDerivAt.fun_sum` for finite sums and `hasFDerivAt_apply` for subsystem projections.
-/

@[expose] public section

noncomputable section

namespace Thermodynamics

open ContinuousLinearMap

/-!
## A. Differentiability of total differentials
-/

section DifferentialRegularity

variable {StateSpace : Type*}
    [NormedAddCommGroup StateSpace] [NormedSpace ℝ StateSpace]
    {stateFunction : StateSpace → ℝ} {state : StateSpace}

/-- `differentiableAt_differential` proves that `fderiv ℝ stateFunction` is differentiable
at `state` when `stateFunction` is twice continuously differentiable at `state`.
The `@[fun_prop]` attribute makes the lemma available to `fun_prop`. -/
@[fun_prop] lemma differentiableAt_differential
    (h_smooth : ContDiffAt ℝ 2 stateFunction state) :
    DifferentiableAt ℝ (fderiv ℝ stateFunction) state :=
  -- `fderiv_right_succ` uses `h_smooth` to prove that the total differential is continuously
  -- differentiable at `state`. `differentiableAt_one` then proves that the total differential
  -- is differentiable at `state`.
  h_smooth.fderiv_right_succ.differentiableAt_one

end DifferentialRegularity

/-!
## B. Equal differentials for functions equal on an open domain
-/

section DifferentialCongruence

variable {StateSpace ValueSpace : Type*}
    [NormedAddCommGroup StateSpace] [NormedSpace ℝ StateSpace]
    [NormedAddCommGroup ValueSpace] [NormedSpace ℝ ValueSpace]
    {stateFunction₁ stateFunction₂ : StateSpace → ValueSpace}
    {domain : Set StateSpace} {state : StateSpace}

/-- `fderiv_eq_of_eqOn` proves that `stateFunction₁` and `stateFunction₂` have equal total
differentials at `state` when the functions agree throughout an open `domain` containing
`state`. This lemma requires no differentiability assumptions. -/
lemma fderiv_eq_of_eqOn
    (h_eq : Set.EqOn stateFunction₁ stateFunction₂ domain) (h_state : state ∈ domain)
    -- The default proof of `h_open` attempts to prove that `domain` is open using local
    -- assumptions and openness lemmas for interiors, intersections of open sets,
    -- and sets where two continuous functions have unequal values.
    (h_open : IsOpen domain := by
      repeat' first
      | assumption
      | exact isOpen_interior
      | apply IsOpen.inter
      | apply isOpen_ne_fun <;>
          first | fun_prop |
            solve_by_elim [continuous_fst, continuous_snd, Continuous.fst, Continuous.snd]) :
    fderiv ℝ stateFunction₁ state = fderiv ℝ stateFunction₂ state :=
  -- `h_open.mem_nhds h_state` proves that `domain` is a neighborhood of `state`.
  -- `h_eq.eventuallyEq_of_mem` proves that `stateFunction₁` and `stateFunction₂`
  -- agree near `state`. `fderiv_eq` then proves equal total differentials at `state`.
  (h_eq.eventuallyEq_of_mem (h_open.mem_nhds h_state)).fderiv_eq

end DifferentialCongruence

/-!
## C. The quotient rule for total differentials

In the quotient formulas, `f` denotes `stateFunction₁`, `g` denotes `stateFunction₂`,
and `d` denotes the total differential. The functions and differentials in these formulas
are evaluated at `state`.
-/

section QuotientDifferential

variable {StateSpace : Type*}
    [NormedAddCommGroup StateSpace] [NormedSpace ℝ StateSpace]
    {stateFunction₁ stateFunction₂ : StateSpace → ℝ}
    {state : StateSpace}

/-- `differentiableAt_stateFunction_div` proves that `stateFunction₁ / stateFunction₂`
is differentiable at `state` when both functions are differentiable at `state` and
`stateFunction₂ state ≠ 0`. The `@[fun_prop]` attribute makes the lemma available to `fun_prop`. -/
@[fun_prop] lemma differentiableAt_stateFunction_div
    (h₁ : DifferentiableAt ℝ stateFunction₁ state)
    (h₂ : DifferentiableAt ℝ stateFunction₂ state)
    (h_nonzero : stateFunction₂ state ≠ 0) :
    DifferentiableAt ℝ
      (fun st => stateFunction₁ st / stateFunction₂ st) state := by
  -- `fun_inv` uses `h₂` and `h_nonzero` to prove differentiability of the reciprocal denominator.
  -- `fun_mul` proves differentiability of the numerator multiplied by the reciprocal denominator.
  -- `simpa` rewrites the quotient as multiplication by the reciprocal denominator.
  simpa only [div_eq_mul_inv] using h₁.fun_mul (h₂.fun_inv h_nonzero)

/-- `fderiv_fun_div` proves the quotient rule `d(f/g) = (1/g) • df - (f/g²) • dg`
at `state`, where `f = stateFunction₁` and `g = stateFunction₂`.
The functions `f` and `g` must be differentiable at `state`, with `g state ≠ 0`. -/
lemma fderiv_fun_div
    (h₁ : DifferentiableAt ℝ stateFunction₁ state)
    (h₂ : DifferentiableAt ℝ stateFunction₂ state)
    (h_nonzero : stateFunction₂ state ≠ 0) :
    fderiv ℝ (fun st => stateFunction₁ st / stateFunction₂ st) state =
      (stateFunction₂ state)⁻¹ • fderiv ℝ stateFunction₁ state -
        (stateFunction₁ state / stateFunction₂ state ^ 2) •
          fderiv ℝ stateFunction₂ state := by
  -- `ext direction` introduces an arbitrary `direction` and reduces the goal to equality
  -- after applying both sides to `direction`.
  ext direction
  -- `h_product` uses the product, inverse, and chain rules to differentiate the numerator
  -- multiplied by the reciprocal denominator. `congrArg` evaluates both sides of the
  -- derivative equality on `direction`.
  have h_product := congrArg
    (fun differential : StateSpace →L[ℝ] ℝ => differential direction)
    (h₁.hasFDerivAt.fun_mul
      ((hasFDerivAt_inv h_nonzero).comp state h₂.hasFDerivAt)).fderiv
  -- `simp` rewrites the right-hand side of `h_product` using real addition and multiplication.
  simp only [Function.comp_def, add_apply, smul_apply, comp_apply,
    toSpanSingleton_apply, smul_eq_mul] at h_product
  -- `simp` rewrites division as multiplication by an inverse and expresses the right-hand
  -- side of the goal using real subtraction and multiplication.
  simp only [div_eq_mul_inv, sub_apply, smul_apply, smul_eq_mul]
  -- `rw [h_product]` replaces the derivative on the left with the formula in `h_product`.
  -- `ring` proves that the resulting expressions are equal.
  rw [h_product]
  ring

/-- `fderiv_fun_div_apply` evaluates both sides of the quotient rule on `direction`, giving
`d(f/g)[direction] = df[direction]/g - (f/g²) dg[direction]`.
The functions `f` and `g` must be differentiable at `state`, with `g state ≠ 0`. -/
lemma fderiv_fun_div_apply (direction : StateSpace)
    (h₁ : DifferentiableAt ℝ stateFunction₁ state)
    (h₂ : DifferentiableAt ℝ stateFunction₂ state)
    (h_nonzero : stateFunction₂ state ≠ 0) :
    fderiv ℝ (fun st => stateFunction₁ st / stateFunction₂ st) state direction =
      (stateFunction₂ state)⁻¹ * fderiv ℝ stateFunction₁ state direction -
        (stateFunction₁ state / stateFunction₂ state ^ 2) *
          fderiv ℝ stateFunction₂ state direction := by
  -- `rw` substitutes the quotient rule from `fderiv_fun_div`.
  -- `rfl` proves the resulting equality by the definitions of scalar multiplication
  -- and subtraction of continuous linear maps.
  rw [fderiv_fun_div h₁ h₂ h_nonzero]
  rfl

/-!
## D. Simplifying total differentials
-/

/-- `simp_differential [facts]` simplifies differentials and their evaluations using a fixed
list of calculus rules and the supplied `facts` (additional rules for rewriting expressions
or unfolding definitions). For equalities of continuous linear maps, the tactic first
introduces an arbitrary `direction` and evaluates both sides on `direction`.
The tactic attempts to prove the calculus rules' differentiability and nonzero conditions
using local assumptions, `facts`, `pow_ne_zero`, and `fun_prop`. -/
syntax "simp_differential" Lean.Parser.Tactic.simpArgs : tactic

-- `first` tries to apply `ContinuousLinearMap.ext` and introduce `direction`.
-- `skip` leaves the goal unchanged if that step fails.
-- `simp only` applies the listed rules and the additional rules in `facts`.
-- `disch` attempts to prove each required condition. If the initial attempts fail, `disch`
-- simplifies the condition and its local hypotheses with `facts` before trying again.
macro_rules
  | `(tactic| simp_differential [$facts,*]) => `(tactic|
    (first | (apply ContinuousLinearMap.ext; intro direction) | skip) <;>
    simp (disch := first | assumption | (apply pow_ne_zero; assumption) |
        fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption)) |
        ((try simp only [$facts,*] at *) <;>
          first | assumption | (apply pow_ne_zero; assumption) |
            fun_prop (disch := first | assumption | (apply pow_ne_zero; assumption)))) only
      [fderiv_add, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_neg,
        fderiv_fun_mul, fderiv_fun_div_apply,
        fderiv_fun_pow, fderiv.log, fderiv_clm_apply, fderiv_comp,
        DifferentiableAt.fderiv_prodMk,
        fderiv_const_mul, fderiv_fst, fderiv_snd,
        fderiv_const_apply, comp_apply, flip_apply, map_zero, prod_apply,
        sub_apply, add_apply, neg_apply,
        smul_apply, smul_eq_mul, zero_apply, mul_zero, zero_mul, sub_zero,
        zero_sub, zero_add, add_zero, neg_mul, $facts,*])

end QuotientDifferential

/-!
## E. Recovering changes from a reference state
-/

section ReferenceStateIntegration

variable {StateSpace : Type*}
    [NormedAddCommGroup StateSpace] [NormedSpace ℝ StateSpace]
    {domain : Set StateSpace}
    {stateFunction₁ stateFunction₂ : StateSpace → ℝ}
    {state state₀ : StateSpace}

/-- `integrate_from_reference_state` proves
`stateFunction₁ state = stateFunction₁ state₀ + (stateFunction₂ state - stateFunction₂ state₀)`
when `stateFunction₁` and `stateFunction₂` are differentiable and have equal differentials
throughout an open preconnected `domain` containing `state` and the reference state `state₀`. -/
lemma integrate_from_reference_state
    (h_connected : IsPreconnected domain)
    (h₁ : ∀ state ∈ domain, DifferentiableAt ℝ stateFunction₁ state)
    (h₂ : ∀ state ∈ domain, DifferentiableAt ℝ stateFunction₂ state)
    (h_differential : ∀ state ∈ domain,
      fderiv ℝ stateFunction₁ state = fderiv ℝ stateFunction₂ state)
    (h_state : state ∈ domain) (h₀ : state₀ ∈ domain)
    -- The default proof of `h_open` attempts to prove that `domain` is open using
    -- a local assumption or `isOpen_interior`.
    (h_open : IsOpen domain := by first | assumption | exact isOpen_interior) :
    stateFunction₁ state =
      stateFunction₁ state₀ + (stateFunction₂ state - stateFunction₂ state₀) := by
  -- `exists_eq_add_of_fderiv_eq` gives a constant `C` and a proof `hC` that
  -- `stateFunction₁ st = stateFunction₂ st + C` for every `st ∈ domain`.
  -- `differentiableWithinAt` supplies differentiability on `domain` from `h₁` and `h₂`.
  obtain ⟨C, hC⟩ := h_open.exists_eq_add_of_fderiv_eq (𝕜 := ℝ)
    h_connected (fun st hst => (h₁ st hst).differentiableWithinAt)
      (fun st hst => (h₂ st hst).differentiableWithinAt) h_differential
  -- `rw` rewrites `stateFunction₁ state` and `stateFunction₁ state₀` using `hC`.
  -- `ring` proves the resulting algebraic equality.
  rw [hC h_state, hC h₀]
  ring

end ReferenceStateIntegration

/-!
## F. Differentials along state variations
-/

section StateVariations

open ContinuousLinearMap
open scoped Topology BigOperators

-- `d f state δstate` evaluates the total differential of `f` at `state` on `δstate`.
local notation "d" => fderiv ℝ

/-- `differential_along_straight_variation` proves that `d stateFunction state δstate` equals
the derivative of `stateFunction (state + ε • δstate)` with respect to `ε` at `ε = 0`.
This lemma assumes that `stateFunction` is differentiable at `state`. -/
lemma differential_along_straight_variation
    {StateSpace : Type*}
    [NormedAddCommGroup StateSpace]
    [NormedSpace ℝ StateSpace]
    {stateFunction : StateSpace → ℝ}
    {state δstate : StateSpace}
    -- `fun_prop` attempts to prove differentiability at `state` if `h_diff` is omitted.
    (h_diff : DifferentiableAt ℝ stateFunction state := by fun_prop) :
    d stateFunction state δstate =
      deriv (fun ε : ℝ =>
        stateFunction (state + ε • δstate)) 0 := by
  -- `lineDeriv_eq_fderiv` proves that the directional derivative at `state` along `δstate`
  -- equals `d stateFunction state δstate`. `symm` reverses the equality.
  -- `simpa` unfolds `lineDeriv` to match the derivative expression in the goal.
  simpa only [lineDeriv] using
    (h_diff.lineDeriv_eq_fderiv (v := δstate)).symm

/-- `variation_of_subsystem_sum` proves that the differential of the finite sum of subsystem
state functions, applied to `δstate`, equals the sum of each subsystem function's differential
applied to the corresponding variation `δstate i`.
For each subsystem `i`, `stateFunction i` must be differentiable at `state i`. -/
lemma variation_of_subsystem_sum
    {ι StateSpace : Type*}
    [Fintype ι]
    [NormedAddCommGroup StateSpace]
    [NormedSpace ℝ StateSpace]
    {stateFunction : ι → StateSpace → ℝ}
    {state δstate : ι → StateSpace}
    (h_diff : ∀ i, DifferentiableAt ℝ (stateFunction i) (state i)) :
    d (fun state : ι → StateSpace =>
        ∑ i, stateFunction i (state i)) state δstate =
      ∑ i, d (stateFunction i) (state i) (δstate i) := by
  classical
  -- `h_sub` uses the chain rule to differentiate `fun state => stateFunction i (state i)`.
  -- `hasFDerivAt_apply` gives the derivative of `fun state => state i`, which selects
  -- the state of subsystem `i`.
  have h_sub (i : ι) :=
    (h_diff i).hasFDerivAt.comp state
      (hasFDerivAt_apply (𝕜 := ℝ) i state)
  -- `h_sum` uses `HasFDerivAt.fun_sum` to add the subsystem differentials from `h_sub`.
  have h_sum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h_sub i)
  -- `DFunLike.congr_fun` evaluates both sides of `h_sum.fderiv` on `δstate`.
  -- `simpa` rewrites the right-hand side as a sum, with each subsystem differential
  -- applied to the corresponding variation `δstate i`.
  simpa only [Function.comp_def, sum_apply, comp_apply, proj_apply] using
    DFunLike.congr_fun h_sum.fderiv δstate

end StateVariations

end Thermodynamics
