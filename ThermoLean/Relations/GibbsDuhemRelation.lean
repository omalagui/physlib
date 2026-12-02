/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import ThermoLean.Relations.EulerRelation
public import Mathlib.Analysis.Calculus.FDeriv.Mul

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# The Gibbs–Duhem relation

The Gibbs–Duhem relation in the entropy representation follows by differentiating Euler's relation
and subtracting the total differential of entropy.

## i. Overview

`gibbsDuhemRelation` proves that every equilibrium state `state` in the interior of
subsystem `i`'s admissible domain `D i` satisfies `U d(1/T) + V d(P/T) - ∑ⱼ Nⱼ d(μⱼ/T) = 0`.
This lemma assumes that temperature, pressure, and every component chemical potential
are differentiable at `state`. Here `U`, `V`, and `Nⱼ` are the internal energy, volume,
and component mole numbers of `state`.

The proof of `gibbsDuhemRelation` uses `eulerRelation` to establish Euler's relation
throughout a neighborhood of `state`. The proof then differentiates Euler's relation
at `state` using the product rule. Next, the proof subtracts the differentiated Euler
relation from the entropy total differential (`entropyTotalDifferential`). As a result,
the terms involving `dS`, `dU`, `dV`, and `dNⱼ` cancel, leaving the Gibbs–Duhem relation.

## ii. Key results

- `gibbsDuhemRelation` proves `U d(1/T) + V d(P/T) - ∑ⱼ Nⱼ d(μⱼ/T) = 0`
  at every equilibrium state `state` in the interior of `D i`, assuming Postulates II and III
  and that temperature, pressure, and every component chemical potential are differentiable
  at `state`.

## iii. Table of contents

- A. Differentiability assumptions for the intensive parameters
- B. The Gibbs–Duhem relation in the entropy representation

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 3.1, p. 60, Eq. (3.8): Euler's relation in the entropy representation.
* Section 3.2, pp. 61–62, Eqs. (3.12)–(3.14): differentiation of Euler's relation
  and subtraction of the total differential in the energy representation.
* Section 3.2, p. 62, Eq. (3.18): the Gibbs–Duhem relation in the entropy representation.
-/

@[expose] public section

namespace Thermodynamics

open scoped Topology BigOperators

-- We consider a system with `r` chemical components and `n` subsystems, where `D i` is
-- the admissible domain of subsystem `i`. We assume Postulates II (`h2`) and III (`h3`).
variable {r n : ℕ} {D : Fin n → Set (EquilibriumState r)}
    (h2 : Postulate2 (D := D))
    (h3 : Postulate3 (D := D) h2.entropy (entropyFundamentalRelation h2))
    (i : Fin n)

-- For subsystem `i`, `S`, `T`, `P`, and `μ j` denote entropy, temperature, pressure,
-- and the chemical potential of component `j` as functions of the equilibrium state.
local notation "S" => entropyFundamentalRelation h2 i
local notation "T" => temperature h2 i
local notation "P" => pressure h2 i
local notation "μ" => (fun j => chemicalPotential h2 j i)

-- `d f state` is the total differential of `f` at `state`.
local notation "d" => fderiv ℝ

-- `U`, `V`, and `N j` extract a state's internal energy, volume, and component `j`'s mole number.
local notation "U" => (Prod.fst : EquilibriumState r → ℝ)
local notation "V" => (Prod.fst ∘ Prod.snd : EquilibriumState r → ℝ)
local notation "N" =>
  (fun j (state : EquilibriumState r) => Prod.snd (Prod.snd state) j)

section DifferentiableIntensiveParameters

/-!
## A. Differentiability assumptions for the intensive parameters

`hT` assumes that temperature is differentiable at `state`, and `hP` assumes that pressure
is differentiable at `state`. `hμ` assumes that the chemical potential of every component `j`
is differentiable at `state`. The proof of `gibbsDuhemRelation` uses Postulates II and III
together with `hT`, `hP`, and `hμ` to differentiate Euler's relation at `state`.
-/

variable (state : EquilibriumState r)
    (hT : DifferentiableAt ℝ (temperature h2 i) state)
    (hP : DifferentiableAt ℝ (pressure h2 i) state)
    (hμ : ∀ j : Fin r,
      DifferentiableAt ℝ (chemicalPotential h2 j i) state)

-- `include` adds Postulate III and the differentiability assumptions to `gibbsDuhemRelation`.
include h3 hT hP hμ

/-!
## B. The Gibbs–Duhem relation in the entropy representation
-/

/-- `gibbsDuhemRelation` proves `U d(1/T) + V d(P/T) - ∑ⱼ Nⱼ d(μⱼ/T) = 0`
at `state` in the interior of `D i`, assuming `T`, `P`, and every `μ j` are differentiable at `state`.
The equality is between total differentials and therefore holds on every state variation. -/
lemma gibbsDuhemRelation (h_interior : state ∈ interior (D i)) :
    U state • d (fun state' => 1 / T state') state +
      V state • d (fun state' => P state' / T state') state -
      ∑ j, N j state • d (fun state' => μ j state' / T state') state = 0 := by
  -- `hT_ne` uses `temperature_pos` to obtain `T state > 0`, then `ne_of_gt` to obtain `T state ≠ 0`.
  have hT_ne : T state ≠ 0 :=
    ne_of_gt (temperature_pos h2 h3 i state h_interior)
  -- `h1T` uses `fun_inv` with differentiability of `T` (`hT`) and `T state ≠ 0` (`hT_ne`)
  -- to prove differentiability of `1/T` at `state`.
  have h1T : DifferentiableAt ℝ (fun state' => 1 / T state') state := by
    simpa only [one_div] using hT.fun_inv hT_ne
  -- `hPT` uses `fun_mul` to prove differentiability of `P * (1/T)` at `state`, then `simpa`
  -- rewrites the product as `P/T`.
  have hPT : DifferentiableAt ℝ (fun state' => P state' / T state') state := by
    simpa only [div_eq_mul_inv] using hP.fun_mul (hT.fun_inv hT_ne)
  -- `hμT` proves that `μ j/T` is differentiable at `state` for every component `j`, using
  -- `fun_mul` for `μ j * (1/T)` and `simpa` to rewrite the product as `μ j/T`.
  have hμT : ∀ j,
      DifferentiableAt ℝ (fun state' => μ j state' / T state') state := by
    intro j
    simpa only [div_eq_mul_inv] using (hμ j).fun_mul (hT.fun_inv hT_ne)
  -- `h_euler` proves Euler's relation throughout a neighborhood of `state` (`=ᶠ[𝓝 state]`).
  -- `filter_upwards` supplies `hst : state' ∈ interior (D i)` to apply `eulerRelation` at `state'`.
  have h_euler : S =ᶠ[𝓝 state]
      (fun state' => (1 / T state') * state'.U + (P state' / T state') * state'.V -
        ∑ j, (μ j state' / T state') * state'.N j) := by
    filter_upwards [isOpen_interior.mem_nhds h_interior] with state' hst
    exact eulerRelation h2 h3 i state' hst
  -- `h_diff` uses `h_euler.fderiv_eq` to equate the derivatives of both sides of Euler's relation.
  -- `simpa` applies the sum, difference, and product rules.
  -- `fun_prop` proves the differentiability conditions needed to apply the derivative rules.
  have h_diff :
      d S state = (1 / T state) • d U state +
        state.U • d (fun state' => 1 / T state') state +
        ((P state / T state) • d V state +
          state.V • d (fun state' => P state' / T state') state) -
        ∑ j, ((μ j state / T state) • d (N j) state +
          state.N j • d (fun state' => μ j state' / T state') state) := by
    simpa (disch := (intros; fun_prop)) only [fderiv_fun_add, fderiv_fun_sub,
      fderiv_fun_mul, fderiv_fun_sum, EquilibriumState.U, EquilibriumState.V,
      EquilibriumState.N, Function.comp_def] using h_euler.fderiv_eq (𝕜 := ℝ)
  -- `h_total` uses `entropyTotalDifferential` to obtain
  -- `dS = (1/T) dU + (P/T) dV - ∑ⱼ (μⱼ/T) dNⱼ`.
  have h_total := entropyTotalDifferential h2 h3 i state h_interior
  -- `dsimp` unfolds `EquilibriumState.V` and function composition so the volume terms in
  -- `h_total`, `h_diff`, and the goal have the same form.
  dsimp only [EquilibriumState.V, Function.comp_def] at h_total h_diff ⊢
  -- `sum_add_distrib` splits the sum in `h_diff` into a sum of terms involving `d(N j)`
  -- and a sum of terms involving `d(μ j/T)`.
  rw [Finset.sum_add_distrib] at h_diff
  -- `linear_combination` subtracts `h_diff` from `h_total`.
  -- `abel` cancels the terms involving `dS`, `dU`, `dV`, and `dNⱼ`, giving the Gibbs–Duhem relation.
  linear_combination (norm := abel) h_total - h_diff

end DifferentiableIntensiveParameters

end Thermodynamics
