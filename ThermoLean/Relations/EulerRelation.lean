/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import ThermoLean.Relations.FundamentalRelations
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Euler's relation

Euler's relation in the entropy representation follows from the degree-one homogeneity of subsystem entropy.

## i. Overview

`entropyEulerRelation` shows that the derivative of `S (scale • state)` with respect to `scale`
at `1` equals `S state` for every state in the interior of `D i`. Here `S` is the entropy
function supplied by `Postulate2` for subsystem `i`, and `scale • state` is the state obtained
by multiplying its internal energy, volume, and all component mole numbers by `scale`.

For positive `scale`, the `homogeneous` field of `Postulate3` gives
`S (scale • state) = scale • S state` whenever both the original and scaled states lie in `D i`.
Since `state` lies in the interior of `D i`, the scaling identity holds for all scales
sufficiently close to `1`. Differentiating both sides with respect to `scale` at `1`
gives `d S state state = S state`.

`eulerRelation` evaluates both sides of `entropyTotalDifferential` on the scaling direction
`state`. By `entropyEulerRelation`, the left side equals `S state`. On the right, the
coordinate differentials give the internal energy `U`, volume `V`, and component mole
numbers `Nⱼ`, so `S = U/T + (P/T) V - ∑ⱼ (μⱼ/T) Nⱼ`.

## ii. Key results

- `entropyEulerRelation` proves `d S state state = S state` for every `state` in the interior
  of `D i`. The left side evaluates the entropy differential `d S state` along the direction
  that scales `U`, `V`, and all component mole numbers together.

- `eulerRelation` expresses the entropy of subsystem `i` at each state in the interior of
  `D i` as `S = U/T + (P/T) V - ∑ⱼ (μⱼ/T) Nⱼ`.

## iii. Table of contents

- A. The entropy differential along the scaling direction
- B. Euler's relation in the entropy representation

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 1.10, p. 29, Eq. (1.6): degree-one homogeneity of entropy.
* Section 3.1, pp. 59–60, Eqs. (3.1)–(3.4): differentiation of the energy scaling law
  with respect to the common scale factor.
* Section 3.1, p. 60, Eq. (3.8): Euler's relation in the entropy representation.
-/

@[expose] public section

namespace Thermodynamics

/-!
## A. The entropy differential along the scaling direction
-/

open ContinuousLinearMap
open scoped Topology BigOperators

-- We consider a system with `r` chemical components and `n` subsystems, where `D i` is the admissible
-- domain of subsystem `i`. We assume this system satisfies Postulates II (`h2`) and III (`h3`).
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
-- `d` denotes the total differential, so `d f state` is the differential of `f` at `state`.
local notation "d" => fderiv ℝ
-- `U`, `V`, and `N j` select internal energy, volume, and the mole number of component `j`.
local notation "U" => EquilibriumState.U
local notation "V" => EquilibriumState.V
local notation "N" =>
  (fun j (state : EquilibriumState _) => Prod.snd (Prod.snd state) j)

include h3

/-- `entropyEulerRelation` proves `d S state state = S state` for every `state` in the interior
of `D i`. On the left-hand side, the first occurrence of `state` specifies where `S` is
differentiated. The second occurrence is the input vector to `d S state` and equals the derivative
of `scale • state` with respect to `scale` at `scale = 1`. -/
lemma entropyEulerRelation
    (state : EquilibriumState r) (h_interior : state ∈ interior (D i)) :
    d S state state = S state := by
  -- `h_scaled` proves that `scale • state ∈ D i` for all scales sufficiently close to `1`
  -- (`∀ᶠ scale : ℝ in 𝓝 1`), using continuity of scaling and `h_interior`.
  have h_scaled : ∀ᶠ scale : ℝ in 𝓝 1, scale • state ∈ D i := by
    exact (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp h_interior)
  -- `h_homogeneous` proves `S (scale • state) = scale • S state` for all scales sufficiently close to `1`
  -- (`=ᶠ[𝓝 1]`). Its proof uses `filter_upwards` to obtain `scale • state ∈ D i` and `0 < scale`,
  -- then applies `h3.homogeneous` to establish the equality.
  have h_homogeneous : (fun scale : ℝ => S (scale • state)) =ᶠ[𝓝 1]
      (fun scale => scale • S state) := by
    filter_upwards [h_scaled, eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)]
      with scale h_allowed h_positive
    exact h3.homogeneous i scale h_positive state
      (interior_subset h_interior) h_allowed
  -- `h_derivative` proves that `S` has Fréchet derivative `d S state` at `state`, using Postulate III.
  have h_derivative :=
    (h3.differentiable.subsystem i state h_interior).hasFDerivAt
  -- `apply_self_eq_smul_of_eventuallyEq` differentiates the equality in `h_homogeneous` at `scale = 1`.
  -- `simpa` simplifies the result to `d S state state = S state`.
  simpa using h_derivative.apply_self_eq_smul_of_eventuallyEq
    (hasDerivAt_id' (1 : ℝ)) h_homogeneous

/-!
## B. Euler's relation in the entropy representation
-/

/-- `eulerRelation` proves that the entropy of subsystem `i` at each state in the interior of `D i`
is given by `S = U/T + (P/T) V - ∑ⱼ (μⱼ/T) Nⱼ`. -/
lemma eulerRelation
    (state : EquilibriumState r) (h_interior : state ∈ interior (D i)) :
    S state = (1 / T state) * U state + (P state / T state) * V state -
      ∑ j, (μ j state / T state) * N j state := by
  -- `h_scaling` proves `d S state state = S state` using `entropyEulerRelation`.
  have h_scaling := entropyEulerRelation h2 h3 i state h_interior
  -- `h_diff` uses `congrArg` to evaluate both sides of `entropyTotalDifferential` on the scaling direction `state`.
  have h_diff := congrArg (fun differential : EquilibriumState r →L[ℝ] ℝ =>
    differential state) (entropyTotalDifferential h2 h3 i state h_interior)
  -- On the left of `h_diff`, `simpa` uses `h_scaling` to replace `d S state state` with `S state`.
  -- On the right, it replaces `d U state state`, `d V state state`, and `d (N j) state state`
  -- with `U state`, `V state`, and `N j state`, respectively.
  simpa [h_scaling, Function.comp_def, fderiv.fst, fderiv.snd, fderiv_apply,
    differentiableAt_snd, DifferentiableAt.snd, smul_eq_mul, sum_apply] using h_diff

end Thermodynamics
