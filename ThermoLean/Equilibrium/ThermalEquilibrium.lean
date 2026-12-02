/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/

import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ThermoLean.Mathematics
import ThermoLean.Relations.FundamentalRelations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Thermal equilibrium of two subsystems

Equality of inverse temperatures from entropy maximization under thermal constraints.

## i. Overview

`thermal_equilibrium_inverse_temperatures_eq` proves `1/T₀ = 1/T₁` for two subsystems
in mutual thermal equilibrium, each with `r` chemical components. The subsystems can
exchange energy while their total energy, individual volumes, and component mole numbers
remain fixed. Here `Tᵢ = temperature h2 i (state_f i)` is the temperature of subsystem
`i` at its final state. The subscripts `0` and `1` label the two subsystems.

To prove `1/T₀ = 1/T₁`, we first need to relate the composite entropy to the sum of the
two subsystem entropies. Postulate II supplies the composite entropy `h2.entropy` and
the subsystem entropies `S_sub i = entropyFundamentalRelation h2 i`. The notation `S`
denotes `subsystemEntropySum S_sub`, the sum of the two subsystem entropies.
Postulate III identifies `h2.entropy` with `S` at any composite state `state` for which
each subsystem state `state i` lies in its domain `D i`. The lemma
`isEntropyMaximum_subsystemEntropySum` then uses this equality to show that if
`state_f` maximizes `h2.entropy` under the constraints imposed by `thermalWalls`
relative to `state_0`, then `state_f` also maximizes `S` under those same constraints.

Since `S` is differentiable at `state_f`, this entropy maximum implies that `S`’s
first-order change vanishes along the admissible variation `δstate`. To use the entropy
maximum at `state_f` along the variation `δstate`, the nearby states must remain
admissible. The hypothesis `h_admissible` requires `state_f + ε • δstate` to belong to
`constrainedStates D thermalWalls state_0` for all real `ε` sufficiently close to `0`.
Thus, for each such `ε`, the composite state `state_f + ε • δstate` satisfies the
thermal constraints fixed by `state_0`, and each subsystem state
`(state_f + ε • δstate) i` lies in its domain `D i`.

For any composite state function `F`, including the entropy sum `S`, we write
`δF = d F state_f δstate` for the differential of `F` at `state_f` evaluated on the
variation `δstate`. Similarly, for a state function `Fᵢ` of subsystem `i`, we write
`δFᵢ = d Fᵢ (state_f i) (δstate i)` for the differential of `Fᵢ` at `state_f i`
evaluated on the subsystem variation `δstate i`.

`thermal_energy_variation_eq_neg` proves `δU₁ = -δU₀` along the admissible variation.
First, `thermal_constraints` gives conservation of total energy along the nearby states.
Next, `thermal_total_energy_differential_eq_zero` differentiates this constant total
energy to obtain `δ(U₀ + U₁) = 0`. The proof of `thermal_energy_variation_eq_neg` then
uses `energy_differential_additivity_two` to write `δU₀ + δU₁ = 0` and rearranges
the equality.

`thermal_equilibrium_entropy_differential_eq_zero` proves `δS = 0` at equilibrium.
The proof first uses `isEntropyMaximum_subsystemEntropySum` to obtain an entropy
maximum for `S` at `state_f`. The proof then uses `differential_along_straight_variation`
to express `δS` as the derivative of `S (state_f + ε • δstate)` at `ε = 0`.
Finally, `lineDeriv_eq_zero` gives zero derivative at the maximum along the admissible
variation.

`thermal_entropy_differential` proves `δS = (1/T₀) δU₀ + (1/T₁) δU₁`.
The proof first applies `entropyTotalDifferential_apply` to each subsystem.
Next, `thermal_volume_variation_eq_zero` and `thermal_mole_number_variation_eq_zero`
remove the volume and mole-number terms, giving `δSᵢ = (1/Tᵢ) δUᵢ`.
The proof then uses `entropy_differential_additivity_two` to add the two subsystem
entropy variations.

`thermal_entropy_differential_reduced` then substitutes `δU₁ = -δU₀` to obtain
`δS = (1/T₀ - 1/T₁) δU₀`. Finally, `thermal_equilibrium_inverse_temperatures_eq`
combines `thermal_equilibrium_entropy_differential_eq_zero` with
`thermal_entropy_differential_reduced` to obtain `(1/T₀ - 1/T₁) δU₀ = 0`.
The theorem assumes that the internal energy variation of subsystem `0` is
nonzero (`δU₀ ≠ 0`), so the factor `1/T₀ - 1/T₁` must vanish. This gives
`1/T₀ = 1/T₁` as a necessary condition for mutual thermal equilibrium under
the stated assumptions.

## ii. Key results

- `thermal_constraints` proves that `state_f` agrees with `state_0` on the
  total energy of subsystems `0` and `1`, the volume of each subsystem, and
  the mole number of each chemical component in each subsystem.
- `energy_differential_additivity_two` proves `δ(U₀ + U₁) = δU₀ + δU₁`.
- `thermal_total_energy_differential_eq_zero` proves `δ(U₀ + U₁) = 0`
  along an admissible thermal variation.
- `thermal_energy_variation_eq_neg` proves `δU₁ = -δU₀`
  along an admissible thermal variation.
- `thermal_equilibrium_entropy_differential_eq_zero` proves `δS = 0`
  at equilibrium along an admissible thermal variation.
- `entropy_differential_additivity_two` proves `δS = δS₀ + δS₁`.
- `thermal_volume_variation_eq_zero` proves `δVᵢ = 0` for each subsystem
  along an admissible thermal variation.
- `thermal_mole_number_variation_eq_zero` proves `δNᵢⱼ = 0` for each component
  in each subsystem along an admissible thermal variation.
- `thermal_entropy_differential` proves `δS = (1/T₀) δU₀ + (1/T₁) δU₁`.
- `thermal_entropy_differential_reduced` proves `δS = (1/T₀ - 1/T₁) δU₀`.
- `thermal_equilibrium_inverse_temperatures_eq` proves `1/T₀ = 1/T₁`
  at equilibrium when the admissible variation satisfies `δU₀ ≠ 0`.

## iii. Table of contents

- A. Thermal constraints
- B. State variations and energy conservation
- C. Entropy stationarity and subsystem variations
- D. Entropy variation and equality of inverse temperatures

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 2.4, p. 43, Eq. (2.30) and the preceding setup: conservation of total energy
  with each subsystem's volume and component mole numbers fixed.
* Section 2.4, p. 43, Eqs. (2.31)–(2.33): entropy stationarity, entropy additivity,
  and the entropy differential in terms of subsystem energy variations.
* Section 2.4, p. 44, Eqs. (2.34)–(2.36): the temperature coefficients in the entropy
  differential and the reduction using energy conservation.
* Section 2.4, p. 44, Eq. (2.37): equality of inverse temperatures at equilibrium.

This development was informed by Nathaneal Sajan's fundamental-relation work.
-/

namespace Thermodynamics

open Set Filter EquilibriumState ContinuousLinearMap
open scoped Topology BigOperators

section ThermalEquilibrium

-- We consider two subsystems, each with `r` chemical components. `D i` is the domain
-- of subsystem `i`. `state_0` fixes the conserved quantities, and `state_f` is the
-- state at which the differentials are evaluated.
variable {r : ℕ}
    {D : Fin 2 → Set (EquilibriumState r)}
    {state_0 state_f : CompositeState r 2}

-- `h2` and `h3` assume Postulates II and III for these subsystem domains.
variable
    (h2 : Postulate2 (D := D))
    (h3 : Postulate3 (D := D)
      h2.entropy (entropyFundamentalRelation h2))

-- `S_sub i` is the entropy function of subsystem `i` supplied by Postulate II.
local notation "S_sub" => entropyFundamentalRelation h2

-- `S` is the sum of the subsystem entropies. Postulate III identifies this sum
-- with `h2.entropy` on states in the subsystem domains.
local notation "S" => subsystemEntropySum S_sub

-- `d F state` is the total differential of `F` at `state`, expressed as a continuous
-- linear map that acts on state variations.
local notation "d" => fderiv ℝ

/-!
## A. Thermal constraints
-/

/-- `thermalWalls` restricts the total energy of the two subsystems while allowing
energy exchange between them. The walls also fix each subsystem's volume and component
mole numbers. `restrictsEnergy` holds only for the set of both subsystems. -/
def thermalWalls (subsystems : Finset (Fin 2)) : Wall r where
  restrictsEnergy := subsystems = Finset.univ
  restrictsVolume := True
  restrictsMoleNumber := fun _ => True

/-- `thermal_constraints` proves that total energy, each subsystem's volume, and
each component's mole number agree at `state_0` and `state_f`, assuming
`Constraints thermalWalls state_0 state_f` (Callen, Section 2.4, p. 43, Eq. (2.30)
and the preceding setup). The proof applies the energy constraint to both subsystems
and the volume and mole-number constraints to each subsystem separately. -/
lemma thermal_constraints
    (h_constraints : Constraints thermalWalls state_0 state_f) :
    (state_f 0).U + (state_f 1).U = (state_0 0).U + (state_0 1).U ∧
    ∀ i, (state_f i).V = (state_0 i).V ∧ (state_f i).N = (state_0 i).N := by
  -- `constructor` separates conservation of total energy from the subsystem constraints.
  constructor
  -- The constraint on `Finset.univ` fixes the total energy. `Fin.sum_univ_two`
  -- writes the sum explicitly as the energies of subsystems `0` and `1`.
  · simpa [Fin.sum_univ_two] using
      (h_constraints Finset.univ).1 rfl
  -- The constraints on `{i}` fix the volume and component mole numbers of subsystem `i`.
  · intro i
    constructor
    · simpa using (h_constraints {i}).2.1 trivial
    -- `funext j` reduces equality of the mole-number functions to equality for component `j`.
    · funext j
      simpa using (h_constraints {i}).2.2 j trivial

/-!
## B. State variations and energy conservation
-/

-- `δstate` is the supplied composite-state variation. `δstate i` is the variation
-- of subsystem `i`; the same `δstate` is used throughout the derivation.
variable (δstate : CompositeState r 2)

-- For a composite state function `F`, `δ F` evaluates its differential at `state_f`
-- on `δstate`.
local notation:max "δ " stateFunction:max =>
  d stateFunction state_f δstate

-- For a family of subsystem state functions `F`, `δ F i` evaluates the differential
-- of `F i` at `state_f i` on `δstate i`.
local notation:max "δ " stateFunctions:max i:max =>
  d (stateFunctions i) (state_f i) (δstate i)

-- `totalEnergy` is the sum of the two subsystem internal energies.
local notation "totalEnergy" =>
  (fun state : CompositeState r 2 =>
    EquilibriumState.U (state 0) + EquilibriumState.U (state 1))

-- `U_sub i`, `V_sub i`, and `N_sub j i` extract subsystem `i`'s internal energy,
-- volume, and mole number of component `j`, respectively.
local notation "U_sub" =>
  (fun _ : Fin 2 => (EquilibriumState.U : EquilibriumState r → ℝ))

local notation "V_sub" =>
  (fun _ : Fin 2 => (EquilibriumState.V : EquilibriumState r → ℝ))

local notation "N_sub" =>
  (fun (j : Fin r) (_ : Fin 2) (state : EquilibriumState r) =>
    EquilibriumState.N state j)

-- `T i` is the temperature of subsystem `i` at `state_f i`.
local notation "T" =>
  (fun i : Fin 2 => temperature h2 i (state_f i))

-- For all real `ε` sufficiently close to `0`, `h_admissible` requires the nearby
-- composite state `state_f + ε • δstate` to satisfy the thermal constraints and
-- each nearby subsystem state `(state_f + ε • δstate) i` to lie in its domain `D i`.
-- `h_interior` assumes that each `state_f i` lies in `interior (D i)`.
variable
    (h_admissible : ∀ᶠ ε in 𝓝 (0 : ℝ),
      state_f + ε • δstate ∈
        constrainedStates D thermalWalls state_0)
    (h_interior : ∀ i, state_f i ∈ interior (D i))

/-- `energy_differential_additivity_two` proves `δ(U₀ + U₁) = δU₀ + δU₁`
at `state_f` for the supplied variation `δstate`. The proof specializes
`variation_of_subsystem_sum` to the two subsystem energy functions.
The lemma requires no admissibility or equilibrium assumption. -/
lemma energy_differential_additivity_two :
    δ totalEnergy = δ U_sub 0 + δ U_sub 1 := by
  -- `variation_of_subsystem_sum` differentiates the sum of subsystem energies.
  -- `fun_prop` proves differentiability of the energy functions, and
  -- `Fin.sum_univ_two` expands the sum over the two subsystems.
  simpa only [Fin.sum_univ_two] using
    (variation_of_subsystem_sum
      (stateFunction := U_sub) (state := state_f) (δstate := δstate)
      (by intro i; fun_prop))

include h_admissible in
/-- `thermal_total_energy_differential_eq_zero` proves `δ(U₀ + U₁) = 0`
along an admissible thermal variation, as a differential consequence of total-energy
conservation (Callen, Eq. (2.30)). The proof uses `thermal_constraints` to show that
total energy is constant along the nearby states, then differentiates that constant. -/
lemma thermal_total_energy_differential_eq_zero :
    δ totalEnergy = 0 := by
  -- `h_admissible_energy` uses `thermal_constraints` to show that total energy along
  -- the nearby states equals the fixed total energy at `state_0`.
  have h_admissible_energy : ∀ᶠ ε in 𝓝 (0 : ℝ),
      totalEnergy (state_f + ε • δstate) = totalEnergy state_0 :=
    h_admissible.mono fun ε hε => (thermal_constraints hε.2.1).1
  -- `Filter.EventuallyEq.deriv_eq` equates the derivatives of the nearby energy
  -- function and the constant. `differential_along_straight_variation` identifies
  -- the energy derivative with `δ totalEnergy`; `deriv_const` makes the derivative
  -- of the constant zero.
  simpa only [differential_along_straight_variation
    (stateFunction := totalEnergy) (state := state_f) (δstate := δstate),
    deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_energy

include h_admissible in
/-- `thermal_energy_variation_eq_neg` proves `δU₁ = -δU₀` along an admissible
thermal variation (Callen, Eq. (2.35)). The proof combines
`thermal_total_energy_differential_eq_zero` with `energy_differential_additivity_two`
to obtain `δU₀ + δU₁ = 0`, then rearranges the equality. -/
lemma thermal_energy_variation_eq_neg :
    δ U_sub 1 = -(δ U_sub 0) := by
  -- `h_sum` obtains zero total-energy variation from admissibility.
  have h_sum := thermal_total_energy_differential_eq_zero δstate h_admissible
  -- `rw` expresses the total variation as the sum of subsystem variations.
  -- `linarith` then rearranges `δU₀ + δU₁ = 0`.
  rw [energy_differential_additivity_two] at h_sum
  linarith only [h_sum]

/-!
## C. Entropy stationarity and subsystem variations
-/

include h3 h_interior h_admissible in
/-- `thermal_equilibrium_entropy_differential_eq_zero` proves `δS = 0` at
composite equilibrium along an admissible thermal variation (Callen, Eq. (2.31)).
The proof first obtains an entropy maximum for `S` from
`isEntropyMaximum_subsystemEntropySum`. The proof then expresses `δS` as the derivative
along the straight variation and applies `lineDeriv_eq_zero` at the maximum. -/
lemma thermal_equilibrium_entropy_differential_eq_zero
    (h_eq : h2.IsCompositeEquilibrium thermalWalls state_0 state_f) :
    δ S = 0 := by
  -- `h_max` obtains the entropy-maximum property for `S`, the sum of subsystem
  -- entropies, from the equilibrium assumption `h_eq`.
  have h_max := isEntropyMaximum_subsystemEntropySum h2 h3 h_eq
  -- `differential_along_straight_variation` expresses `δS` as the derivative of
  -- `S (state_f + ε • δstate)` at zero. Postulate III and `h_interior` supply
  -- differentiability of the entropy sum.
  rw [differential_along_straight_variation
    (h3.differentiable.subsystemEntropySum h_interior)]
  -- `lineDeriv_eq_zero` gives zero derivative at the entropy maximum because
  -- `h_admissible` keeps the nearby states in the constrained set.
  exact h_max.2.2.lineDeriv_eq_zero h_admissible

include h3 h_interior in
/-- `entropy_differential_additivity_two` proves `δS = δS₀ + δS₁` at `state_f`,
as a differential consequence of entropy additivity (Callen, Eq. (2.32)).
The proof applies `variation_of_subsystem_sum` using subsystem entropy differentiability
from Postulate III and interior membership. The lemma requires no admissibility
or equilibrium assumption. -/
lemma entropy_differential_additivity_two :
    δ S = δ S_sub 0 + δ S_sub 1 := by
  -- `unfold` writes `S` as the sum of subsystem entropies.
  unfold Thermodynamics.subsystemEntropySum
  -- `variation_of_subsystem_sum` differentiates the entropy sum using subsystem
  -- differentiability from Postulate III. `Fin.sum_univ_two` expands the two terms.
  simpa only [Fin.sum_univ_two] using
    (variation_of_subsystem_sum
      (stateFunction := S_sub) (state := state_f) (δstate := δstate)
      (fun i => h3.differentiable.subsystem i (state_f i) (h_interior i)))

include h_admissible in
/-- `thermal_volume_variation_eq_zero` proves `δVᵢ = 0` for subsystem `i`
along an admissible thermal variation. The proof uses `thermal_constraints` to show
that the subsystem's volume is constant along the nearby states, then differentiates
that constant. -/
lemma thermal_volume_variation_eq_zero (i : Fin 2) :
    δ V_sub i = 0 := by
  -- `h_admissible_volume` uses `thermal_constraints` to show that subsystem `i`'s
  -- volume along the nearby states equals its volume at `state_0 i`.
  have h_admissible_volume : ∀ᶠ ε in 𝓝 (0 : ℝ),
      V_sub i (state_f i + ε • δstate i) = V_sub i (state_0 i) :=
    h_admissible.mono fun ε hε =>
      ((thermal_constraints hε.2.1).2 i).1
  -- `Filter.EventuallyEq.deriv_eq` equates the derivative along the straight
  -- variation with the derivative of the constant volume.
  -- `differential_along_straight_variation` identifies the volume derivative with
  -- `δ V_sub i`; `deriv_const` makes the derivative of the constant zero.
  simpa only [differential_along_straight_variation
    (stateFunction := V_sub i) (state := state_f i)
    (δstate := δstate i), deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_volume

include h_admissible in
/-- `thermal_mole_number_variation_eq_zero` proves `δNᵢⱼ = 0` for component `j`
in subsystem `i` along an admissible thermal variation. The proof uses
`thermal_constraints` to show that the component's mole number is constant along
the nearby states, then differentiates that constant. -/
lemma thermal_mole_number_variation_eq_zero
    (i : Fin 2) (j : Fin r) :
    δ (N_sub j) i = 0 := by
  -- `h_admissible_moles` uses `thermal_constraints` to fix the mole-number function
  -- along the nearby states. `congrFun` evaluates the equality at component `j`.
  have h_admissible_moles : ∀ᶠ ε in 𝓝 (0 : ℝ),
      N_sub j i (state_f i + ε • δstate i) =
        N_sub j i (state_0 i) :=
    h_admissible.mono fun ε hε =>
      congrFun (((thermal_constraints hε.2.1).2 i).2) j
  -- `Filter.EventuallyEq.deriv_eq` equates the derivative along the straight
  -- variation with the derivative of the constant mole number.
  -- `differential_along_straight_variation` identifies the mole-number derivative
  -- with `δ (N_sub j) i`; `deriv_const` makes the derivative of the constant zero.
  simpa only [differential_along_straight_variation
    (stateFunction := N_sub j i) (state := state_f i)
    (δstate := δstate i), deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_moles

/-!
## D. Entropy variation and equality of inverse temperatures
-/

include h3 h_interior h_admissible in
/-- `thermal_entropy_differential` proves `δS = (1/T₀) δU₀ + (1/T₁) δU₁`
along an admissible thermal variation (Callen, Eqs. (2.33)–(2.34)).
The proof applies `entropyTotalDifferential_apply` to each subsystem, removes the zero
volume and mole-number variations, and uses `entropy_differential_additivity_two`
to add the two subsystem contributions. The lemma requires no equilibrium assumption. -/
lemma thermal_entropy_differential :
    δ S = (1 / T 0) * δ U_sub 0 + (1 / T 1) * δ U_sub 1 := by
  -- `h_sub` proves that only the energy term contributes to each subsystem's entropy
  -- variation. `entropyTotalDifferential_apply` gives the full differential, and
  -- the zero-variation lemmas remove its volume and component mole-number terms.
  have h_sub (i : Fin 2) :
      δ S_sub i = (1 / T i) * δ U_sub i := by
    simpa only [thermal_volume_variation_eq_zero δstate h_admissible i,
      thermal_mole_number_variation_eq_zero δstate h_admissible i,
      mul_zero, add_zero, Finset.sum_const_zero, sub_zero] using
      entropyTotalDifferential_apply h2 h3 i (state_f i)
        (h_interior i) (δstate i)
  -- `rw` expands `δS` into its two subsystem contributions and substitutes `h_sub`
  -- for each contribution.
  rw [entropy_differential_additivity_two h2 h3 δstate h_interior, h_sub 0, h_sub 1]

include h3 h_interior h_admissible in
/-- `thermal_entropy_differential_reduced` proves `δS = (1/T₀ - 1/T₁) δU₀`
along an admissible thermal variation (Callen, Eq. (2.36)). The proof substitutes
`thermal_energy_variation_eq_neg` into `thermal_entropy_differential` and factors out
`δU₀`. The lemma requires no equilibrium assumption. -/
lemma thermal_entropy_differential_reduced :
    δ S = (1 / T 0 - 1 / T 1) * δ U_sub 0 := by
  -- `rw` substitutes the entropy-variation formula, then replaces `δU₁` with `-δU₀`.
  rw [thermal_entropy_differential h2 h3 δstate h_admissible h_interior,
    thermal_energy_variation_eq_neg δstate h_admissible]
  -- `ring` factors out the remaining subsystem energy variation `δU₀`.
  ring

include h3 h_interior h_admissible in
/-- `thermal_equilibrium_inverse_temperatures_eq` proves `1/T₀ = 1/T₁` at
composite equilibrium when the supplied admissible variation satisfies `δU₀ ≠ 0`
(Callen, Eq. (2.37)). The proof combines entropy stationarity with
`thermal_entropy_differential_reduced` to obtain `(1/T₀ - 1/T₁) δU₀ = 0`.
The hypothesis `h_exchange` excludes a zero energy variation, so the difference of
inverse temperatures vanishes. The theorem assumes the supplied variation is admissible
and has nonzero energy variation; the theorem does not construct such a variation. -/
lemma thermal_equilibrium_inverse_temperatures_eq
    (h_eq : h2.IsCompositeEquilibrium thermalWalls state_0 state_f)
    (h_exchange : δ U_sub 0 ≠ 0) :
    1 / T 0 = 1 / T 1 := by
  -- `h_zero` obtains `δS = 0` from the equilibrium and admissibility assumptions.
  have h_zero := thermal_equilibrium_entropy_differential_eq_zero
    h2 h3 δstate h_admissible h_interior h_eq
  -- `rw` substitutes the reduced entropy variation into `h_zero`, giving
  -- `(1/T₀ - 1/T₁) δU₀ = 0`.
  rw [thermal_entropy_differential_reduced
    h2 h3 δstate h_admissible h_interior] at h_zero
  -- `mul_eq_zero` gives that one factor vanishes. `h_exchange` excludes `δU₀ = 0`,
  -- and `sub_eq_zero` converts the vanishing difference into equality of inverses.
  exact sub_eq_zero.mp ((mul_eq_zero.mp h_zero).resolve_right h_exchange)

end ThermalEquilibrium

end Thermodynamics
