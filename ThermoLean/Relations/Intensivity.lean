/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import ThermoLean.Relations.FundamentalRelations
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Intensive thermodynamic parameters

Temperature, pressure, and chemical potentials are unchanged by positive scaling of the state.

## i. Overview

`entropyDifferential_smul` proves `d S (scale • state) = d S state` for subsystem `i`.
The lemma assumes `0 < scale` and that both `state` and `scale • state` lie in the interior
of the admissible domain `D i`. Here `S` is subsystem `i`'s entropy function, and
`scale • state` is the state obtained by multiplying internal energy, volume, and every
component mole number by `scale`. The domain need not be closed under all positive scalings.

The proof of `entropyDifferential_smul` uses the `homogeneous` field of `Postulate3` to
establish `S (scale • nearby) = scale * S nearby` throughout a neighborhood of `state`.
The proof then differentiates the entropy homogeneity identity with respect to `nearby`
at `nearby = state`, keeping `scale` fixed. Differentiation gives
`scale • d S (scale • state) = scale • d S state`. The proof cancels the nonzero factor
`scale` to obtain `d S (scale • state) = d S state`.

`temperature_smul`, `pressure_smul`, and `chemicalPotential_smul` prove that temperature,
pressure, and every component chemical potential are unchanged when `state` is replaced
by `scale • state`. The three proofs unfold the parameter definitions and use
`entropyDifferential_smul` to replace `d S (scale • state)` with `d S state`.

## ii. Key results

All four lemmas assume Postulates II and III, `0 < scale`, and that both `state` and
`scale • state` lie in the interior of subsystem `i`'s admissible domain `D i`.

- `entropyDifferential_smul` proves `d S (scale • state) = d S state`.
- `temperature_smul` proves `T (scale • state) = T state`.
- `pressure_smul` proves `P (scale • state) = P state`.
- `chemicalPotential_smul` proves `μ j (scale • state) = μ j state` for every component `j`.

## iii. Table of contents

- A. The entropy differential under scaling
- B. Intensivity of temperature, pressure, and chemical potentials

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 1.10, p. 29, Eq. (1.6): degree-one homogeneity of entropy.
* Section 2.2, pp. 37–38, Eq. (2.14) and the following discussion: intensivity of
  temperature, pressure, and chemical potentials in the energy representation.
* Section 2.3, p. 41, Eqs. (2.28)–(2.29): entropy derivatives expressed as
  `1/T`, `P/T`, and `-μⱼ/T`.
-/

@[expose] public section

namespace Thermodynamics

/-!
## A. The entropy differential under scaling
-/

open scoped Topology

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

-- `h_positive` assumes `0 < scale`, and `h_interior` assumes `state ∈ interior (D i)`.
-- `h_scaled_interior` assumes `scale • state ∈ interior (D i)`.
variable (state : EquilibriumState r) (scale : ℝ) (h_positive : 0 < scale)
    (h_interior : state ∈ interior (D i))
    (h_scaled_interior : scale • state ∈ interior (D i))

-- `include` adds Postulate III, positivity of `scale`, and both interior assumptions to the lemmas.
include h3 h_positive h_interior h_scaled_interior

/-- `entropyDifferential_smul` proves `d S (scale • state) = d S state` for positive `scale`.
The lemma assumes that `state` and `scale • state` lie in the interior of subsystem `i`'s
admissible domain `D i`. -/
lemma entropyDifferential_smul : d S (scale • state) = d S state := by
  -- `h_scaled` uses continuity of scaling and `h_scaled_interior` to prove that
  -- `scale • nearby ∈ D i` for every `nearby` sufficiently close to `state`.
  have h_scaled : ∀ᶠ nearby in 𝓝 state, scale • nearby ∈ D i :=
    (continuous_id.const_smul scale).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp h_scaled_interior)
  -- `h_scaling` proves entropy homogeneity throughout a neighborhood of `state` (`=ᶠ[𝓝 state]`).
  -- `filter_upwards` supplies `nearby ∈ D i` and `scale • nearby ∈ D i` so
  -- `h3.homogeneous` proves `S (scale • nearby) = scale • S nearby`.
  have h_scaling : (fun nearby => S (scale • nearby)) =ᶠ[𝓝 state]
      (scale • S) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp h_interior, h_scaled]
      with nearby h_nearby h_scaled_nearby
    exact h3.homogeneous i scale h_positive nearby h_nearby h_scaled_nearby
  -- `h_differential` uses `h_scaling.fderiv_eq` to differentiate the entropy homogeneity identity
  -- with respect to `nearby` at `nearby = state`, keeping `scale` fixed.
  have h_differential := h_scaling.fderiv_eq (𝕜 := ℝ)
  -- `fderiv_comp_smul` and `fderiv_const_smul_field` rewrite `h_differential` as
  -- `scale • d S (scale • state) = scale • d S state`.
  rw [fderiv_comp_smul, fderiv_const_smul_field] at h_differential
  -- `smul_right_inj` cancels the common factor `scale`, using `scale ≠ 0` from `h_positive.ne'`.
  exact (smul_right_inj h_positive.ne').mp h_differential

/-!
## B. Intensivity of temperature, pressure, and chemical potentials
-/

/-- `temperature_smul` proves `T (scale • state) = T state` for positive `scale`,
assuming `state` and `scale • state` lie in the interior of `D i`. -/
lemma temperature_smul : T (scale • state) = T state := by
  -- `simp` unfolds `temperature` and uses `entropyDifferential_smul` to replace
  -- `d S (scale • state)` with `d S state`.
  simp only [temperature,
    entropyDifferential_smul h2 h3 i state scale h_positive h_interior h_scaled_interior]

/-- `pressure_smul` proves `P (scale • state) = P state` for positive `scale`,
assuming `state` and `scale • state` lie in the interior of `D i`. -/
lemma pressure_smul : P (scale • state) = P state := by
  -- `simp` unfolds `pressure` and `temperature`, then uses `entropyDifferential_smul`
  -- to replace `d S (scale • state)` with `d S state`.
  simp only [pressure, temperature,
    entropyDifferential_smul h2 h3 i state scale h_positive h_interior h_scaled_interior]

/-- `chemicalPotential_smul` proves `μ j (scale • state) = μ j state` for every component `j`.
The lemma assumes `0 < scale` and that `state` and `scale • state` lie in the interior of `D i`. -/
lemma chemicalPotential_smul (j : Fin r) : μ j (scale • state) = μ j state := by
  -- `simp` unfolds `chemicalPotential` and `temperature`, then uses `entropyDifferential_smul`
  -- to replace `d S (scale • state)` with `d S state`.
  simp only [chemicalPotential, temperature,
    entropyDifferential_smul h2 h3 i state scale h_positive h_interior h_scaled_interior]

end Thermodynamics
