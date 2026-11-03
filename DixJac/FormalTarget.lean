/-
Copyright 2026 Zayn Blore.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import DixJac.Pad

/-!
# Formal Conjectures' statements

The four solved statements of `FormalConjectures/Arxiv/math.0608009/DixmierConjecture.lean`
that this repository proves, under Formal Conjectures' names and with Formal Conjectures'
hypotheses.

Palomar does not accept escaped name components such as `«math.0608009»` in theorem names, so
`Challenge.lean` states the same statements in the namespace `DixmierConjecture`, with Formal
Conjectures' leaf names. They are proved here too, from the ones above. The `example`s at the end
check that each pair of names has the same statement at every universe level, so Comparator's
check of the `DixmierConjecture` names covers Formal Conjectures' names as well.
-/

@[expose] public section

open JacobianConjecture

namespace Arxiv.«math.0608009»

variable {K : Type*} [Field K] [CharZero K]

/-- The Dixmier conjecture in dimension `n` implies the Jacobian conjecture in dimension `n`
(Bass, Connell and Wright 1982). -/
theorem dixmier_conjecture.variants.jacobian_implication (n : ℕ)
    (h : DixmierConjectureFor K n) : JacobianConjectureProp K (Fin n) :=
  DixJac.jacobianConjectureProp_of_bijective h

/-- The Dixmier conjecture is false in every dimension `n ≥ 3`. -/
theorem dixmier_conjecture.variants.dimension_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ¬ DixmierConjectureFor K n := fun h =>
  DixJac.not_jacobianConjectureProp hn (dixmier_conjecture.variants.jacobian_implication n h)

/-- The Dixmier conjecture is false in dimension `3`. -/
theorem dixmier_conjecture.variants.dimension_three : ¬ DixmierConjectureFor K 3 :=
  dixmier_conjecture.variants.dimension_ge_three 3 le_rfl

/-- The Dixmier conjecture is false. -/
theorem dixmier_conjecture : ¬ ∀ n, DixmierConjectureFor K n := fun h =>
  dixmier_conjecture.variants.dimension_three (h 3)

end Arxiv.«math.0608009»

namespace DixmierConjecture

open JacobianConjecture Arxiv.«math.0608009»

variable {K : Type*} [Field K] [CharZero K]

/-- The Dixmier conjecture is false. -/
theorem dixmier_conjecture : ¬ ∀ n, DixmierConjectureFor K n :=
  Arxiv.«math.0608009».dixmier_conjecture

/-- The Dixmier conjecture is false in dimension `3`. -/
theorem dixmier_conjecture.variants.dimension_three : ¬ DixmierConjectureFor K 3 :=
  Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_three

/-- The Dixmier conjecture is false in every dimension `n ≥ 3`. -/
theorem dixmier_conjecture.variants.dimension_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ¬ DixmierConjectureFor K n :=
  Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_ge_three n hn

/-- The Dixmier conjecture in dimension `n` implies the Jacobian conjecture in dimension `n`
(Bass, Connell and Wright 1982). -/
theorem dixmier_conjecture.variants.jacobian_implication (n : ℕ)
    (h : DixmierConjectureFor K n) : JacobianConjectureProp K (Fin n) :=
  Arxiv.«math.0608009».dixmier_conjecture.variants.jacobian_implication n h

end DixmierConjecture

section

universe w

example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.{w} :=
  rfl

example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_three.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.variants.dimension_three.{w} :=
  rfl

example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_ge_three.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.variants.dimension_ge_three.{w} :=
  rfl

example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.jacobian_implication.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.variants.jacobian_implication.{w} :=
  rfl

end
