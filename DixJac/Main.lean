/-
Copyright 2026 Zayn Blore. `cG` is Formal Conjectures' `JacobianConjecture.G`, copyright 2025
The Formal Conjectures Authors.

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

public import DixJac.Construction

/-!
# The Dixmier conjecture implies the Jacobian conjecture; the counterexample

* `jacobianConjectureProp_of_bijective`: if every endomorphism of the Weyl algebra on `σ` is
  bijective, the Jacobian conjecture holds on `σ` (Bass, Connell and Wright). Given `F`, take
  `ψ` inverse to `bcw F`; `ψ (x i)` commutes with every `x j`, so it is `ι (G i)`, and `G` is a
  two-sided polynomial inverse of `F`.
* `cG`: Formal Conjectures' counterexample `JacobianConjecture.G` to the Jacobian conjecture,
  with its determinant (`det_jacobian_cG`, `1`) and the two points it identifies (`aeval_cG_eq`,
  `(1, 0, 1)` and `(0, 3, -71)`). `DixJac/Pad.lean` pads it to every dimension `n ≥ 3`.
-/

@[expose] public section

open MvPolynomial WeylAlgebra JacobianConjecture

namespace DixJac

variable {K : Type*} [Field K] [CharZero K]

/-- Bass, Connell and Wright: if every endomorphism of the Weyl algebra on `σ` is bijective, then
every polynomial self-map of `K^σ` with invertible Jacobian determinant has a polynomial
inverse. -/
theorem jacobianConjectureProp_of_bijective {σ : Type*} [Fintype σ] [DecidableEq σ]
    (h : ∀ φ : WeylAlgebra K σ →ₐ[K] WeylAlgebra K σ, Function.Bijective φ) :
    JacobianConjectureProp K σ := by
  intro F hJ
  have hφ := h (bcw hJ)
  set e := AlgEquiv.ofBijective (bcw hJ) hφ
  have he : ∀ z, bcw hJ (e.symm z) = z := fun z => e.apply_symm_apply z
  have hx : ∀ j, bcw hJ (x K j) = ι K σ (F j) := fun j => bcw_of hJ (Sum.inl j)
  -- `ψ (x i)` commutes with every position generator
  have hcomm : ∀ i j, Commute (e.symm (x K i)) (x K j) := by
    intro i j
    apply hφ.1
    rw [map_mul, map_mul, he, hx]
    exact (x_commute_ι i (F j)).eq
  set G : MvPolynomial.RegularFunction K σ σ := fun i => rep K σ (e.symm (x K i)) 1
  have hG : ∀ i, e.symm (x K i) = ι K σ (G i) := fun i => eq_ι_of_commute _ (hcomm i)
  -- `ψ` restricted to the positions is substitution of `G`
  have hψ : (e.symm : WeylAlgebra K σ →ₐ[K] WeylAlgebra K σ).comp (ι K σ) =
      (ι K σ).comp (bind₁ G) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, ι_X, bind₁_X_right, AlgEquiv.coe_toAlgHom]
    exact hG k
  refine ⟨G, ?_, ?_⟩
  · funext k
    apply ι_injective (R := K)
    have h1 := congrArg (fun f => f (F k)) hψ
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
    have he' : e (x K k) = bcw hJ (x K k) := rfl
    rw [show MvPolynomial.RegularFunction.comp G F k = bind₁ G (F k) from rfl, ← h1, ← hx, ← he',
      e.symm_apply_apply, ← ι_X]
    rfl
  · funext i
    apply ι_injective (R := K)
    have h1 := congrArg (fun f => f (G i)) (bcw_comp_ι hJ)
    simp only [AlgHom.comp_apply] at h1
    rw [show MvPolynomial.RegularFunction.comp F G i = bind₁ F (G i) from rfl, ← h1, ← hG, he,
      ← ι_X]
    rfl

/-! ### The counterexample -/

/-- Formal Conjectures' `JacobianConjecture.G`, with `X 0`, `X 1`, `X 2` for `X`, `Y`, `Z`. -/
noncomputable def cG : MvPolynomial.RegularFunction K (Fin 3) (Fin 3) :=
  ![(1 + 2 * X 0 * X 1) ^ 3 * X 2 + 4 * X 1 ^ 2 * (1 + 2 * X 0 * X 1) * (2 + 3 * (X 0 * X 1)),
    X 1 + 3 * X 0 * (1 + 2 * X 0 * X 1) ^ 2 * X 2 + 12 * X 0 * X 1 ^ 2 * (2 + 3 * (X 0 * X 1)),
    -X 0 + 3 * X 0 ^ 2 * X 1 + X 0 ^ 3 * X 2]

omit [CharZero K] in
theorem det_jacobian_cG : (cG (K := K)).Jacobian.det = 1 := by
  simp only [cG, MvPolynomial.RegularFunction.Jacobian,
    ← map_ofNat (C : K →+* MvPolynomial (Fin 3) K),
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_neg,
    Derivation.map_one_eq_zero, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true]
  simp only [map_ofNat]
  ring

omit [CharZero K] in
theorem aeval_cG_eq :
    (cG (K := K)).aeval ![1, 0, (1 : K)] = (cG (K := K)).aeval ![0, 3, -71] := by
  funext i
  fin_cases i <;> (simp [cG, MvPolynomial.RegularFunction.aeval]; try norm_num)

end DixJac
