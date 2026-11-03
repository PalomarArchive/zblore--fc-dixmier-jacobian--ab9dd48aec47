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

public import DixJac.Main

/-!
# The Jacobian conjecture fails on `Fin n` for every `n ≥ 3`

Pad the counterexample `cG` with identity coordinates: through `Fin 3 ⊕ Fin (n - 3) ≃ Fin n`, the
first three coordinates are `cG` in the first three variables and the rest are the identity.
Its Jacobian matrix is block diagonal, `cG`'s Jacobian and an identity block, so its determinant
is `1`; and it still identifies the padded points `(1, 0, 1, 0, …)` and `(0, 3, -71, 0, …)`.
-/

@[expose] public section

open MvPolynomial JacobianConjecture

namespace DixJac

variable {K : Type*} [Field K] {n : ℕ}

/-- `Fin 3 ⊕ Fin (n - 3) ≃ Fin n`, for `3 ≤ n`. -/
def padEquiv (hn : 3 ≤ n) : Fin 3 ⊕ Fin (n - 3) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The coordinates of the padded map, indexed by `Fin 3 ⊕ Fin (n - 3)`. -/
noncomputable def padCoord (hn : 3 ≤ n) : Fin 3 ⊕ Fin (n - 3) → MvPolynomial (Fin n) K
  | Sum.inl a => rename (padEquiv hn ∘ Sum.inl) (cG a)
  | Sum.inr b => X (padEquiv hn (Sum.inr b))

/-- `cG` padded with identity coordinates. -/
noncomputable def padG (hn : 3 ≤ n) : MvPolynomial.RegularFunction K (Fin n) (Fin n) :=
  fun i => padCoord hn ((padEquiv hn).symm i)

theorem padG_apply (hn : 3 ≤ n) (u : Fin 3 ⊕ Fin (n - 3)) :
    padG (K := K) hn (padEquiv hn u) = padCoord hn u := by
  simp [padG]

theorem det_jacobian_padG (hn : 3 ≤ n) : (padG (K := K) hn).Jacobian.det = 1 := by
  classical
  have hinj : Function.Injective (padEquiv hn ∘ Sum.inl : Fin 3 → Fin n) :=
    (padEquiv hn).injective.comp Sum.inl_injective
  have hentry : ∀ u v, (padG (K := K) hn).Jacobian (padEquiv hn u) (padEquiv hn v) =
      pderiv (padEquiv hn u) (padCoord hn v) := fun u v => by
    rw [MvPolynomial.RegularFunction.Jacobian, Matrix.of_apply, padG_apply]
  have hblock : Matrix.reindex (padEquiv hn).symm (padEquiv hn).symm (padG (K := K) hn).Jacobian =
      Matrix.fromBlocks ((cG (K := K)).Jacobian.map (rename (padEquiv hn ∘ Sum.inl))) 0 0 1 := by
    refine Matrix.ext fun u v => ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hentry]
    rcases u with a | a <;> rcases v with b | b
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, MvPolynomial.RegularFunction.Jacobian,
        Matrix.of_apply, padCoord]
      exact pderiv_rename hinj a (cG (K := K) b)
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, padCoord]
      exact pderiv_X_of_ne fun h => Sum.inl_ne_inr ((padEquiv hn).injective h).symm
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, padCoord]
      refine pderiv_eq_zero_of_notMem_vars fun hmem => ?_
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact Sum.inl_ne_inr ((padEquiv hn).injective hc)
    · rw [Matrix.fromBlocks_apply₂₂, padCoord, pderiv_X, Pi.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [(padEquiv hn).injective.eq_iff, hab, Ne.symm hab]
  rw [← Matrix.det_reindex_self (padEquiv hn).symm, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, ← AlgHom.coe_toRingHom, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, det_jacobian_cG, map_one]

/-- The padded points: `q` on the first three coordinates and `0` on the rest. -/
def padPoint (hn : 3 ≤ n) (q : Fin 3 → K) : Fin n → K :=
  fun i => Sum.elim q 0 ((padEquiv hn).symm i)

theorem aeval_padG (hn : 3 ≤ n) (q : Fin 3 → K) (u : Fin 3 ⊕ Fin (n - 3)) :
    (padG (K := K) hn).aeval (padPoint hn q) (padEquiv hn u) =
      Sum.elim ((cG (K := K)).aeval q) 0 u := by
  rcases u with a | b
  · simp only [MvPolynomial.RegularFunction.aeval, padG_apply, padCoord, aeval_rename,
      Sum.elim_inl]
    have : padPoint hn q ∘ padEquiv hn ∘ Sum.inl = q := by
      funext c
      simp [padPoint]
    rw [this]
  · simp [MvPolynomial.RegularFunction.aeval, padG_apply, padCoord, padPoint]

/-- The Jacobian conjecture is false on `Fin n` for every `n ≥ 3`. -/
theorem not_jacobianConjectureProp (hn : 3 ≤ n) : ¬ JacobianConjectureProp K (Fin n) := by
  intro h
  obtain ⟨H, -, hGH⟩ := h (padG (K := K) hn) (by rw [det_jacobian_padG]; exact isUnit_one)
  have hleft : Function.LeftInverse (H.aeval (S₁ := K)) ((padG (K := K) hn).aeval) := fun a => by
    rw [← MvPolynomial.RegularFunction.comp_aeval, hGH]
    funext t
    simp [MvPolynomial.RegularFunction.aeval, MvPolynomial.RegularFunction.id]
  have heq : (padG (K := K) hn).aeval (padPoint hn (![1, 0, 1] : Fin 3 → K)) =
      (padG (K := K) hn).aeval (padPoint hn (![0, 3, -71] : Fin 3 → K)) := by
    funext i
    obtain ⟨u, rfl⟩ := (padEquiv hn).surjective i
    rw [aeval_padG, aeval_padG, aeval_cG_eq]
  have h1 := congrFun (hleft.injective heq) (padEquiv hn (Sum.inl 0))
  simp [padPoint] at h1

end DixJac
