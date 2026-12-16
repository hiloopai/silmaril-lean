module

public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomSmul.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqSmul.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type is equivariant (notes/concurrent/model.md 5.9)

* `EndMode.perm`: a permutation of the postconditions of a continuation: the formula of a child is
  permuted.
* `Gives.smul`: what the clause of a thread node gives, permuted, is what the clause of the
  permuted node gives.
* `NodeRel.smul`, `EndRel.smul`: related continuations, and related ends, permuted.
* `TEq.smul`: `≈_T` is carried by every permutation, for postconditions that have the permuted
  parts of the postconditions.  `TEq.smul_image`: the same with the image of the postconditions.

The first segments are carried by `RelNom.smul`; safety by `SafeD.smul`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace EndMode

/-- A permutation of the postconditions of a continuation. -/
def perm (π : FinPerm 𝔸) : EndMode Fml → EndMode Fml
  | .main => .main
  | .child Qf => .child (π • Qf)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem perm_perm_inv (π : FinPerm 𝔸) (m : EndMode Fml) : (m.perm π⁻¹).perm π = m := by
  cases m with
  | main => rfl
  | child Qf => exact congrArg EndMode.child (smul_inv_smul π Qf)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem perm_inv_perm (π : FinPerm 𝔸) (m : EndMode Fml) : (m.perm π).perm π⁻¹ = m := by
  cases m with
  | main => rfl
  | child Qf => exact congrArg EndMode.child (inv_smul_smul π Qf)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The permuted postcondition at `ret`. -/
theorem post_perm {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) (m : EndMode Fml) :
    ∀ D₁ y, y ∈ m.post Q D₁ → π • y ∈ (m.perm π).post Q' (D₁.map π.toEmbedding) := by
  cases m with
  | main => exact hQ
  | child Qf => exact fun _ _ h => h.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The permuted postcondition at `stop`. -/
theorem stop_perm {sem : Fml → Set (Part 𝔸 W Fml)}
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} (π : FinPerm 𝔸)
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) (m : EndMode Fml) :
    ∀ D₁ y, y ∈ m.stop sem Sp D₁ → π • y ∈ (m.perm π).stop sem Sp' (D₁.map π.toEmbedding) := by
  cases m with
  | main => exact hSp
  | child Qf => exact fun _ y h => hsem π Qf y h

end EndMode

end SSA
