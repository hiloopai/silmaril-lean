module

public import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Payload.Defs

/-!
# A square valid at every input and every owned part

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ObserverWorld.Payload

open Nom SepAlg Pool
open _root_.SSA.Designated.Ref.RunLimit
open SplitJoin (Owned)
open LockBudget (names data share holding predicate)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open _root_.SSA.Designated.Ref

theorem silent {X : Type} (x : X) : Tree.dagger body x = ⊥ := by
  apply le_antisymm _ bot_le
  apply Tree.dagger_le body (φ := fun _ => ⊥) _ x
  intro a
  rw [Tree.dagF, body, Tree.ret_bind]
  rfl

private theorem body_support {X : Type} [Nominal ℕ X] : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (@body X) := by
  intro π _ x
  rw [body, Tree.smul_ret]
  rfl

private theorem valid {X : Type} [Nominal ℕ X] {D : Finset ℕ} {x : X} {p : Owned}
    (arg : Supports (↑D : Set ℕ) (Tree.ret x : (thr ℕ).Tr X)) (bound : supp p ⊆ D) :
    ValidRuns (model ℕ).Mt (thr ℕ).sem
      (fun V => sumPost (Machine.namesPost ∅ V) (Machine.namesPost Set.univ V))
      (fun _ => ∅) D (body x) p := by
  have h : Supports (↑D : Set ℕ) (.inr x : Unit ⊕ X) := fun π fix =>
    congrArg Sum.inr (Tree.ret_inj ((Tree.smul_ret π x).symm.trans (arg π fix)))
  exact ValidRuns.ret (supports_ret_selfD16 h) (fun _ sub => ⟨trivial, bound.trans sub⟩)

theorem square : Square (poolEqRuns ℕ) ∅ Set.univ Set.univ ∅ body body erase where
  exitSupp := fun _ _ => Set.smul_set_empty
  leftSupp := fun _ _ => Set.smul_set_univ
  rightSupp := fun _ _ => Set.smul_set_univ
  left := body_support
  right := body_support
  map := fun _ _ _ => rfl
  transport := fun _ _ _ _ => trivial
  valid := fun _ _ _ _ arg mem => valid arg mem.2
  valid' := fun _ _ _ _ arg mem => valid arg mem.2
  commutes := by
    intro D x p _ _ mem
    rw [body, Tree.ret_bind]
    refine (poolEqRuns ℕ).refl (monotone_sumPost (monotone_namesPost _) (monotone_namesPost _))
      monotone_const mem.2 ?_
    exact valid (supports_ret_selfD16 (fun _ _ => rfl)) mem.2

end Proofs
end
end SSA.Designated.SC.Std.ObserverWorld.Payload
