module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Thms

/-! # Proofs for the bounded reachable cycle -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open LambdaSSA.Semantics.Interaction (Primitive region term)
open Silmaril.Elgot.ITree (iterate_fixpoint)

theorem unranked_proof : entryCheck (loopT Unit) = false := by decide +kernel

theorem iterate_unfold {E : Type → Type} {A B : Type} (f : A → Silmaril.Elgot.ITree.Tree E (B ⊕ A)) (a : A) :
    Silmaril.Elgot.ITree.iterate f a = f a >>= Sum.elim pure (Silmaril.Elgot.ITree.iterate f) :=
  congrFun (iterate_fixpoint f) a

theorem run_proof {F : Type → Type} {Φ α : Type} (raw : Primitive F Φ α) (env : LambdaSSA.Semantics.Env α) :
    region raw env (loopT Φ).erase = pure (0, .unit) := by
  simp only [loopT, FiniteCFG.erase, Flat.erase, region, term, Morphism.CaseSSA.erase, pure_bind,
    Semantics.Interaction.splitTransfer]
  simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, Sum.elim_inr]
  rw [iterate_unfold]
  simp only [Semantics.extend, pure_bind, Nat.zero_lt_one, ↓reduceDIte, Sum.elim_inr]
  rw [iterate_unfold]
  simp only [pure_bind, Fin.val_one, Nat.lt_irrefl, ↓reduceDIte, Sum.elim_inl, Nat.sub_self]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
