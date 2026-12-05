module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Run.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Run.Thms

/-! # Proofs: the nested effectful regression -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.RunExample

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Primitive term region splitTransfer)
open Silmaril.Elgot.ITree (Tree iterate)

variable {F : Type → Type} {Φ α : Type} (instr : Primitive F Φ α)

theorem iterate_eq {A B : Type} (s : A → Tree F (B ⊕ A)) (a : A) :
    iterate s a = s a >>= Sum.elim pure (iterate s) :=
  congrFun (Silmaril.Elgot.ITree.iterate_fixpoint s) a

theorem region_effNested_proof (f : Φ) (env : Env α) :
    region instr env (effNested f) = region instr env (effDirect f) := by
  have h21 : ¬ (2 : Nat) < 1 := by decide
  simp only [effNested, effDirect, effInner, region, term, bind_assoc, pure_bind, splitTransfer,
    iterate_eq, LambdaSSA.Semantics.extend_zero, show (0 : Nat) < 1 from Nat.one_pos, Nat.lt_irrefl,
    dite_true, dite_false, Sum.elim_inl, Sum.elim_inr, Nat.sub_self, Nat.add_one_sub_one, h21]

end Silmaril.Isotope.Morphism.SSAIter.RunExample
