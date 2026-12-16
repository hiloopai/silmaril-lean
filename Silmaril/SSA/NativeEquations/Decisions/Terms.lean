module

public import Silmaril.SSA.NativeEquations.Decisions.Model
import Silmaril.Proofs.SSA.NativeEquations.DecisionTrees
import Silmaril.Proofs.SSA.NativeEquations.DecisionTerms

/-! # Conservativity on recursive binary decisions in λ_lab and LetIter -/

public section

namespace SSA.NativeEquations.Decisions

open Silmaril.Isotope.LetIter.LocallyNameless

attribute [local instance] types effects

variable {E X A : Type} {b c : Body E}

/-- Unfold the iteration once. Each restart retains the full continuation. -/
theorem run_unfold (b : Body E) (x : X) (a : A) :
    run b x a = marked b (Tree.ret x) (run b x a) :=
  Proofs.run_unfold b x a

/-- Changing the return encoding and the constant feedback payload keeps
the full branching tree. -/
theorem run_map (b : Body E) (x : X) (a : A) {Y B : Type} (f : X → Y) (a' : B) :
    Tree.bind (run b x a) (fun v => Tree.ret (f v)) = run b (f x) a' :=
  Proofs.run_map b x a f a'

/-- Equality of the possibly infinite trees recovers the finite body. -/
theorem run_injective (x : X) (a : A) :
    Function.Injective (fun b : Body E => run b x a) :=
  fun _ _ h => Proofs.run_inj x a h

theorem interp_source (b : Body E) :
    (model E).interp (source b) () = run b () () :=
  Proofs.interp_source b

theorem denote_native (b : Body E) :
    (typed b).denote D (instructions E) (fun x => x.elim) (fun i => Fin.elim0 i) = run b () () :=
  Proofs.denote_native b

theorem source_iff : Eqv (source b) (source c) ↔ b = c :=
  ⟨Proofs.source_necessary, fun h => h ▸ .refl _⟩

theorem inherited_iff : Rgn.Eqv (lexical b) (lexical c) ↔ b = c :=
  (loopCFG_iff .z).trans source_iff

theorem repaired_iff : AbortEquiv false .nil .nil (native b) (native c) U ↔ b = c :=
  ⟨Proofs.native_necessary, fun h => h ▸ .equiv (.refl (typed b).toHasType)⟩

theorem exact_iff : Equiv false .nil .nil (native b) (native c) U ↔ b = c :=
  ⟨fun h => repaired_iff.mp (.equiv h), fun h => h ▸ .refl (typed b).toHasType⟩

/-- Arbitrary intermediate terms are allowed in both proofs. -/
theorem inherited_iff_exact :
    Rgn.Eqv (lexical b) (lexical c) ↔ Equiv false .nil .nil (native b) (native c) U :=
  inherited_iff.trans exact_iff.symm

theorem inherited_iff_repaired :
    Rgn.Eqv (lexical b) (lexical c) ↔ AbortEquiv false .nil .nil (native b) (native c) U :=
  inherited_iff.trans repaired_iff.symm

end SSA.NativeEquations.Decisions
