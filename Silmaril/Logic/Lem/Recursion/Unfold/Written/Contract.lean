module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Thms

/-! # Contract and alignment at the guarded installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Core Elaboration Reconstruction Library.Lists Library.Structural
open Recursion.Source.Written (decl)
open Recursion.Source.Written.Curried (singleton singletonTrees)
variable {w v : World} {s : Scope} {b : Recursion.Source.Binding}

inductive Contract (t : Surface.Target) : Whole.Contract where
  | guarded {w v : World} (e : Extension w v) {s span b} (h : Header w s b)
      (rule : (Unfoldr.rules t).declaration w.frame s (decl span .all [b]) Unfoldr.publication v.frame) :
      Contract t e s (decl span .all [b]) Unfoldr.publication (singleton b (context h))

/-- The symbol and declaration body here are the actual ones. The
guard is accessibility for the producer at this instance and seed. -/
def Installed (e : Extension w v) (h : Header w s b) : Prop :=
  letI := w.types
  ∃ (old : List TypeCtor) (m : (Maybe.group old).Realizes w.types) (c : v.frag.Const Unfoldr.scheme),
    v.lookup Unfoldr.key = some ⟨_, c⟩ ∧ (∀ δ, w.runtime _ h.sym δ = List.cons) ∧
      Guarded h m w.runtime (v.runtimeAt e.types_eq _ c)

/-- Keep the same source scope, constructor and variant interpretation
when a later file refers to the installed function. -/
theorem Installed.after {u} {e : Extension w v} {h : Header w s b}
    (law : Installed e h) (f : Extension v u) : Installed (e.comp f) h := by
  obtain ⟨old, m, c, key, cons, ok⟩ := law
  have he := congrFun (congrFun (f.runtimeAt_reduct e.types_eq) Unfoldr.scheme) c
  exact ⟨old, m, f.hom _ c, f.lookup key, cons, Eq.mpr (congrArg (Guarded h m w.runtime) he) ok⟩

inductive Aligned (t : Surface.Target) {C : Whole.Contract} {w v : World} {e : Extension w v} {s : Scope} :
    {d : Surface.Decl} → {p : Publication} → Whole.Installation C e s d p → Prop where
  | guarded {span b} (h : Header w s b)
      (rule : (Unfoldr.rules t).declaration w.frame s (decl span .all [b]) Unfoldr.publication v.frame)
      {x : Whole.Installation C e s (decl span .all [b]) Unfoldr.publication}
      (shape : x.plan = singleton b (context h))
      (exactTrees : HEq x.trees (singletonTrees (span := span) (ts := .all) (tree h)))
      (law : Installed e h) : Aligned t x

def contract (t : Surface.Target) : Whole.Contract :=
  Whole.Contract.union (Recursion.Source.Written.Curried.all t) (Contract t)

def law (t : Surface.Target) : Whole.Contract.Law (contract t) :=
  Whole.Contract.Law.union (C := Recursion.Source.Written.Curried.all t) (E := Contract t)
    (Recursion.Source.Written.Curried.Matches t) (Aligned t)

end Silmaril.Logic.Lem.Recursion.Unfold.Written
