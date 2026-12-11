module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Install
public import Silmaril.Logic.Lem.Recursion.Source.Written.Contract
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

/-! # Whole-source contract for the simultaneous installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Written
open Core Reconstruction
open Elaboration (World Scope)
open Source.Written (decl)

variable {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
  {e : Exports ps S} (o : Origin w s ps xs S e) {span : Surface.Span} {ts : Surface.Targets}

def slot (i : Fin (Whole.operands (decl span ts (List.ofFn o.binding)).val).length) : Fin xs.length :=
  (Source.Written.position i).cast List.length_ofFn

def plan : Whole.Plan (decl span ts (List.ofFn o.binding)) := fun i =>
  let z := (o.written (slot o i)).body
  Whole.Family.single ⟨ps, z.locals, z.ctx, z.type, Expression.ordinary ps⟩

def trees : (plan (span := span) (ts := ts) o).Trees w s := fun i _ =>
  have eq : (Whole.operands (decl span ts (List.ofFn o.binding)).val).get i = (o.binding (slot o i)).body :=
    (Source.Written.body_at i).trans (congrArg Surface.Binding.body (List.get_ofFn ..))
  eq.symm ▸ (o.written (slot o i)).body.tree

inductive Contract (t : Surface.Target) : Whole.Contract where
  | group {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
      {span : Surface.Span} {ts : Surface.Targets} (o : Origin w s ps xs S) (q : Program o)
      (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
      Contract t (o.install (d := decl span ts (List.ofFn o.binding)) q hr rfl sel).extension s
        (decl span ts (List.ofFn o.binding)) {values := xs} (plan o)

def certified {t} (o : Origin w s ps xs S) (q : Program o) (hr : w.rules = some (rules t))
    (sel : Elaboration.selected t ts = true) :
    Whole.Installation (Contract t) (o.install (d := decl span ts (List.ofFn o.binding)) q hr rfl sel).extension s
      (decl span ts (List.ofFn o.binding)) {values := xs} :=
  ⟨plan o, .group o q hr sel, trees o⟩

/-- The exact subtrees from the unfolding proofs, in original order. -/
inductive Matches (t : Surface.Target) : Whole.Contract.Law (Contract t) where
  | group {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
      {span : Surface.Span} {ts : Surface.Targets} (o : Origin w s ps xs S) (q : Program o)
      (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
      Matches t (certified (span := span) o q hr sel)

def profile (t : Surface.Target) : Whole.Profile := { Whole.Profile.ordinary with install := Contract t }

def alignment (t : Surface.Target) : Whole.Alignment (profile t) :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, Matches t⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Written
