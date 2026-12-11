module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Install
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

/-! # Whole-source reconstruction for a higher-order installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Written
open Core Reconstruction
open Elaboration (Scope World)
open Source.Written (decl)
open Source.Written.Curried (singleton singletonTrees)

variable {w : World} {s : Scope} {src : Source.Binding} {a b : Ty 0}
  {t : Surface.Target} {span : Surface.Span} {ts : Surface.Targets}

def context (o : Origin w s src [] a b) : Whole.Context :=
  let z := o.written.body
  ⟨[], z.locals, z.ctx, z.type, Expression.ordinary []⟩

/-- Pin the installation, including its body and descent certificate,
and take the operand context from the path under the binding wrappers. -/
inductive Contract (t : Surface.Target) : Whole.Contract where
  | single {w : World} {s : Scope} {src : Source.Binding} {span : Surface.Span} {ts : Surface.Targets} {a b : Ty 0}
      (o : Origin w s src [] a b) (q : Program o)
      (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
      Contract t (o.install (d := decl span ts [src]) q hr rfl sel).extension s
        (decl span ts [src]) {values := [Source.name src]} (singleton src (context o))

def certified (o : Origin w s src [] a b) (q : Program o)
    (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
    Whole.Installation (Contract t) (o.install (d := decl span ts [src]) q hr rfl sel).extension s
      (decl span ts [src]) {values := [Source.name src]} :=
  ⟨_, .single o q hr sel, singletonTrees (c := context o) o.written.body.tree⟩

/-- A matching tree must be the exact focused subtree from the proof
of the equation. Another typing at the same context does not suffice. -/
inductive Matches (t : Surface.Target) : Whole.Contract.Law (Contract t) where
  | single {w : World} {s : Scope} {src : Source.Binding} {span : Surface.Span} {ts : Surface.Targets} {a b : Ty 0}
      (o : Origin w s src [] a b) (q : Program o)
      (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
      Matches t (certified (span := span) o q hr sel)

def profile (t : Surface.Target) : Whole.Profile :=
  { Whole.Profile.ordinary with install := Contract t }

def alignment (t : Surface.Target) : Whole.Alignment (profile t) :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, Matches t⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Written
