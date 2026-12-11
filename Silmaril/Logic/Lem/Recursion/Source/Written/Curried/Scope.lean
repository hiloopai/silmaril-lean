module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Comparisons

/-! # Recover the written arity at a particular publication -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core
open Elaboration (World Scope)
open Spine.Ordered.Guarded (args?)

def formals? (b : Source.Binding) : Option (List String) :=
  match b.head with
  | .function _ ps => ps.mapM Spine.binder
  | _ => none

def signatureAt (v : Elaboration.Frame) (k : Elaboration.Key) : Option Scheme :=
  (v.lookup k).map Sigma.fst

/-- Each qualified rule adds exactly one note. The signature and
note count are used only to recover arity after the rule witness
has been erased. Neither check authorizes a recursive call. -/
def readable (w v : Elaboration.Frame) (s : Scope) (b : Source.Binding) : Bool :=
  match formals? b, signatureAt v (s.key (Source.name b)) with
  | some xs, some ty =>
    decide (Source.name b :: xs).Nodup &&
      (args? (v.notes.length - w.notes.length + xs.length) ty.body).isSome
  | _, _ => false

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
