module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Rooms

/-! # Sufficient checks on the syntax of a shared presentation -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core
open Elaboration (Build World Extension)

variable {F : Fragment} {t reg w fs} (b : Build t reg w fs)

/-- Retain the distinction between ordinary definitions and primitive inputs
through each sum of fragments. Display names need not be unique. -/
def mark {u v : World} (e : Extension u v) (old : ∀ s, u.frag.Const s → Bool) :
    ∀ s, v.frag.Const s → Bool :=
  match e with
  | .id .. | .note .. | .replace .. => old
  | .add .. => fun s => Sum.elim (old s) (fun _ => true)
  | .install .. => fun s => Sum.elim (old s) (fun _ => false)
  | .comp f g => mark g (mark f old)

def defined {n} (r : Ref b.world.frag n) :=
  mark b.files.extension (fun _ _ => false) r.scheme r.sym

/-- Test all rows before allocating slots. In particular a phantom
type parameter on an equation is enough to fail the ground test. -/
def simple := (entries b).all fun e =>
  e.1 == 0 && (e.2.refs.all fun r => r.scheme.arity == 0) &&
    (e.2.locals ++ e.2.refs.map Ref.type).all fun a => (Lem.ToHOL.atoms a).isEmpty

/-- Optional check for a fixed import contract. -/
def definitionsOnly := (entries b).all fun e => e.2.refs.all (defined b)

end Silmaril.Logic.Lem.ToIsabelle.Shared
