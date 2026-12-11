module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Equality

/-! # Comparing closed operands across the two string representations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted
open Core Elaboration Standard.VerifiedTargets
open Numbers.Emitted (Closed Operands operands?)
open Directives.Linker (beta)

namespace Source
variable {w : World} {base : TypeModel} (b : Inputs w base)

def choose (u yes no : Closed w.frag .bool) : Closed w.frag .bool :=
  letI := Scalar.types base
  .app (.app (.app ((Data.cond .bool).map b.kit.data.hom) u) yes) no

def negated (neg : Bool) (v : Closed w.frag .bool) : Closed w.frag .bool :=
  if neg then choose b v (.bool false) (.bool true) else v

def peel? : (neg : Bool) → (v : Closed w.frag .bool) → Option {u // v = negated b neg u}
  | false, v => some ⟨v,rfl⟩
  | true, .app (.app (.app (a := .bool) f u) (.bool false)) (.bool true) =>
      letI := Scalar.types base
      (same? f ((Data.cond .bool).map b.kit.data.hom)).map fun e =>
        ⟨u,congrArg (fun g => Term.app (.app (.app g u) (.bool false)) (.bool true)) e.down⟩
  | true, _ => none

def emptyCase : Closed w.frag .bool :=
  let yes := Term.bool true
  let no := Term.bool false
  choose b (choose b (b.kit.isEmpty b.kit.empty) yes no) yes (choose b yes no yes)

end Source

def negated (neg : Bool) (v : Closed F .bool) : Closed F .bool :=
  if neg then .app (head .neg) v else v

def peel? : (neg : Bool) → (u : Closed F .bool) → Option {v // u = negated neg v}
  | false, v => some ⟨v,rfl⟩
  | true, .app (a := .bool) op v =>
      (same? op (head .neg)).map fun e => ⟨v,congrArg (fun f => Term.app f v) e.down⟩
  | true, _ => none

variable {w : World} {base : TypeModel} (b : Source.Inputs w base)

/-- Typed comparisons retain *both* operands, including those of a
negative or false equality. The native comparator must be kernel equality. -/
structure Compared (v : Closed w.frag .bool) (u : Closed F .bool) where
  sort : Kind
  neg : Bool
  source : Closed w.frag .bool
  target : Closed F .bool
  split : v = Source.negated b neg source
  wrap : u = negated neg target
  src : Operands sort.source source
  dst : Operands sort.target target
  relation : dst.op = equal sort
  left : sort.view base (Source.eval b src.lhs) = eval dst.lhs
  right : sort.view base (Source.eval b src.rhs) = eval dst.rhs
  method : Source.Law b src.op

def compareAt? (v : Closed w.frag .bool) (u : Closed F .bool) (neg : Bool) (k : Kind) :
    Option (Compared b v u) := do
  let ⟨t,wrap⟩ ← peel? neg u
  let dst ← operands? k.target t
  let h ← same? dst.op (equal k)
  let ⟨s,split⟩ ← Source.peel? b neg v
  let src ← operands? k.source s
  let x : k.carrier := eval dst.lhs
  let y : k.carrier := eval dst.rhs
  if e : k.view base (Source.eval b src.lhs) = x ∧ k.view base (Source.eval b src.rhs) = y then
    let ⟨f⟩ ← Source.method? b src.op
    return ⟨k,neg,s,t,split,wrap,src,dst,h.down,e.1,e.2,f⟩
  else none

def compare? (v : Closed w.frag .bool) (u : Closed F .bool) : Option (Compared b v u) :=
  [false,true].findSome? fun n => [Kind.byte,.string,.chars,.count].findSome? (compareAt? b v u n)

end Silmaril.Logic.Lem.Library.Strings.Emitted
