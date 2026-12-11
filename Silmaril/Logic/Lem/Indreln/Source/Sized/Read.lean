module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Read

/-! # Check proposed clauses in the numeric scope of an original group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core Reconstruction.Expression
open Elaboration (World Namespace)

variable {ns : Namespace} {ms : List Surface.Relation} (b : Headers ns ms)

def Headers.checkAnnotation? (v : b.Index) (fuel : Nat) (t : Surface.Ty)
    (a : Ty b.params.types.length) : Option (PLift (b.annotation v t.val a)) := do
  let ⟨x, src⟩ ← (Numeric.Source.lowerTypeIn ns b.params fuel t).toOption
  if eq : x.erase v.val = a then return ⟨x, src, eq⟩ else none

variable {D : TypeModel} {L : Dialect D} {w : World} {rs : List Surface.Rule}
  {code : ∀ v, Handler (b.forms L w v) (Site.Code w.frag)}
  {ok : ∀ v, Condition (b.forms L w v) w.frag}
  (go : ∀ v, Read.Reader w ns (code v) (ok v))
  (cs : ∀ v, Fin rs.length → Indreln.Positive.Clause w.frag (b.sig v))

/-- Reuse the ordinary exact reader at one assignment. -/
def Headers.read? (v : b.Index) (fuel := 256) :=
  Positive.readGroup? (rs := rs) (b.checkAnnotation? v fuel) (go v) (cs v)

/-- The proof quantifies over the entire domain. A successful finite
sample of a reader is insufficient for this constructor. -/
def Family.fromReader (pop : Nonempty b.Index) {fuel : Nat} (all : ∀ v, (b.read? go cs v fuel).isSome) :
    Family L w ns ms rs where
  header := b
  populated := pop
  code := code
  ok := ok
  group v := ((b.read? go cs v fuel).get (all v)).val
  meets v := ((b.read? go cs v fuel).get (all v)).property.1

theorem Family.fromReader_exact (pop : Nonempty b.Index) {fuel : Nat}
    (all : ∀ v, (b.read? go cs v fuel).isSome) (v : b.Index) :
    ((Family.fromReader b go cs pop all).group v).clauses = List.ofFn (cs v) :=
  ((b.read? go cs v fuel).get (all v)).property.2

end Silmaril.Logic.Lem.Indreln.Source.Sized
