module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Received.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read

/-! # Reading the exact specialization of a bare constrained operand -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Received
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace)
variable {ps : List String}

/-- The carrier guides the search, but the key must come from the
original receiver. Reconstruct the ordered evidence at that key and
compare the entire operand, including factory symbols, to the term. -/
def proposer (w : World) (ctx : Adapter.Context) (ns : Namespace) (depth := 128) :
    Read.Proposer w (X := Form w ctx ns ps) code ready
  | ⟨ls, Γ, .app f x, b⟩, t => do
    let some (.arr a _) := Indexed.headType? 1 t | none
    let false := TupleShape.clear a | none
    let some ⟨(p, []), origin⟩ := Adapter.spine x.val | none
    if free : ls.finIdxOf? p.root.val = none then
      let .ok ⟨k, hk⟩ := ns.resolve p.root.span (Elaboration.components p) | none
      let some ⟨⟨s, u⟩, exposed⟩ := Adapter.expose w ctx k | none
      if needs : u.needs ≠ [] then
        let .ok ⟨σ, _⟩ := Elaboration.arguments s a x.span | none
        let dom := s.body.subst σ
        let some parts := Read.argument? dom t | none
        let some ⟨key, valid⟩ := Elaboration.Shape.readNode w ns ps ls Γ (.empty Γ) depth f.val (.arr dom b) | none
        let some ⟨(input, output), eq⟩ := Adapter.KeyedReference.receiving key | none
        let some ⟨body, declared⟩ := Adapter.schemeAt ctx ns k s | none
        let some inst := Elaboration.Shape.specialize body σ [] dom (some input) | none
        let some ⟨entries, installed⟩ := Adapter.load w ctx.factories | none
        let some ⟨ds, chosen⟩ := Indexed.arguments? (Adapter.dictionaries ls Γ) entries depth u σ inst.args | none
        let some ⟨same⟩ := Read.same? w (ds.code w.data) parts.arg | none
        let ref : Reference w ctx ns ps ls Γ p := ⟨k, free, hk, s, u, exposed, needs, σ, entries, installed, ds⟩
        let v : Operand w ctx ns ps ls Γ x b := ⟨p, origin, ref, body, declared, input, output, inst, chosen⟩
        have seen : Elaboration.Shape.Grouping w ns ps ls Γ (.empty Γ) f.val key.val := valid
        have received : Elaboration.Shape.Grouping w ns ps ls Γ (.empty Γ) f.val (.arr input.val output.val) := eq ▸ seen
        return ⟨1, _, .pass f v, fun _ => parts.fn, parts.assemble rfl same, received⟩
      else none
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Classes.Reconstruction.Received
