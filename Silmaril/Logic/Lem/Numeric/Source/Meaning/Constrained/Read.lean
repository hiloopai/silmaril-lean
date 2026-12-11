module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read

/-! # Reading a grouped numeric family application -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained
open Reconstruction.Expression
open Elaboration (World Namespace)
open Core (Term Ctx)
open Adapter.Constrained (Instance)
open Classes.Adapter (dictionaries)
open Classes.Reconstruction.Indexed (Operands clearDomains)

variable {w : World} {i : Adapter.Constrained.Site w} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {b : Core.Ty ps.length}

/-- The plain arrow in the supplied term suggests sizes and ordinary
arguments. Reconstruct every operand key and dictionary from source
before comparing the entire hidden dictionary application. -/
def proposer (i : Adapter.Constrained.Site w) (ns : Namespace) (depth := 256) :
    Read.Proposer w (X := Form i ns ps) code ready
  | ⟨ls, Γ, e, b⟩, t => do
    let some ⟨(p, xs), shape⟩ := Classes.Adapter.spine e | none
    if free : ls.finIdxOf? p.root.val = none ∧ clearDomains b then
      let .ok c := Adapter.Constrained.calleeAt i ns p | none
      let some a := Classes.Reconstruction.Indexed.headType? xs.length t | none
      let s := c.sig.plain.scheme
      let obs : Adapter.Observations _ _ ps.length 0 := [(s.body, Ty.ofCore .param a)]
      let .ok m := Adapter.select s [] obs p.root.span | none
      let u : Instance c ps.length :=
        ⟨fun j => (m.sizes j).eval Fin.elim0, m.admitted Fin.elim0 (by simp [Satisfies]),
          fun j => (m.types j).erase Fin.elim0⟩
      let ctx := (i.inventory ns).context
      let some args := Operands.read? w ctx ns depth Γ b u.ref.type xs | none
      let some ⟨key, origin⟩ := Adapter.instanceOrigin (Classes.Link.view w (ctx.names w)) ns none b u.ref.scheme | none
      let some inst := Elaboration.Shape.specialize key u.ref.args args.keys b (Elaboration.Shape.recover b) | none
      let keys : Adapter.InstanceKeys (Classes.Link.view w (ctx.names w)) ns ps ls (.empty Γ) xs u.ref.scheme u.ref.args :=
        ⟨b, args.keys, args.seen, key, origin, inst⟩
      let some ⟨entries, installed⟩ := Classes.Adapter.load w ctx.factories | none
      let some ⟨ds, chosen⟩ := Classes.Reconstruction.Indexed.arguments? (dictionaries ls Γ) entries depth
        u.ref.sym u.ref.args inst.args | none
      let call : Call i ns ps ls Γ e b := ⟨p, xs, shape, free.1, c, u, args.spine, keys, rfl, entries, installed, ds, chosen⟩
      let some parts := args.spine.split? t | none
      let some ⟨eq⟩ := Read.same? w (ds.code w.data) parts.head | none
      return ⟨xs.length, call.operands.sites ls Γ, .call call, parts.children,
        (congrArg (fun v => args.spine.apply v parts.children) eq).trans parts.eq, free.2⟩
    else none

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained
