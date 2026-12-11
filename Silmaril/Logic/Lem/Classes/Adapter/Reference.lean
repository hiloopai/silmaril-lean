module

public import Silmaril.Logic.Lem.Classes.Adapter.Keys

/-! # Passing an overloaded value to a function with a known source domain -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Recur Check reject)
open Elaboration.Shape (Locals)

/-- The receiving arrow and the referenced scheme must have the same
source domain at the selected instance. The typed receiver is the
sole recursive premise. No operand can be hidden inside the reference. -/
structure KeyedReference (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (locals : Locals Γ) (f x : Surface.Expr) (b : Ty ps.length) where
  path : Surface.Path
  name : Elaboration.Key
  origin : Spine x.val path []
  free : ls.finIdxOf? path.root.val = none
  resolved : ns.Resolves (Elaboration.components path) name
  scheme : Scheme
  symbol : Symbol w.frag scheme
  exposed : Exposes w ctx name ⟨scheme, symbol⟩
  body : Elaboration.Shape.Scheme scheme
  declared : SchemeAt ctx ns name body
  args : Fin scheme.arity → Ty ps.length
  domain : TupleShape.Key (scheme.body.subst args)
  result : TupleShape.Key b
  receiver : Elaboration.Shape.Grouping w ns ps ls Γ locals f.val (.arr domain.val result.val)
  inst : Elaboration.Shape.Specialization body args [] (scheme.body.subst args) (some domain)
  entries : List (Entry w.frag)
  installed : Installed w ctx.factories entries
  dicts : ∀ i, Term w.frag Γ (symbol.signature.domains args i)
  chosen : ∀ i, ChosenAt (dictionaries ls Γ).env entries (symbol.signature.goals args i)
    (inst.args (symbol.needs.get i).param) (dicts i)

variable {w : World} {ctx : Context} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Locals Γ} {f x : Surface.Expr} {b : Ty ps.length}

def KeyedReference.apply (ref : KeyedReference w ctx ns ps ls Γ δ f x b)
    (head : Term w.frag Γ (.arr (ref.scheme.body.subst ref.args) b)) : Term w.frag Γ b :=
  .app head (ref.symbol.lower w.data ref.args ref.dicts)

/-- Project both keys and their erasure witnesses from the grouped arrow. -/
def KeyedReference.receiving {n : Nat} {a b : Ty n} : (k : TupleShape.Key (.arr a b)) →
    Option {v : TupleShape.Key a × TupleShape.Key b // k.val = .arr v.1.val v.2.val}
  | ⟨.arr d r, h⟩ =>
    have valid : TupleShape.Valid d ∧ TupleShape.Valid r := Bool.and_eq_true_iff.mp h.1
    have erases : TupleShape.lower d = a ∧ TupleShape.lower r = b := Ty.arr.inj h.2
    some ⟨(⟨d, valid.1, erases.1⟩, ⟨r, valid.2, erases.2⟩), rfl⟩
  | _ => none

/-- Stop at an ambiguous higher-order operand. Recover the original
receiving arrow before choosing dictionaries. The solver checks the
whole source scheme with zero operands and the exact required key. -/
def referenceApp (ctx : Context) (go : Recur w ns ps) (δ : Locals Γ) (fuel : Nat)
    {r : Elaboration.Rules} (hr : w.rules = some r) (f x : Surface.Expr)
    (accept : ∀ b (ref : KeyedReference w ctx ns ps ls Γ δ f x b) head,
      r.step w.frame ns ps ls Γ (.app f x) b (ref.apply head) [⟨ls, Γ, f.val, _, head⟩]) :
    Option (Check (Elaboration.Synth w ns ps ls Γ (.app f x))) := do
  guard (x.val matches .ident _ | .paren _ | .block _)
  let ⟨(p, []), origin⟩ ← spine x.val | none
  if free : ls.finIdxOf? p.root.val = none then
    let ⟨k, name⟩ ← (ns.resolve p.root.span (Elaboration.components p)).toOption
    let ⟨⟨s, u⟩, found⟩ ← expose w ctx k
    guard (!u.needs.isEmpty)
    let .arr a b ← Elaboration.Shape.headType w ns ps ls Γ fuel f.val | none
    guard (!TupleShape.clear a)
    return do
      let ⟨σ, _⟩ ← Elaboration.arguments s a x.span
      let dom := s.body.subst σ
      let head ← Elaboration.requireType f.span (.arr dom b) (← go ls Γ f (some (.arr dom b)))
      let some key := head.shape (Elaboration.Shape.read fuel) δ
        | reject f.span "unknown receiving function grouping"
      let some ⟨(input, output), same⟩ := KeyedReference.receiving key.val | reject f.span "expected grouped arrow"
      let some ⟨body, declared⟩ := schemeAt ctx ns k s | reject x.span "missing overload scheme grouping"
      let some inst := Elaboration.Shape.specialize body σ [] dom (some input)
        | reject x.span "conflicting source grouping for overloaded operand"
      let some ⟨rs, installed⟩ := load w ctx.factories | reject x.span "invalid class table"
      let some ds := collect fun i => buildKey (dictionaries ls Γ).env rs fuel (u.signature.goals σ i)
          (inst.args (u.needs.get i).param)
        | reject x.span "missing dictionary for source tuple grouping"
      have hf : Elaboration.Shape.Grouping w ns ps ls Γ δ f.val key.val.val := key.property
      let ref : KeyedReference w ctx ns ps ls Γ δ f x b :=
        ⟨p, k, origin, free, name, s, u, found, body, declared, σ, input, output,
          same ▸ hf, inst, rs, installed, fun i => (ds i).val, fun i => (ds i).property⟩
      return ⟨b, Elaboration.Checked.adaptStep (ref.apply head.term) [head.premise] hr
        (accept b ref head.term) (List.forall_mem_singleton.mpr head.lowers)⟩
  else none

end Silmaril.Logic.Lem.Classes.Adapter
