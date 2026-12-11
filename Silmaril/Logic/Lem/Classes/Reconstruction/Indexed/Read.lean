module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Read

/-! # Reading grouped applications of qualified Lem symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Indexed
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace)

variable {F : Fragment} {n d : Nat} {s : Scheme} {Γ : Ctx n d}

/-- Resolve at the grouped goals. Preserve the original factories at
every node and check the local slots of all abstract leaves. -/
def arguments? (slots : Bindings Γ) (rs : List (Entry F)) (depth : Nat) (u : Symbol F s)
    (σ : Fin s.arity → Ty n) (keys : ∀ i, TupleShape.Key (σ i)) :
    Option {ds : Arguments slots u σ //
      ∀ i, Grouping.Choice rs (keys (u.needs.get i).param).val (ds.tree i)} := do
  let atGoal (g : Goal n) (key : TupleShape.Key g.arg) :
      Option {e : Evidence F g // Grouping.Choice rs key.val e ∧ ∀ p ∈ e.requirements, (slots p).isSome} := do
    let ⟨e, selected⟩ ← Grouping.choose rs depth g key.val
    if ok : ∀ p ∈ e.requirements, (slots p).isSome then some ⟨e, selected, ok⟩ else none
  let es ← collect fun i => atGoal (u.signature.goals σ i) (keys (u.needs.get i).param)
  return ⟨⟨fun i => (es i).val, fun i => (es i).property.2⟩, fun i => (es i).property.1⟩

/-- Leave hidden dictionary applications on the head. -/
def headType? : Nat → {b : Ty n} → Term F Γ b → Option (Ty n)
  | 0, b, _ => some b
  | k+1, _, .app f _ => headType? k f
  | _, _, _ => none

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a b : Ty ps.length} {xs : List Surface.Expr}

namespace Operands

structure Checked (w : World) (ctx : Adapter.Context) (ns : Namespace) (Γ : Ctx ps.length ls.length)
    (a : Ty ps.length) (xs : List Surface.Expr) (b : Ty ps.length) where
  spine : Operands ps a xs b
  keys : List (Ty ps.length)
  seen : Adapter.Domains (Adapter.Inputs w ctx ns ps ls Γ) (.empty Γ) a xs keys b

/-- Unknown local groupings are left unknown. Only the original syntax
and visible schemes can disambiguate a non-unique carrier here. -/
def read? (w : World) (ctx : Adapter.Context) (ns : Namespace) (depth : Nat)
    (Γ : Ctx ps.length ls.length) (b : Ty ps.length) :
    (a : Ty ps.length) → (xs : List Surface.Expr) → Option (Checked w ctx ns Γ a xs b)
  | a, [] => if h : a = b then some (h ▸ ⟨.nil a, [], .nil a⟩) else none
  | .arr a t, x :: xs => do
    let ⟨key, valid⟩ ← Elaboration.Shape.readNode (Link.view w (ctx.names w)) ns ps ls Γ (.empty Γ) depth x.val a
    let more ← read? w ctx ns depth Γ b t xs
    return ⟨.cons x a more.spine, key.val :: more.keys, .cons key valid more.seen⟩
  | _, _ => none

structure Split (o : Operands ps a xs b) (t : Term F Γ b) where
  head : Term F Γ a
  children : ∀ i, Term F Γ (o.domain i)
  eq : o.apply head children = t

def split? (t : Term F Γ b) : {a : Ty ps.length} → {xs : List Surface.Expr} →
    (o : Operands ps a xs b) → Option (Split o t)
  | _, _, .nil _ => some ⟨t, fun i => i.elim0, rfl⟩
  | _, _, .cons x a k => do
    let more ← split? t k
    let h ← Read.argument? a more.head
    let children : ∀ i, Term F Γ ((Operands.cons x a k).domain i) :=
      Fin.cases (motive := fun i => Term F Γ ((Operands.cons x a k).domain i)) h.arg more.children
    return ⟨h.fn, children,
      (congrArg (fun v => k.apply v more.children) h.eq).trans more.eq⟩

end Operands

/-- Reconstruct a whole constrained application. Decline an ambiguous
remaining arrow so a prefix cannot bypass later operand checks. -/
def proposer (w : World) (ctx : Adapter.Context) (ns : Namespace) (depth := 128) :
    Read.Proposer w (X := Form w ctx ns ps) code ready
  | ⟨ls, Γ, .app f x, b⟩, t => do
    let some ⟨(p, xs), origin⟩ := Adapter.spine (.app f x) | none
    if free : ls.finIdxOf? p.root.val = none then
      let .ok ⟨k, hk⟩ := ns.resolve p.root.span (Elaboration.components p) | none
      let some ⟨⟨s, u⟩, exposed⟩ := Adapter.expose w ctx k | none
      if ok : u.needs ≠ [] ∧ clearDomains b then
        let some a := headType? xs.length t | none
        let .ok ⟨σ, _⟩ := Elaboration.arguments s a p.root.span | none
        let some ⟨body, declared⟩ := Adapter.schemeAt ctx ns k s | none
        let some args := Operands.read? w ctx ns depth Γ b (s.body.subst σ) xs | none
        let some inst := Elaboration.Shape.specialize body σ args.keys b (Elaboration.Shape.recover b) | none
        let some ⟨entries, installed⟩ := Adapter.load w ctx.factories | none
        let some ⟨ds, chosen⟩ := arguments? (Adapter.dictionaries ls Γ) entries depth u σ inst.args | none
        let r : Reference w ctx ns ps ls Γ p := ⟨k, free, hk, s, u, exposed, ok.1, σ, entries, installed, ds⟩
        let c : Call w ctx ns ps ls Γ f x b := ⟨ok.2, p, xs, origin, r, args.spine, body, declared, args.keys, inst, chosen⟩
        let some u := args.spine.split? t | none
        let some ⟨equal⟩ := Read.same? w (ds.code w.data) u.head | none
        return ⟨xs.length, c.operands.sites ls Γ, .call c, u.children,
          (congrArg (fun v => args.spine.apply v u.children) equal).trans u.eq, args.seen⟩
      else none
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Classes.Reconstruction.Indexed
