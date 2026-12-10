module

public import Silmaril.Logic.Lem.Numeric.Adapter.Resolve
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Calls from ordinary Core expressions into admitted numeric families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration
open Core (Ctx Term Ref)

variable {w : World} {r : Rules} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- Local shadowing, canonical identity and admission are all required.
The constant is exactly the family symbol, including its size assignment. -/
inductive Call (w : Frame)
    (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length) :
    Surface.ExprNode → {a : Core.Ty ps.length} → Term w.frag Γ a → Prop where
  | instanceOf {p x f} (ν : Assignment f.lengths) (ok : Satisfies f.scheme.ranges ν)
      (τ : Fin f.arity → Core.Ty ps.length) :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) x → w.familyAt x = some f →
      Call w ns ps ls Γ (.ident p) (.global ⟨_, f.symbol ν ok, τ⟩)

structure Calls (w : World) (r : Rules) where
  policy : w.rules = some r
  permits : ∀ ns ps ls Γ e a t, Call w.frame ns ps ls Γ e (a := a) t →
    r.expression w.frame ns ps ls Γ e a t

def Calls.checked (c : Calls w r) (p : Surface.Path) {x} (f : Family w.frag)
    (ν : Assignment f.lengths) (ok : Satisfies f.scheme.ranges ν) (τ : Fin f.arity → Core.Ty ps.length)
    (free : ls.finIdxOf? p.root.val = none) (hx : ns.Resolves (components p) x) (h : w.familyAt x = some f) :
    Synth w ns ps ls Γ (.ident p) :=
  let ref : Ref w.frag ps.length := ⟨_, f.symbol ν ok, τ⟩
  ⟨ref.type, Checked.adapt (.global ref) c.policy
    (c.permits _ _ _ _ _ _ _ (.instanceOf (w := w.frame) (f := f) (ps := ps) ν ok τ free hx h))⟩

def Calls.reference (c : Calls w r) (p : Surface.Path) (ex : Source.Expected (Ty ps.length 0)) :
    Check (Synth w ns ps ls Γ (.ident p)) := do
  if free : ls.finIdxOf? p.root.val = none then
    let ⟨x, hx⟩ ← ns.resolve p.root.span (components p)
    match h : w.familyAt x with
    | none => reject p.root.span "unknown numeric family"
    | some f =>
      let m ← select f.scheme [] (observe f.scheme.body ex) p.root.span
      let ν := fun i => (m.sizes i).eval Fin.elim0
      have ok := m.admitted Fin.elim0 (by simp [Satisfies])
      let τ := fun i => (m.types i).erase Fin.elim0
      return c.checked p f ν ok τ free hx h
  else reject p.root.span "shadowed numeric family"

/-- A closed instance of the shared family profile. Size and type slots
each keep their declared order, including slots absent from the body. -/
def InstanceType (q : FamilyProfile) (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0) : Prop :=
  ∃ (hs : q.lengths = sizes.length) (ht : q.arity = args.length),
    let ν := fun i => sizes.get (Fin.cast hs i)
    let τ := fun i => args.get (Fin.cast ht i)
    Satisfies q.scheme.ranges ν ∧ a = (q.scheme.body.erase ν).subst τ

/-- Semantics of a closed import at the two ordered lists supplied by its client. -/
def InstanceValue {D : Core.TypeModel} {F : Core.Fragment} (M : @Core.Model D F)
    (f : Family F) (sizes : List Nat) (args : List (Core.Ty 0))
    {a : Core.Ty 0} (t : Term F Fin.elim0 a) : Prop :=
  letI := D
  ∃ (hs : f.lengths = sizes.length) (ht : f.arity = args.length),
    let ν := fun i => sizes.get (Fin.cast hs i)
    let τ := fun i => args.get (Fin.cast ht i)
    ∃ ok : Satisfies f.scheme.ranges ν, a = (f.scheme.body.erase ν).subst τ ∧
      HEq (t.value M Fin.elim0) (M _ (f.symbol ν ok) (fun i => (τ i).denote Fin.elim0))

/-- A public import certifies the actual lists supplied by the client, even
when different numeric instances have the same erased type. -/
structure Imported (w : World) (ns : Namespace) (p : Surface.Path)
    (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0)
    extends Checked w ns [] [] Fin.elim0 (.ident p) a where
  denotes : ∃ x f, ns.Resolves (components p) x ∧ w.familyAt x = some f ∧
    InstanceValue w.runtime f sizes args term

/-- An external caller can specify parameters absent from the result type,
such as the index in `val nth : forall ''i ''w. ...`. This is a typed import
operation, not additional Lem syntax. -/
def Calls.explicit (c : Calls w r) (ns : Namespace) (path : Surface.Path)
    (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0) :
    Check (Imported w ns path sizes args a) := do
  let ⟨key, hk⟩ ← ns.resolve path.root.span (components path)
  match h : w.familyAt key with
  | none => reject path.root.span "unknown numeric family"
  | some f =>
    if hs : f.lengths = sizes.length then
      if ht : f.arity = args.length then
        let ν := fun i => sizes.get (Fin.cast hs i)
        let τ := fun i => args.get (Fin.cast ht i)
        if ok : Satisfies f.scheme.ranges ν then
          let u := c.checked (ps := []) (ls := []) (Γ := Fin.elim0) path f ν ok τ rfl hk h
          let result : Imported w ns path sizes args u.1 :=
            ⟨u.2, key, f, hk, h, hs, ht, ok, rfl, cast_heq _ _⟩
          if eq : u.1 = a then return eq ▸ result
          else reject path.root.span "numeric import type mismatch"
        else reject path.root.span "numeric instance violates declared constraints"
      else reject path.root.span "wrong number of type arguments"
    else reject path.root.span "wrong number of size arguments"

def callee : Surface.ExprNode → Option Surface.Path
  | .ident p => some p
  | .app f _ | .paren f | .block f => callee f.val
  | _ => none

/-- Recursion is confined to the function spine. Every argument goes
through the common checker, including hooks of other components. -/
def application (go : Recur w ns ps)
    (name : (p : Surface.Path) → Source.Expected (Ty ps.length 0) → Check (Synth w ns ps ls Γ (.ident p))) :
    (e : Surface.ExprNode) → Source.Expected (Ty ps.length 0) → Check (Synth w ns ps ls Γ e)
  | .ident p, ex => name p ex
  | .paren f, ex => do
    let ⟨a, t, h⟩ ← application go name f.val ex
    return ⟨a, t, .paren h⟩
  | .block f, ex => do
    let ⟨a, t, h⟩ ← application go name f.val ex
    return ⟨a, t, .block h⟩
  | .app f x, ex => do
    let arg := (go ls Γ x none).toOption
    let actual := arg.map fun v => Ty.ofCore .param v.1
    let ⟨.arr a b, u⟩ ← application go name f.val {ex with args := actual :: ex.args}
      | reject f.span "applied a non-function"
    let v ← match arg with
      | some v => requireType x.span a v
      | none => requireType x.span a (← go ls Γ x (some a))
    return ⟨b, .app u.term v.term, .app u.lowers v.lowers⟩
  | _, _ => reject default "expected a numeric application spine"

def Calls.apply (c : Calls w r) (go : Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length) :=
  application go (c.reference (ls := ls) (Γ := Γ))

def Calls.hook (c : Calls w r) : ExpressionHook w := fun ns _ go ls Γ e hint => do
  let p ← callee e.val
  guard (ls.finIdxOf? p.root.val).isNone
  let x ← (ns.resolve p.root.span (components p)).toOption
  guard (w.familyAt x.val).isSome
  return c.apply go ls Γ e.val {result := hint.map (Ty.ofCore .param)}

end Silmaril.Logic.Lem.Numeric.Adapter
