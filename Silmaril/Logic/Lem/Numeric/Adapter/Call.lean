module

public import Silmaril.Logic.Lem.Numeric.Adapter.Resolve
public import Silmaril.Logic.Lem.Numeric.Adapter.Spine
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

/-- In source calls, agreement of the erased observations is insufficient
when a parameter can represent more than one source grouping. -/
inductive PlainHead (w : World) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Shape.Locals Γ) : HeadRule w ps ls Γ where
  | mk {p xs x f} (ν : Assignment f.lengths) (ok : Satisfies f.scheme.ranges ν)
      (τ : Fin f.arity → Core.Ty ps.length) :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) x → w.familyAt x = some f →
      (TupleShape.clear ((f.scheme.body.erase ν).subst τ) ∨
        Nonempty (InstanceKeys w ns ps ls δ xs ⟨f.arity, f.scheme.body.erase ν⟩ τ (some p))) →
      PlainHead w ns ps ls δ p xs _ (.global ⟨_, f.symbol ν ok, τ⟩)

def Calls.referenceAt (c : Calls w r) (δ : Shape.Locals Γ) (p : Surface.Path) (xs : List Surface.Expr)
    (ex : Source.Expected (Ty ps.length 0)) :
    Check {u : Synth w ns ps ls Γ (.ident p) // PlainHead w ns ps ls δ p xs u.1 u.2.term} := do
  if free : ls.finIdxOf? p.root.val = none then
    let ⟨x, hx⟩ ← ns.resolve p.root.span (components p)
    match h : w.familyAt x with
    | none => reject p.root.span "unknown numeric family"
    | some f =>
      if Constrained.marked ns x then reject p.root.span "qualified family requires dictionary selection"
      let m ← select f.scheme [] (observe f.scheme.body ex) p.root.span
      let ν := fun i => (m.sizes i).eval Fin.elim0
      have ok := m.admitted Fin.elim0 (by simp [Satisfies])
      let τ := fun i => (m.types i).erase Fin.elim0
      let s : Core.Scheme := ⟨f.arity, f.scheme.body.erase ν⟩
      let u := c.checked p f ν ok τ free hx h
      if clear : TupleShape.clear (s.body.subst τ) then
        return ⟨u, .mk ν ok τ free hx h (.inl clear)⟩
      let keys ← instanceKeys w ns ps ls δ xs s τ p.root.span 512 (some p)
      return ⟨u, .mk ν ok τ free hx h (.inr ⟨keys⟩)⟩
  else reject p.root.span "shadowed numeric family"

def Calls.reference (c : Calls w r) (p : Surface.Path) (ex : Source.Expected (Ty ps.length 0)) :
    Check (Synth w ns ps ls Γ (.ident p)) :=
  (c.referenceAt (.empty Γ) p [] ex).map Subtype.val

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

def application (go : Recur w ns ps)
    (name : (p : Surface.Path) → Source.Expected (Ty ps.length 0) → Check (Synth w ns ps ls Γ (.ident p)))
    (e : Surface.ExprNode) (ex : Source.Expected (Ty ps.length 0)) : Check (Synth w ns ps ls Γ e) :=
  let H : HeadRule w ps ls Γ := fun p _ a t => Lowers w ns ps ls Γ (.ident p) a t.erase
  (onSpine go H e (fun p _ _ ex => (name p ex).map fun u => ⟨u, u.2.lowers⟩) ex).map Subtype.val

def Calls.atSpine (c : Calls w r) (go : Recur w ns ps) (δ : Shape.Locals Γ)
    (e : Surface.ExprNode) (ex : Source.Expected (Ty ps.length 0)) :
    Check {u : Synth w ns ps ls Γ e // Application (PlainHead w ns ps ls δ) e u} :=
  onSpine go _ e (fun p xs _ => c.referenceAt δ p xs) ex

def Calls.apply (c : Calls w r) (go : Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) (ex : Source.Expected (Ty ps.length 0)) :=
  (c.atSpine go (.empty Γ) e ex).map Subtype.val

/-- Commit to an error as soon as the free canonical head belongs to
this component. The application certificate can be recovered at any
successful hook result. -/
def dispatch {H : HeadRule w ps ls Γ} (accept : Key → Bool) (e : Surface.ExprNode)
    (run : Unit → Check {u : Synth w ns ps ls Γ e // Application H e u}) : Option (Check (Synth w ns ps ls Γ e)) :=
  let key := do
    let p ← callee e
    guard (ls.finIdxOf? p.root.val).isNone
    return (← (ns.resolve p.root.span (components p)).toOption).val
  if key.any accept then some ((run ()).map Subtype.val) else none

theorem dispatch_sound {H : HeadRule w ps ls Γ} {accept e run} {u : Synth w ns ps ls Γ e}
    (h : dispatch (H := H) accept e run = some (.ok u)) : Application H e u := by
  simp only [dispatch] at h
  split at h <;> rcases eq : run () with _ | ⟨v, hv⟩ <;> simp [eq, Except.map] at h
  exact h ▸ hv

def Calls.hookKeys (c : Calls w r) : KeyExpressionHook w := fun _ _ go _ _ δ e hint =>
  dispatch (fun k => (w.familyAt k).isSome) e.val fun _ =>
    c.atSpine go δ e.val {result := hint.map (Ty.ofCore .param)}

theorem Calls.hookKeys_sound (c : Calls w r) {go δ e hint u}
    (h : c.hookKeys ns ps go ls Γ δ e hint = some (.ok u)) :
    Application (PlainHead w ns ps ls δ) e.val u :=
  dispatch_sound h

def Calls.hook (c : Calls w r) : ExpressionHook w := fun ns ps go ls Γ e hint =>
  c.hookKeys ns ps go ls Γ (.empty Γ) e hint

end Silmaril.Logic.Lem.Numeric.Adapter
