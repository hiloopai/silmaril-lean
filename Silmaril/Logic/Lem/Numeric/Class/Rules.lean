module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Body

/-! # Typed installations for numeric classes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Elaboration (Frame World Namespace Scope Rules NoteMap Publication Extension DeclPremise)
variable {r : Rules}

def history {w : World} (hr : w.rules = some r) (m : NoteMap Note r.Note) :=
  (w.notesFor hr).filterMap m.get?

def Header.add (c : Header) (i : c.Index) (w : World) (hr : w.rules = some r) (m : NoteMap Note r.Note) :=
  (w.install (c.batch i w)).prepend (w.noteOf hr (m.put (.method c i)))

/-- Every active selector gets its own all-width interpretation and
hidden-input profile. The full source class is frozen once. -/
inductive Selectors (c : Header) (m : NoteMap Note r.Note) : World → List c.Index → World → Prop where
  | nil (w : World) (hr : w.rules = some r) :
      Selectors c m w [] (w.prepend (w.noteOf hr (m.put (.header c))))
  | cons (w : World) (hr : w.rules = some r) (i : c.Index) {is v} :
      w.lookup (c.key i) = none → w.familyAt (c.key i) = none →
      Selectors c m (c.add i w hr m) is v → Selectors c m w (i :: is) v

inductive Declaration (t : Surface.Target) : Frame → Scope → Surface.Decl → Publication → Frame → Prop where
  | cls {policy} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {s d pub c} {v : World} :
      ClassIn t s d.val pub c → (headers (history hr m)).lookup c.path = none →
      Selectors c m w (c.active t) v → Declaration t w.frame s d pub v.frame
  | spec {policy} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note) {s d x ascii ty q}
      {atSite : Option (Adapter.Constrained.Site w)} :
      d.val = .spec x ascii ty → q.Specifies s.visible (Qualified.lookup s.visible (history hr m) atSite) ty →
      Declaration t w.frame s d (q.pending x.val ascii)
        (w.prepend (w.noteOf hr (m.put (.pending (s.key x.val) q)))).frame
  | family {policy T} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note) {s d ts b x rhs v}
      (body : Qualified.Body w (history hr m) s x.val rhs) (hd : w.types = Vector.types T)
      (hv : v.types = Vector.types T) (a : Adapter.Realization (w.runtimeAt hd) body.sig.lower.scheme
        body.term (v.runtimeAt hv)) :
      d.val = .value (.plain ts b) → Elaboration.selected t ts = true → Elaboration.bindingRhs b = some (x, rhs) →
      s.visible.constructorAt [x.val] = none → w.lookup (s.key x.val) = none → w.familyAt (s.key x.val) = none →
      v.familyAt (s.key x.val) = some a.family →
      Declaration t w.frame s d (Qualified.names s x.val) v

def Instance.add (a : Instance) (w : World) (hr : w.rules = some r) (m : NoteMap Note r.Note)
    (key : Elaboration.Key) (xs : a.Terms w) :=
  (w.extend key _ (a.body w xs)).prepend (w.noteOf hr (m.put (.factory a.cls.path a.width key)))

/-- Each method, even a hidden one, is a separate premise of the
enclosing policy at its specialized type in the preceding world. -/
inductive Step : (w : Frame) → Scope → Surface.Decl → Publication → Frame → List (DeclPremise w.frag) → Prop where
  | factory {policy} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {s d} (a : Instance) (xs : a.Terms w) (cs : a.cls.Index → DeclPremise w.frag) :
      InstanceIn s (history hr m) d.val a → w.lookup (s.key (Classes.Adapter.factoryName d.span)) = none →
      (∀ i, TupleShape.clear (a.cls.atWidth a.width i) ∧
        Classes.Adapter.ChildOf s.visible [] [] (a.bodies i).val (xs i) (cs i)) →
      Step w.frame s d (Classes.Adapter.instanceNames d.span)
        (a.add w hr m (s.key (Classes.Adapter.factoryName d.span)) xs).frame (List.ofFn cs)

inductive Expression : (w : Frame) → Namespace → (ps ls : List String) → (Γ : Core.Ctx ps.length ls.length) →
    Surface.ExprNode → (b : Core.Ty ps.length) → Core.Term w.frag Γ b → Prop where
  | method {policy} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {ns ps ls Γ p} (u : Call w (history hr m) ns p) :
      ls.finIdxOf? p.root.val = none → TupleShape.clear (u.type ps.length) →
      Expression w.frame ns ps ls Γ (.ident p) (u.type ps.length) u.term
  | family {policy} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {ns ps ls Γ p} (u : Qualified.Closed w (history hr m) ns p Γ) :
      ls.finIdxOf? p.root.val = none → Expression w.frame ns ps ls Γ (.ident p) u.type u.term

def rules (t : Surface.Target) : Rules where
  target := t
  Note := Note
  familyInputs := Note.inputs
  expression := Expression
  declaration := Declaration t
  declarationStep := Step

end Silmaril.Logic.Lem.Numeric.Class
