module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Declaration

/-! # Calling a qualified family from the common expression checker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Elaboration (Check reject World Frame Namespace Key components Synth Checked)
open Core (Term Ctx Ref)

variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- Tie a typed log entry to the family actually installed under the canonical key. -/
structure Callee (i : Site w) (ns : Namespace) (p : Surface.Path) where
  key : Key
  resolves : ns.Resolves (components p) key
  sig : Signature
  frozen : i.table.lookup key = some sig
  hom : Core.Hom sig.lower.scheme.fragment w.frag
  found : w.familyAt key = some (family sig hom)

def calleeAt (i : Site w) (ns : Namespace) (p : Surface.Path) : Check (Callee i ns p) := do
  let sp := p.root.span
  let ⟨key, hk⟩ ← ns.resolve sp (components p)
  match h : i.table.lookup key, ha : w.familyAt key with
  | some q, some a =>
    let some ⟨f, eq⟩ := recover q a | reject sp "incorrect qualified family profile"
    return ⟨key, hk, q, h, f, eq ▸ ha⟩
  | _, _ => reject sp "unknown qualified numeric family"

variable {i : Site w} {p : Surface.Path}

structure Instance (c : Callee i ns p) (n : Nat) where
  sizes : Assignment c.sig.plain.params.sizes.length
  admitted : Satisfies c.sig.plain.scheme.ranges sizes
  args : Fin c.sig.plain.params.types.length → Core.Ty n

variable {c : Callee i ns p}

def Instance.ref {n : Nat} (u : Instance c n) : Ref (Classes.source w.frag) n :=
  ⟨_, .qualified (c.sig.instanceAt u.sizes) (symbol c.sig c.hom u.sizes u.admitted), u.args⟩

def Applies (u : Instance c ps.length) (t : Term w.frag Γ u.ref.type) : Prop :=
  ls.finIdxOf? p.root.val = none ∧ Classes.Adapter.clearUse u.ref.sym u.ref.args ∧
    ∃ rs, Classes.Adapter.Installed w (i.inventory ns).context.factories rs ∧
    Classes.Translates w.data rs (Classes.Adapter.keep Γ) (Classes.Adapter.dictionaries ls Γ) (.global u.ref) t

open Elaboration.Shape (Locals)
open Classes.Adapter (ChosenAt dictionaries Installed Spine)

/-- All domains of the original call constrain one substitution.
A family has no ordinary scheme slot. At this size we may use the
plain scheme as its own key only if its grouping is unique. -/
structure Selection (u : Instance c ps.length) (δ : Locals Γ) (xs : List Surface.Expr) where
  keys : InstanceKeys (Classes.Link.view w ((i.inventory ns).context.names w)) ns ps ls δ xs u.ref.scheme u.ref.args
  entries : List (Classes.Entry w.frag)
  installed : Installed w (i.inventory ns).context.factories entries
  dicts : ∀ j, Term w.frag Γ ((Classes.Symbol.signature u.ref.sym).domains u.ref.args j)
  chosen : ∀ j, ChosenAt (dictionaries ls Γ).env entries ((Classes.Symbol.signature u.ref.sym).goals u.ref.args j)
    (keys.inst.args ((Classes.Symbol.needs u.ref.sym).get j).param) (dicts j)

def Selection.term {u : Instance c ps.length} {δ : Locals Γ} {xs} (h : Selection u δ xs) :
    Term w.frag Γ u.ref.type :=
  Classes.Symbol.lower w.data u.ref.sym u.ref.args h.dicts

def Admitted (u : Instance c ps.length) (t : Term w.frag Γ u.ref.type) : Prop :=
  ls.finIdxOf? p.root.val = none ∧
    (Applies (ls := ls) (ps := ps) u t ∨ ∃ e xs δ, Spine e p xs ∧
      ∃ h : Selection (ls := ls) (Γ := Γ) u δ xs, t = h.term)

inductive Expression : (v : Frame) → Namespace → (ps ls : List String) → (Γ : Ctx ps.length ls.length) →
    Surface.ExprNode → (a : Core.Ty ps.length) → Term v.frag Γ a → Prop where
  | mk (w : World) (i : Site w) {ns ps ls Γ p} {c : Callee i ns p} (u : Instance c ps.length) {t} :
      Admitted (ps := ps) (ls := ls) (Γ := Γ) u t → Expression w.frame ns ps ls Γ (.ident p) u.ref.type t

def insert (u : Instance c ps.length) (fuel : Nat) :
    Check {t : Term w.frag Γ u.ref.type // Applies (ps := ps) (ls := ls) u t} := do
  if free : ls.finIdxOf? p.root.val = none then
    let some ⟨rs, hr⟩ := Classes.Adapter.load w (i.inventory ns).context.factories
      | reject p.root.span "invalid class instance table"
    let ⟨hc⟩ ← Classes.Adapter.requireClear p.root.span (Classes.Adapter.clearUse u.ref.sym u.ref.args)
    let B := Classes.Backend.mk w.data rs fuel
    match h : B.translate (Classes.Adapter.keep Γ) (Classes.Adapter.dictionaries ls Γ) (.global u.ref) with
    | none => reject p.root.span "missing dictionary or exhausted class search for numeric family"
    | some t => return ⟨t, free, hc, rs, hr, B.translate_sound h⟩
  else reject p.root.span "shadowed qualified numeric name"

def rules (t : Surface.Target) (T : Core.TypeModel) : Elaboration.Rules where
  target := t
  Note := Note
  familyInputs n := some (n.1, n.2.inputs)
  expression := Expression
  declaration a s d pub v := Declaration t T a s d.val pub v

variable {target : Surface.Target} {T : Core.TypeModel}

def admit (inc : (rules target T).Included i.policy) (u : Instance c ps.length)
    {t : Term w.frag Γ u.ref.type} (ht : Admitted (ps := ps) (ls := ls) u t) :
    Checked w ns ps ls Γ (.ident p) u.ref.type :=
  let h := inc.2.1 _ _ _ _ _ _ _ _ (.mk w i u ht)
  ⟨t, by simpa [Checked.adapt, Term.map_id] using (Checked.adapt t i.enabled h).lowers⟩

def certify (inc : (rules target T).Included i.policy) (u : Instance c ps.length)
    {t : Term w.frag Γ u.ref.type} (ht : Applies (ps := ps) (ls := ls) u t) :
    Checked w ns ps ls Γ (.ident p) u.ref.type :=
  admit inc u ⟨ht.1, .inl ht⟩

def choose (u : Instance c ps.length) (δ : Locals Γ) (xs : List Surface.Expr) (fuel : Nat) :
    Check (Selection (ps := ps) (ls := ls) u δ xs) := do
  let sp := p.root.span
  let ctx := (i.inventory ns).context
  let keys ← instanceKeys (Classes.Link.view w (ctx.names w)) ns ps ls δ xs u.ref.scheme u.ref.args sp fuel
  let some ⟨rs, hr⟩ := Classes.Adapter.load w ctx.factories | reject sp "invalid class instance table"
  let q := c.sig.instanceAt u.sizes
  let some ts := Classes.collect fun j => Classes.Adapter.buildKey (dictionaries ls Γ).env rs fuel
      (q.goals u.args j) (keys.inst.args (q.needs.get j).param)
    | reject sp "missing dictionary for numeric argument grouping"
  return ⟨keys, rs, hr, fun j => (ts j).val, fun j => (ts j).property⟩

/-- The full call retains the very operands used by dictionary search.
The global import policy above sees only the identifier. -/
inductive Selected (i : Site w) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Locals Γ) : HeadRule w ps ls Γ where
  | unique {p xs} {c : Callee i ns p} (u : Instance c ps.length) {t} : TupleShape.clear u.ref.type →
      Applies (ls := ls) (ps := ps) u t → Selected i ns ps ls δ p xs u.ref.type t
  | grouped {p xs} {c : Callee i ns p} (u : Instance c ps.length) (h : Selection (ls := ls) u δ xs) :
      ls.finIdxOf? p.root.val = none → Selected i ns ps ls δ p xs u.ref.type h.term

def referenceAt (i : Site w) (inc : (rules target T).Included i.policy) (fuel : Nat)
    (δ : Locals Γ) {e} (p : Surface.Path) (xs : List Surface.Expr) (origin : Spine e p xs)
    (ex : Source.Expected (Ty ps.length 0)) :
    Check {u : Synth w ns ps ls Γ (.ident p) // Selected i ns ps ls δ p xs u.1 u.2.term} := do
  let c ← calleeAt i ns p
  let s := c.sig.plain.scheme
  let m ← select s [] (observe s.body ex) p.root.span
  let u : Instance c ps.length :=
    ⟨fun j => (m.sizes j).eval Fin.elim0, m.admitted Fin.elim0 (by simp [Satisfies]),
      fun j => (m.types j).erase Fin.elim0⟩
  if clear : Classes.Adapter.clearUse u.ref.sym u.ref.args ∧ TupleShape.clear u.ref.type then
    let ⟨_, h⟩ ← insert (ps := ps) (ls := ls) (Γ := Γ) u fuel
    return ⟨⟨_, certify inc u h⟩, .unique u clear.2 h⟩
  if free : ls.finIdxOf? p.root.val = none then
    let h ← choose (ps := ps) (ls := ls) u δ xs fuel
    return ⟨⟨_, admit inc u ⟨free, .inr ⟨e, xs, δ, origin, h, rfl⟩⟩⟩, .grouped u h free⟩
  else reject p.root.span "incorrect qualified numeric head"

def reference (i : Site w) (inc : (rules target T).Included i.policy) (fuel : Nat)
    (p : Surface.Path) (ex : Source.Expected (Ty ps.length 0)) : Check (Synth w ns ps ls Γ (.ident p)) :=
  (referenceAt i inc fuel (.empty Γ) p [] (.name p) ex).map Subtype.val

def atSpine (i : Site w) (inc : (rules target T).Included i.policy) (fuel : Nat)
    (go : Elaboration.Recur w ns ps) (δ : Locals Γ) (e : Surface.ExprNode) (ex : Source.Expected (Ty ps.length 0)) :
    Check {u : Synth w ns ps ls Γ e // Application (Selected i ns ps ls δ) e u} :=
  onSpine go _ e (referenceAt i inc fuel δ) ex

def expressionKeys (i : Site w) (inc : (rules target T).Included i.policy) (fuel : Nat) :
    Elaboration.KeyExpressionHook w := fun ns _ go _ _ δ e hint =>
  dispatch (fun k => (i.table.lookup k).isSome || marked ns k) e.val fun _ =>
    atSpine i inc fuel go δ e.val {result := hint.map (Ty.ofCore .param)}

theorem expressionKeys_sound (i : Site w) (inc : (rules target T).Included i.policy) {fuel go δ e hint u}
    (h : expressionKeys i inc fuel ns ps go ls Γ δ e hint = some (.ok u)) :
    Application (Selected i ns ps ls δ) e.val u :=
  dispatch_sound h

def expression (i : Site w) (inc : (rules target T).Included i.policy) (fuel : Nat) :
    Elaboration.ExpressionHook w := fun ns ps go ls Γ e hint =>
  expressionKeys i inc fuel ns ps go ls Γ (.empty Γ) e hint

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
