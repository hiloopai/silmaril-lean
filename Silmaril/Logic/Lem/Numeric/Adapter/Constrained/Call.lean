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
  ls.finIdxOf? p.root.val = none ∧ ∃ rs, Classes.Adapter.Installed w (i.inventory ns).context.factories rs ∧
    Classes.Translates w.data rs (Classes.Adapter.keep Γ) (Classes.Adapter.dictionaries ls Γ) (.global u.ref) t

inductive Expression : (v : Frame) → Namespace → (ps ls : List String) → (Γ : Ctx ps.length ls.length) →
    Surface.ExprNode → (a : Core.Ty ps.length) → Term v.frag Γ a → Prop where
  | mk (w : World) (i : Site w) {ns ps ls Γ p} {c : Callee i ns p} (u : Instance c ps.length) {t} :
      Applies (ps := ps) (ls := ls) (Γ := Γ) u t → Expression w.frame ns ps ls Γ (.ident p) u.ref.type t

def insert (u : Instance c ps.length) (fuel : Nat) :
    Check {t : Term w.frag Γ u.ref.type // Applies (ps := ps) (ls := ls) u t} := do
  if free : ls.finIdxOf? p.root.val = none then
    let some ⟨rs, hr⟩ := Classes.Adapter.load w (i.inventory ns).context.factories
      | reject p.root.span "invalid class instance table"
    unless Classes.Adapter.clearUse u.ref.sym u.ref.args do
      reject p.root.span "qualified family needs the source tuple grouping"
    let B := Classes.Backend.mk w.data rs fuel
    match h : B.translate (Classes.Adapter.keep Γ) (Classes.Adapter.dictionaries ls Γ) (.global u.ref) with
    | none => reject p.root.span "missing dictionary or exhausted class search for numeric family"
    | some t => return ⟨t, free, rs, hr, B.translate_sound h⟩
  else reject p.root.span "shadowed qualified numeric name"

def rules (t : Surface.Target) (T : Core.TypeModel) : Elaboration.Rules where
  target := t
  Note := Note
  expression := Expression
  declaration a s d pub v := Declaration t T a s d.val pub v

variable {target : Surface.Target} {T : Core.TypeModel}

def certify (inc : (rules target T).Included i.policy) (u : Instance c ps.length)
    {t : Term w.frag Γ u.ref.type} (ht : Applies (ps := ps) (ls := ls) u t) :
    Checked w ns ps ls Γ (.ident p) u.ref.type :=
  let h := inc.2.1 _ _ _ _ _ _ _ _ (.mk w i u ht)
  ⟨t, by simpa [Checked.adapt, Term.map_id] using (Checked.adapt t i.enabled h).lowers⟩

def reference (i : Site w) (inc : (rules target T).Included i.policy) (fuel : Nat)
    (p : Surface.Path) (ex : Source.Expected (Ty ps.length 0)) : Check (Synth w ns ps ls Γ (.ident p)) := do
  let c ← calleeAt i ns p
  let s := c.sig.plain.scheme
  let m ← select s [] (observe s.body ex) p.root.span
  let u : Instance c ps.length :=
    ⟨fun j => (m.sizes j).eval Fin.elim0, m.admitted Fin.elim0 (by simp [Satisfies]),
      fun j => (m.types j).erase Fin.elim0⟩
  let ⟨_, h⟩ ← insert (ps := ps) (ls := ls) (Γ := Γ) u fuel
  return ⟨_, certify inc u h⟩

def expression (i : Site w) (inc : (rules target T).Included i.policy) (fuel : Nat) :
    Elaboration.ExpressionHook w := fun ns _ go ls _ e hint => do
  let p ← callee e.val
  guard (ls.finIdxOf? p.root.val).isNone
  let k ← (ns.resolve p.root.span (components p)).toOption
  guard ((i.table.lookup k.val).isSome || marked ns k.val)
  return application go (reference i inc fuel) e.val {result := hint.map (Ty.ofCore .param)}

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
