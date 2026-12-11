module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Defs

/-! # Checking the issued extension and original class-component log -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction.Expression
open Elaboration (World Extension Component Rules Scope Publication NoteType Key)
open CrossTarget.Scheduled (checkStored)

local instance : DecidableEq Classes.Profile
  | ⟨c, q, b⟩, ⟨d, s, f⟩ => decidable_of_iff (c = d ∧ q = s ∧ b = f) (by simp only [Classes.Profile.mk.injEq])

def noteEq? : (x y : Adapter.Note) → Option (PLift (x = y))
  | .cls c js, .cls d ks =>
    if h : c = d then by
      subst d
      exact if e : js = ks then some ⟨congrArg _ e⟩ else none
    else none
  | .factory k a old, .factory l b prev =>
    if h : k = l ∧ a = b ∧ old = prev then some ⟨by rw [h.1, h.2.1, h.2.2]⟩ else none
  | _, _ => none

variable {t : Surface.Target} {D : TypeModel} {r : Rules} (inc : Component (Adapter.rules t) r D)
    {w v : World} (on : w.rules = some r)

def posted? (x : NoteType w.rules) (n : Adapter.Note) :
    Option (PLift (Recorded inc on (.note w x) n)) := do
  let some ⟨y, hy⟩ := (inc.notes.get? (cast (congrArg NoteType on) x)).attach | none
  let ⟨eq⟩ ← noteEq? y n
  have h : inc.notes.get? (cast (congrArg NoteType on) x) = some n := eq ▸ hy
  return ⟨by
    change ((cast (congrArg NoteType on) x :: w.notesFor on).filterMap inc.notes.get?) = _
    erw [List.filterMap_cons, h]; rfl⟩

/-- Match the canonical fresh projection sequence, including its end. -/
def projections? (c : Class) : {w v : World} → Extension w v → (js : List c.Field) →
    Option (PLift (Adapter.Projections c w js v))
  | _, _, .id w, [] => some ⟨.nil w⟩
  | _, _, .comp (.add w k q b fresh none) tail, j :: js => do
    let ⟨more⟩ ← projections? c tail js
    if keyEq : k = Adapter.methodKey c j then
      if ty : q = (c.signature j).lower then
        let ⟨eq⟩ ← Read.same? w (ty ▸ b) (c.selector j w.data)
        return ⟨by subst k; subst q; cases eq; exact .cons w j fresh more⟩
      else none
    else none
  | _, _, _, _ => none

def selectors? (w v : World) (c : Class) : Option (PLift (Selectors w v c)) := do
  let perField := fun (j : c.Field) => show Option (PLift (w.lookup (Adapter.methodKey c j) = none ∧
    ∃ sym : v.frag.Const (c.signature j).lower, v.lookup (Adapter.methodKey c j) = some ⟨_, sym⟩ ∧
      CrossTarget.Scheduled.Stored v (Adapter.methodKey c j) (s := (c.signature j).lower) (c.selector j v.data))) from do
    let k := Adapter.methodKey c j
    if h : (w.lookup k).isNone then
      let ⟨sym, found⟩ ← Link.qualified? v k (c.signature j)
      let ⟨saved⟩ ← checkStored v k (s := (c.signature j).lower) (c.selector j v.data)
      return ⟨Option.isNone_iff_eq_none.mp h, sym, found, saved⟩
    else none
  let ok ← collect perField
  return ⟨fun j => (ok j).down⟩

def registration? (s : Scope) (d : Surface.Decl) (p : Publication) (fuel : Nat) :
    {v : World} → (f : Extension w v) → Option (Registration inc on f s d p)
  | _, @Extension.comp _ u _ g (.note _ x) => do
    let .ok ⟨c, hc⟩ := Source.readClassIn s.visible fuel s.path d | none
    match hd : d.val with
    | .classDef _ name arg ms =>
      let active := Adapter.activeMethods t ms
      let keys := Adapter.methodKeys s.visible arg active fuel
      let is := Adapter.activeFields t d.val c
      let dst := Adapter.targetClass c is
      let n := Adapter.Note.cls c is
      let f := g.comp (.note u x)
      if ok : Adapter.clearMethods s active ∧ Adapter.classNames s name.val active (keys.map Subtype.val) = p ∧
          Development.installs f = false then
        let some ⟨projects⟩ := projections? dst g (List.finRange dst.methods.length) | none
        let some ⟨selectors⟩ := selectors? w (u.prepend x) dst | none
        let some ⟨posted⟩ := posted? inc (g.rules_eq.trans on) x n | none
        have step : Adapter.Installs t w s d (prior inc on s) p u n :=
          ok.2.1 ▸ .cls c (keys := keys) hd ok.1 hc projects
        have same := List.cons.inj ((inc.read_note (g.rules_eq.trans on) n).symm.trans (step.read_step inc on g))
        return ⟨c, hc, .mk g x step, posted.trans (congrArg (List.cons n) same.2), selectors, ok.2.2⟩
      else none
    | _ => none
  | _, _ => none

def factory? (s : Scope) (d : Surface.Decl) (p : Publication) (fuel : Nat)
    (L : Language w) (go : Option (Adapter.CheckChildren w s.visible))
    (f : Extension w v) (aligned : L.Aligned (prior inc on s).context s.visible := by first | exact True.intro | rfl) :
    Option (Factory inc on f s d p) :=
  match v, f with
  | _, .comp (.add _ k q b fresh none) (.note _ x) => do
    let info := prior inc on s
    let .ok ⟨a, ha⟩ := info.readInstance s.visible fuel d | none
    let dst := retained info.context a
    if ok : p = Adapter.instanceNames d.span ∧ Adapter.freshInstance s info.context a.profile ∧ k = key s d then
      if ty : q = dst.builder.lower then
        let .ok ⟨old, reports⟩ := Adapter.overlap w info.context dst d.span fuel | none
        let some ⟨posted⟩ := posted? inc (w := w.extend k q b) on x (.factory (key s d) dst old) | none
        let some ⟨xs, eq⟩ := fields? w dst (ty ▸ b) | none
        let rows ← Read.children? (field? L go ha xs fuel)
        if complete : Complete rows then
          have added : Added w (key s d) _ (packed w dst xs)
              ((Extension.add w k q b fresh).comp (.note (w.extend k q b) x)) := by
            rw [eq, ← ok.2.2]; cases ty; exact .mk fresh x
          return ⟨a, ha, ok.1, ok.2.1, old, reports, posted, xs, added, L, aligned, rows, complete⟩
        else none
      else none
    else none
  | _, _ => none

/-- Partial evidence recovery. Failure, including a depth limit, makes
no assertion about the language or the admitted interpretations. -/
def read? (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) (fuel := 512)
    (L : Language w := .calls) (go : Option (Adapter.CheckChildren w s.visible) := none)
    (aligned : L.Aligned (prior inc on s).context s.visible := by first | exact True.intro | rfl) :
    Option (Evidence inc on f s d p) :=
  match d.val with
  | .classDef .. => (registration? inc on s d p fuel f).map Sum.inl
  | .instanceDef .. => (factory? inc on s d p fuel L go f aligned).map Sum.inr
  | _ => none

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
