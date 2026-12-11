module

public import Silmaril.Logic.Lem.Numeric.Class.Rules
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Numeric class hooks for a common Lem file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Elaboration (Key Namespace Scope World Publication Extension Rules Component Check reject Synth Checked)
variable {t : Surface.Target} {r : Rules} {D : Core.TypeModel} (inc : Component (rules t) r D)

def plan (t : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) :=
  match d.val with
  | .classDef _ x (.length _) ms => some (.ok (publication t s x.val ms))
  | .instanceDef _ _ _ arg _ =>
    if (Elaboration.sizeArg arg.val).isSome then some (.ok (Classes.Adapter.instanceNames d.span)) else none
  | _ => none

def projectAll (c : Header) (sp : Surface.Span) (w : World) (hr : w.rules = some r) :
    (is : List c.Index) → Check (Σ v, {_f : Extension w v // Selectors c inc.notes w is v})
  | [] =>
    let n := inc.note hr (.header c)
    .ok ⟨_, .note w n, .nil w hr⟩
  | i :: is =>
    if h : (w.lookup (c.key i)).isNone ∧ (w.familyAt (c.key i)).isNone then do
      let add := Extension.install w (c.batch i w) (by simp [hr])
      let f : Extension w (c.add i w hr inc.notes) := add.comp (.note (w.install (c.batch i w)) (inc.note hr (.method c i)))
      let ⟨v, tail, ht⟩ ← projectAll c sp _ (f.rules_eq.trans hr) is
      return ⟨v, f.comp tail, .cons w hr i (Option.isNone_iff_eq_none.mp h.1) (Option.isNone_iff_eq_none.mp h.2) ht⟩
    else reject sp "numeric class method already defined"

variable {w : World} (hr : w.rules = some r) (s : Scope) (d : Surface.Decl) (p : Publication)

def installClass (fuel : Nat) : Check (Elaboration.CheckedInstallation w s d p) :=
  (readClass t s fuel d).bind fun ⟨(pub, c), ok⟩ => do
  if fresh : pub = p ∧ ((headers (inc.readNotes hr)).lookup c.path).isNone then
    let ⟨v, f, effects⟩ ← projectAll inc c d.span w hr (c.active t)
    have decl := Declaration.cls w hr inc.notes (fresh.1 ▸ ok) (Option.isNone_iff_eq_none.mp fresh.2) effects
    return ⟨v, f, r, hr, .inl (inc.rules.2.2.1 _ _ _ _ _ decl)⟩
  else reject d.span "duplicate numeric class or conflicting publication"

def installInstance (go : Classes.Adapter.CheckChildren w s.visible) :
    Check (Elaboration.CheckedInstallation w s d p) :=
  (readInstance s (inc.readNotes hr) d).bind fun ⟨a, src⟩ =>
  let k := s.key (Classes.Adapter.factoryName d.span)
  if h : Classes.Adapter.instanceNames d.span = p ∧ (w.lookup k).isNone ∧
      ∀ i, TupleShape.clear (a.cls.atWidth a.width i) then
    let get := fun i => Classes.Adapter.checkChild go {} [] [] (a.bodies i) Fin.elim0 (a.cls.atWidth a.width i) none
    (Elaboration.gather get).bind fun fields => do
      let xs := fun i => (fields i).val.1
      let cs := fun i => (fields i).val.2
      have hf := Option.isNone_iff_eq_none.mp h.2.1
      let f := Extension.add w k _ (a.body w xs) hf
      let g := f.comp (.note (w.extend k _ (a.body w xs)) (inc.note hr (.factory a.cls.path a.width k)))
      have decl := Step.factory w hr inc.notes a xs cs src hf (fun i => ⟨h.2.2 i, (fields i).property.1⟩)
      return Elaboration.Installation.step g hr (List.ofFn cs) (inc.declarationStep _ _ _ _ _ _ (h.1 ▸ decl)) (by
        intro c hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact (fields i).property.2)
  else reject d.span "conflicting numeric instance or ambiguous method grouping"

variable {ps ls : List String} {ns : Namespace} {Γ : Core.Ctx ps.length ls.length}

def reference (path : Surface.Path) (ex : Source.Expected (Ty ps.length 0)) :
    Check (Synth w ns ps ls Γ (.ident path)) := do
  let u ← resolve w (inc.readNotes hr) ns path ex
  if h : ls.finIdxOf? path.root.val = none ∧ TupleShape.clear (u.type ps.length) then
    let ht := Expression.method (Γ := Γ) w hr inc.notes u h.1 h.2
    return ⟨_, Checked.adapt u.term hr (inc.rules.2.1 _ _ _ _ _ _ _ _ ht)⟩
  else reject path.root.span "shadowed numeric class method or ambiguous method grouping"

def expression : Elaboration.ExpressionHook w := fun ns _ go ls _ e hint => do
  let path ← Adapter.callee e.val
  guard (ls.finIdxOf? path.root.val).isNone
  let key ← (ns.resolve path.root.span (Elaboration.components path)).toOption
  guard ((methods (inc.readNotes hr)).lookup key.val).isSome
  return Adapter.application go (reference inc hr) e.val {result := hint.map (Ty.ofCore .param)}

def hooks (fuel := 512) : Elaboration.Hooks (some r) D where
  plan := plan
  installKeys _ h _ scope decl pub go :=
    match decl.val with
    | .classDef _ _ (.length _) _ => some (installClass inc h scope decl pub fuel)
    | .instanceDef _ _ path arg _ =>
      if (Elaboration.sizeArg arg.val).isSome ||
          (Classes.Adapter.classKey scope.visible (Elaboration.components path)).any
            (fun k => ((headers (inc.readNotes h)).lookup k).isSome)
      then some (installInstance inc h scope decl pub go) else none
    | _ => none
  expression _ h _ := expression inc h

def adapter (t : Surface.Target) (D : Core.TypeModel) : Elaboration.Adapter (rules t) D :=
  fun _ inc => hooks inc

end Silmaril.Logic.Lem.Numeric.Class
