module

public import Silmaril.Logic.Lem.Numeric.Class.Adapter
public import Silmaril.Logic.Lem.Numeric.Adapter.Defs

/-! # Publishing and calling length-qualified families in the common linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Elaboration (World Namespace Scope Rules Component Check reject Installation Publication Checked Synth)
variable {r : Rules} {w : World} {t : Surface.Target} {T D : Core.TypeModel}
  (inc : Component (Class.rules t) r D) (hr : w.rules = some r)

def install (ops : Adapter.Operations T w r) (s : Scope) (d : Surface.Decl) (pub : Publication)
    (nums : Adapter.Numerals w.frame s.visible) (atSite : Option (Adapter.Constrained.Site w) := none) :
    Option (Check {i : Installation w s d pub //
      Declaration t w.frame s d pub i.world.frame}) :=
  let fuel := 4 * d.span.stop.offset + 1
  let notes := inc.readNotes hr
  match node : d.val with
  | .spec x ascii ty =>
    if requested ty then some <| (read s.visible (lookup s.visible notes atSite) fuel ty).bind fun ⟨q, src⟩ => do
      if eq : q.pending x.val ascii = pub then
        let n := inc.note hr (.pending (s.key x.val) q)
        have h := Declaration.spec (t := t) w hr inc.notes node src
        return ⟨⟨_, .note w n, r, hr, inc.rules.2.2.1 _ _ _ _ _ (eq ▸ h)⟩, eq ▸ h⟩
      else reject d.span "length class specification changed since planning"
    else none
  | .value (.plain ts b) =>
    match form : Elaboration.bindingRhs b with
    | none => none
    | some (x, rhs) =>
      if handles s x.val rhs then some <| do
        let k := s.key x.val
        if ok : Elaboration.selected t ts ∧ names s x.val = pub ∧ s.visible.constructorAt [x.val] = none ∧
            w.lookup k = none ∧ w.familyAt k = none then
          (checkBody w notes s x.val rhs fuel nums atSite).bind fun a => do
            let hd := ops.types
            let data := w.dataIncludes hr hd
            let symbols := Adapter.batch hd data ops.vec a.sig.lower.scheme a.term k
            let n := inc.note hr (.signature k a.sig)
            let f := (Elaboration.Extension.install w symbols (by simp [hr])).comp (.note (w.install symbols) n)
            have decl : Declaration t w.frame s d pub ((w.install symbols).prepend n).frame := by
              obtain ⟨i, hi⟩ := Adapter.realizes_batch hd data ops.vec a.sig.lower.scheme a.term k ok.2.2.2.2
              exact ok.2.1 ▸ .family w hr inc.notes a hd hd i node ok.1 form ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 hi
            return ⟨⟨_, f, r, hr, inc.rules.2.2.1 _ _ _ _ _ decl⟩, decl⟩
        else reject d.span "conflicting length class family definition"
      else none
  | _ => none

def reference (atSite : Option (Adapter.Constrained.Site w)) {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}
    (p : Surface.Path) (ex : Source.Expected (Ty ps.length 0)) : Check (Synth w ns ps ls Γ (.ident p)) := do
  let u ← closed w (inc.readNotes hr) ns p Γ ex atSite
  if h : ls.finIdxOf? p.root.val = none then
    have valid := Expression.family (ps := ps) w hr inc.notes u h
    return ⟨u.type, Checked.adapt u.term hr (inc.rules.2.1 _ _ _ _ _ _ _ _ valid)⟩
  else reject p.root.span "shadowed length class family"

def expression (atSite : Option (Adapter.Constrained.Site w) := none) : Elaboration.ExpressionHook w := fun ns _ go ls _ e hint => do
  let path ← Adapter.callee e.val
  guard (ls.finIdxOf? path.root.val).isNone
  let key ← (ns.resolve path.root.span (Elaboration.components path)).toOption
  guard ((signatures (inc.readNotes hr)).lookup key.val).isSome
  return Adapter.application go (reference inc hr atSite) e.val {result := hint.map (Ty.ofCore .param)}

def hooks (num : Component (Adapter.rules t T) r D) (hd : D = Vector.types T)
    (numbers : (w : World) → w.rules = some r → w.types = D → (ns : Namespace) →
      ((ps : List String) → Elaboration.Recur w ns ps) → Adapter.Numerals w.frame ns :=
        fun _ _ _ _ _ => .absent)
    (classes : ∀ w : World, w.rules = some r → Option (Adapter.Constrained.Site w) := fun _ _ => none) :
    Elaboration.Hooks (some r) D where
  plan := plan
  install w hr ht s d p go :=
    let owner : Component (Adapter.rules t T) r (Vector.types T) := {num with primitives := hd ▸ num.primitives}
    let ops := Adapter.operations owner hr (ht.trans hd)
    (install inc hr ops s d p (numbers w hr ht s.visible go) (classes w hr)).map (·.map Subtype.val)
  expression w hr _ := expression inc hr (classes w hr)

end Silmaril.Logic.Lem.Numeric.Class.Qualified
