module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Call

/-! # Composing the numeric and class file adapters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Elaboration (World Rules Component Publication Installation Hooks Check reject selected bindingRhs)
open Core (TypeModel)

variable {w : World} {r : Rules} {t : Surface.Target} {D T : TypeModel}

def site (cls : Component (Classes.Adapter.rules t) r D) (mix : Component (rules t T) r D)
    (hr : w.rules = some r) : Site w := ⟨r, hr, cls.notes, mix.notes⟩

def install (i : Site w) (inc : (rules t T).Included i.policy)
    (ops : Operations T w i.policy) (s : Elaboration.Scope) (d : Surface.Decl) (p : Publication) :
    Option (Check (Installation w s d p)) :=
  let fuel := 4 * d.span.stop.offset + 1
  match node : d.val with
  | .spec x ascii ty =>
    if hm : mixed ty then some <| (signature s.visible (i.lookup s.visible) fuel ty).bind fun ⟨q, hq⟩ => do
      if eq : p = names x.val ascii q then
        let n := w.noteOf i.enabled (i.numeric.put (s.key x.val, q))
        have h : Declaration t T w.frame s d.val p (w.prepend n).frame := by
          rw [node, eq]
          exact .spec w i hm hq
        return ⟨_, .note w n, i.policy, i.enabled, inc.2.2.1 _ _ _ _ _ h⟩
      else reject d.span "qualified numeric specification changed since planning"
    else none
  | .value (.plain ts binding) =>
    match shape : bindingRhs binding with
    | none => none
    | some (x, rhs) =>
      if handles s x.val rhs fuel then some <| do
        let key := s.key x.val
        if ok : selected t ts = true ∧ p = {families := [x.val]} ∧
            s.visible.constructorAt [x.val] = none ∧ w.lookup key = none ∧ w.familyAt key = none then
          (checkBody i s x.val rhs fuel).bind fun b => do
            let hd := ops.types
            let data := w.dataIncludes i.enabled hd
            let symbols := batch hd data ops.vec b.sig.lower.scheme b.term key
            let v := w.install symbols
            have realizes : Defines T i s x.val rhs v.frame :=
              ⟨ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2, b, hd, hd,
                realizes_batch hd data ops.vec _ _ key ok.2.2.2.2⟩
            have h : Declaration t T w.frame s d.val p v.frame := by
              rw [node, ok.2.1]
              exact .binding w i ok.1 shape realizes
            return ⟨_, .install w symbols (by simp [i.enabled]), i.policy, i.enabled, inc.2.2.1 _ _ _ _ _ h⟩
        else reject d.span "conflicting qualified numeric binding"
      else none
  | _ => none

/-- Place before both adapters. All three projections must belong to
the same carrier interpretation and policy. -/
def hooks (num : Component (Adapter.rules t T) r D)
    (cls : Component (Classes.Adapter.rules t) r D) (mix : Component (rules t T) r D)
    (hd : D = Vector.types T) (fuel := 512) : Hooks (some r) D where
  plan := plan
  install _ hr h s d p _ :=
    install (site cls mix hr) mix.rules (operations (hd ▸ num) hr (h.trans hd)) s d p
  expression _ hr _ := expression (site cls mix hr) mix.rules fuel
  expressionKeys _ hr _ := expressionKeys (site cls mix hr) mix.rules fuel

/-- Extend an existing adapter, preserving its component order. -/
def extend (a : Elaboration.Adapter r D) (num : Component (Adapter.rules t T) r D)
    (cls : Component (Classes.Adapter.rules t) r D) (hd : D = Vector.types T) :
    Elaboration.Adapter (r.union (rules t T) num.rules.1.symm) D := fun _ i =>
  have ht : r.target = (rules t T).target := num.rules.1.symm
  let lhs := (Component.left ht).trans i
  let rhs := (Component.right ht).trans i
  (hooks (num.trans lhs) (cls.trans lhs) rhs hd).orElse (a _ lhs)

def combined (t : Surface.Target) (T : TypeModel) : Rules :=
  ((Adapter.rules t T).union (Classes.Adapter.rules t) rfl).union (rules t T) rfl

def adapter (t : Surface.Target) (T : TypeModel) : Elaboration.Adapter (combined t T) (Vector.types T) :=
  let a := (Adapter.adapter t T).combine (Classes.Adapter.adapter t (Vector.types T)) rfl
  have ht : (Adapter.rules t T).target = (Classes.Adapter.rules t).target := rfl
  extend a (.left ht) (.right ht) rfl

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
