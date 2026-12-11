module

public import Silmaril.Logic.Lem.Recursion.Clauses.Check
public import Silmaril.Logic.Lem.Recursion.Clauses.Thms
public import Silmaril.Logic.Lem.Pattern.Partial.Standard

/-! # Opt-in recursive clause elaboration in the common file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses
open Core Elaboration
open Source (Binding name)

variable {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}
  (inc : Component (rules t) r D) {w : World} (hr : w.rules = some r)
  {s : Scope} {d : Surface.Decl} {pub : Publication} {ts : Surface.Targets}

def single (go : Recur w s.visible []) (u : Binding) (g : Ty 0)
    (src : d.val = .value (.recursive ts [u])) (sel : selected t ts)
    (out : pub = publication [u]) : Check (CheckedInstallation w s d pub) := do
  let some ⟨e, he⟩ := (rhs u).attach | reject d.span "expected a function clause"
  if ok : Fresh w.frame s (name u) ∧ TupleShape.clear g then
    (close? go [name u] (one g) e g).bind fun ⟨body, h⟩ => do
      let f := Extension.add w _ ⟨0, g⟩ body ok.1.2.2.2.1
      let cs := [independent s [name u] (one g) e body]
      have law : (rules t).declarationStep w.frame s d pub (w.extend _ ⟨0, g⟩ body).frame cs := by
        change Step t _ _ d.val pub _ _
        rw [src, out]
        exact Step.single (v := w.frame) body sel he ok.1 ok.2
      return Installation.step f hr cs (inc.declarationStep _ _ _ _ _ _ law)
        (fun _ hc => List.mem_singleton.mp hc ▸ h)
  else reject d.span "expected a fresh, unambiguous function scheme"

def checkRows (go : Recur w s.visible []) (m : Rows s) (a b g : Ty 0) :
    Check {e : Group w.frag a b g // ∀ c ∈ m.premises e, DeclPremise.Lowered (w := w) c} := do
  let ctx := (one (fn a b)).push g
  let ⟨h, hh⟩ ← close? go m.locals ctx m.expr g
  let base := annotate m.zero.annotation m.zero.body
  let step := annotate m.more.annotation m.more.body
  let z ← requireType (ps := []) base.span b (← go m.locals ctx base (some b))
  let c ← requireType (ps := []) step.span b (← go (m.locals ++ [m.xs, m.x])
    (((Spine.stepCtx a).push (fn a b)).push g) step (some b))
  return ⟨⟨h, z.term, c.term⟩, m.position.every m.consFirst z.lowers hh c.lowers⟩

def group (go : Recur w s.visible []) (m : Rows s) (a b g : Ty 0)
    (src : d.val = .value (.recursive ts m.bindings)) (sel : selected t ts)
    (out : pub = publication m.bindings) : Check (CheckedInstallation w s d pub) := do
  let x := name m.zero
  let y := name m.other
  if ok : Fresh w.frame s x ∧ Fresh w.frame s y ∧ TupleShape.clear (fn a b) ∧ TupleShape.clear g then
    (checkRows go m a b g).bind fun ⟨e, checked⟩ => do
      let some q := Spine.compile e.arms | reject m.more.body.span "cannot certify recursion on the list tail"
      let u := q.body w.data w.lists
      let v := w.extend (s.key x) ⟨0, fn a b⟩ u
      let f := Extension.add w (s.key x) ⟨0, fn a b⟩ u ok.1.2.2.2.1
      if fresh : v.lookup (s.key y) = none then
        let j := Extension.add v (s.key y) ⟨0, g⟩ (e.peer.map Hom.left) fresh
        have law : (rules t).declarationStep w.frame s d pub (m.output w.frame e u) (m.premises e) := by
          change Step t _ _ d.val pub _ _
          rw [src, out]
          exact Step.group (v := w.frame) m e u sel ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 ⟨q⟩ (e.implements q _ _)
        return Installation.step (f.comp j) hr (m.premises e) (inc.declarationStep _ _ _ _ _ _ law) checked
      else reject d.span "conflicting names in recursive group"
  else reject d.span "expected two fresh, unambiguous function schemes"

variable (p : Standard.Prepared t)

/-- Delegate publication to the standard planner. Overloads and
parameter patterns use the active child checker. This component adds
no expression rules, constants, dictionary instances or miss policy. -/
def hooks (std : Component p.rules r p.types) (part : Component (rules t) r p.types) :
    Hooks (some r) p.types where
  installStep w hr hd s d pub go := match src : d.val with
    | .value (.recursive ts bs) => do
      if ok : selected t ts ∧ pub = publication bs then
        unless pub.values.all (fun x => s.available x && (s.visible.values.lookup x).isNone) do none
        if pub.values.any (fun x => r.reserved s.visible (.ident ⟨⟨d.span, x⟩, []⟩)) then none
        let infer := fun () =>
          let (lib, ev) := p.patternImports std w hr hd
          propose (w := w) (p.patterns.resolver ev lib s.visible []) s.visible bs
        match rows : bs with
        | [u] =>
          -- Leave recursive matches and guard chains with their existing adapters.
          if u.body.val matches .cases .. | .ite .. then none
          let some g := (infer ()).bind (·.lookup (name u)) | none
          return single part hr (go []) u g (by rw [← rows]; exact src) ok.1 (by rw [← rows]; exact ok.2)
        | _ =>
          let some ⟨m, he⟩ := rows? s bs | none
          let some tys := infer () | none
          let some (.arr (.list a) b) := tys.lookup (name m.zero) | none
          let some g := tys.lookup (name m.other) | none
          return group part hr (go []) m a b g (by rw [he]; exact src) ok.1 (by rw [he]; exact ok.2)
      else none
    | _ => none

def extend (std : Component p.rules r p.types) (base : Adapter r p.types) :
    Adapter ((rules t).union r std.rules.1) p.types := fun _ i =>
  let first := (Component.left (a := rules t) std.rules.1).trans i
  let rest := (Component.right (a := rules t) std.rules.1).trans i
  (hooks p (std.trans rest) first).orElse (base _ rest)

def adapter : Adapter ((rules t).union p.rules rfl) p.types :=
  extend p (.refl _) p.adapter

end Silmaril.Logic.Lem.Recursion.Clauses
