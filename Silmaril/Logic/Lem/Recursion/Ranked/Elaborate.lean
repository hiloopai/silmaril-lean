module

public import Silmaril.Logic.Lem.Recursion.Ranked.Check
public import Silmaril.Logic.Lem.Recursion.Ranked.Source
public import Silmaril.Logic.Lem.Recursion.Source.Symbols

/-! # Check the original expressions before ranking and installing a tail call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core Indreln.Binders
open Elaboration (Check World Scope reject)

def split (s : Scope) (b : Source.Binding) : Option (Split s b) := do
  match head : b.head, tree : b.body.val with
  | .function f [p, q], .ite test base no =>
    match hp : Elaboration.simple p, hq : Elaboration.simple q, top : no.val with
    | some (x, none), some (y, none), .app h update =>
      match app : h.val with
      | .app fn key =>
        match id : fn.val with
        | .ident ⟨ref, []⟩ =>
          if valid : ref.val = Source.name b ∧ b.annotation = none ∧
              [Source.name b, x.val, y.val].Nodup ∧
              s.visible.constructorAt [x.val] = none ∧ s.visible.constructorAt [y.val] = none then
            return ⟨x, y, test, base, key, update, ⟨f, p, q, head, hp, hq⟩, valid.2.2.1, valid.2.2.2,
              ⟨no, h, fn, ref, tree, top, app, id, valid.1⟩, valid.2.1⟩
          else none
        | _ => none
      | _ => none
    | _, _, _ => none
  | _, _ => none

def elaborateWith (w : World) (s : Scope) (go : Elaboration.Recur w s.visible []) (b : Source.Binding) :
    Check (Origin w s b) := do
  let fn := Source.name b
  let some q := split s b | reject b.body.span "expected two parameters and a saturated recursive else arm"
  match spec : s.pending.lookup fn, fresh : w.lookup (s.key fn) with
  | some ⟨[], .arr input (.arr acc out)⟩, none =>
    if vis : s.visible.values.lookup fn = some (s.key fn) then
      let run := fun (u : Surface.Expr) (ty : Ty 0) =>
        (go [q.y.val, q.x.val] (params input acc) u (some ty)).bind (Elaboration.requireType (ps := []) u.span ty)
      let test ← run q.test .bool
      let base ← run q.base out
      let key ← run q.key input
      let update ← run q.update acc
      let shift := Directives.Inline.shift (one input) acc
      let some ⟨p, hp⟩ := narrow shift test.term | reject q.test.span "guard depends on accumulator"
      let some ⟨k, hk⟩ := narrow shift key.term | reject q.key.span "ranked input depends on accumulator"
      let plan : Plan w.frame s b := ⟨input, acc, out, spec, fresh, vis, q, ⟨p, base.term, k, update.term⟩⟩
      return ⟨plan, by
        erw [Plan.premises, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
        exact ⟨hp.symm ▸ test.lowers, base.lowers, hk.symm ▸ key.lowers, update.lowers⟩⟩
    else reject b.body.span "conflicting recursive name"
  | _, _ => reject b.body.span "expected a fresh monomorphic curried recursive function"

variable {w : World} {s : Scope} {b : Source.Binding}

namespace Origin
variable (o : Origin w s b)

abbrev Ranks :=
  letI := w.types
  ∀ δ, o.arms.Rank w.runtime δ

variable (r : o.Ranks)

/-- Only the designated model carries this rank. Changed interpretations
must establish their own totality, or satisfy the recursive contract.
The unvalidated generic model uses the distinguished point. -/
def primitives : Elaboration.Primitives w :=
  letI := w.types
  let N := (o.arms.expand w.runtime r).reduct Hom.right
  { frag := o.signature.fragment, names := o.names
    symbolEq := o.signature.symbolEq
    fresh := fun _ _ h => (o.named h).symm ▸ o.fresh
    unique := fun _ _ _ h k => (o.named h).trans (o.named k).symm
    reference := N, implementation := N, correct := rfl
    abstractModel := fun [_] ty _ δ => (ty.body.denote δ).point }

theorem admitted : Admitted o.toPlan (w.install (o.primitives r)).frame :=
  letI := w.types
  ⟨o.arms.total w.runtime r, congrArg o.output
    (o.arms.group.extendWF_eq w.runtime (fun δ => (r δ).order) (fun δ => (r δ).checked) _)⟩

/-- If the entire guard is certified, compute with decidable equality
of the natural rank. In both cases the batch equals the reference batch. -/
def checkedPrimitives (q : Checked o.arms) : {u : Elaboration.Primitives w // u = o.primitives q.ranks} :=
  letI := w.types
  let u := o.primitives q.ranks
  match q.zero? with
  | none => ⟨u, rfl⟩
  | some ⟨ok⟩ =>
    let v := Arms.zeroTable q.ranks ok
    have eq : v = u.implementation := Arms.zeroTable_eq q.ranks ok
    ⟨{u with implementation := v, correct := eq.trans u.correct}, by
      generalize hv : v = t at eq ⊢
      cases eq; rfl⟩

end Origin

def install {t rules ts} (w : World) (hr : w.rules = some rules) (s : Scope) (d : Surface.Decl)
    (p : Elaboration.Publication) (go : Elaboration.Recur w s.visible []) (b : Source.Binding)
    (src : d.val = .value (.recursive ts [b])) (sel : Elaboration.selected t ts = true)
    (pub : p = {values := [Source.name b]})
    (inc : ∀ v cs, Step t w.frame s d p v cs → rules.declarationStep w.frame s d p v cs) :
    Check (Elaboration.CheckedInstallation w s d p) :=
  (elaborateWith w s go b).bind fun o =>
    have on : w.rules.isSome := by simp [hr]
    match compile o.arms on with
    | none => reject b.body.span "cannot certify decreasing division in this interpretation"
    | some q =>
      let batch := o.checkedPrimitives q
      let f := Elaboration.Extension.install w batch.val on
      have admitted : Admitted o.toPlan (w.install batch.val).frame := by
        rw [batch.property]; exact o.admitted q.ranks
      .ok (Elaboration.Installation.step f hr o.premises (inc _ _ (by
        unfold Step; rw [src]; exact ⟨b, o.toPlan, rfl, sel, pub, rfl, admitted⟩)) o.checked)

end Silmaril.Logic.Lem.Recursion.Ranked
