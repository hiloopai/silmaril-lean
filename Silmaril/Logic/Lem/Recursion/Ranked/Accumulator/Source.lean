module

public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Check
public import Silmaril.Logic.Lem.Recursion.Signed.Source

/-! # Publication of an accumulator-first indexed function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
open Core
open Elaboration (Scope World DeclPremise Publication Check reject)

variable {v : Elaboration.Frame} {w : World} {s : Scope} {b : Source.Binding}

def Admitted (o : Signed.Plan v s b) (after : Elaboration.Frame) : Prop :=
  letI := v.types
  ∃ (e : Arms v.frag o.index o.base o.base) (r : ∀ δ, e.Rank v.runtime δ),
    Corresponds v.runtime e o.body ∧ after = Source.batch v o.names (table v.runtime e r)

def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  ∃ ts b, ∃ o : Signed.Plan v s b, d.val = .value (.recursive ts [b]) ∧
    Elaboration.selected t ts = true ∧ p = {values := [Source.name b]} ∧ cs = [o.premise] ∧ Admitted o after

def Declares (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) : Prop :=
  ∃ ts b, ∃ o : Signed.Origin w s b, d.val = .value (.recursive ts [b]) ∧
    Elaboration.selected t ts = true ∧ p = {values := [Source.name b]} ∧ Admitted o.toPlan after

def grouped : Surface.ExprNode → Surface.ExprNode
  | .paren ⟨_, p⟩ | .block ⟨_, p⟩ => grouped p
  | p => p
  termination_by structural p => p

/-- Only a dispatch hint. The typed checker must recover the local
recursive reference and both argument positions from the whole RHS. -/
def update? (b : Source.Binding) : Option Surface.Expr := do
  let .ite _ yes _ := b.body.val | none
  let .app lhs _ := grouped yes.val | none
  let .app fn update := grouped lhs.val | none
  let .ident ⟨x, []⟩ := grouped fn.val | none
  guard (x.val == Source.name b)
  return update

/-- An annotated index and the type of a prepended item can propose
a list accumulator. No evidence from this reduced scope is reused. -/
def elaborateWith (w : World) (s : Scope) (go : Elaboration.Recur w s.visible []) (b : Source.Binding) :
    Check (Signed.Origin w s b) := do
  let fn := Source.name b
  match spec : s.pending.lookup fn with
  | some _ => Signed.elaborateWith w s go b
  | none =>
    let span := b.body.span
    let .function _ [_, p] := b.head | reject span "expected an accumulator and an index"
    let some (x, some ty) := Elaboration.simple p | reject span "expected an annotated index"
    let i ← Elaboration.lowerTypeIn s.visible [] (4 * (ty.span.stop.offset - ty.span.start.offset + 1)) ty
    let some u := update? b | reject span "expected a recursive then branch"
    let .cons item _ := grouped u.val | reject span "cannot infer the recursive accumulator"
    let item ← go [x.val] (one i.val) item none
    let a := Ty.list item.1
    if ok : s.available fn ∧ (s.exports.values.lookup fn = none ∧ s.visible.values.lookup fn = none) ∧
        s.visible.constructorAt [fn] = none ∧ TupleShape.clear (Signed.type a i.val) then
      have noSelf : s.visible.values.lookup fn ≠ some (s.key fn) := fun h => by cases ok.2.1.2.symm.trans h
      Signed.checkBody w s go b a i.val (.inferred spec ok.1 ⟨ok.2.1.1, noSelf⟩ ok.2.2.1 ok.2.2.2)
    else reject span "ambiguous indexed function name or tuple shape"

/-- Retain the original typed body and its equation in the preceding world.
The certificate includes the quotient rank and correspondence of both arms. -/
def primitives (o : Signed.Origin w s b) (q : Checked w o.body) : Elaboration.Primitives w :=
  letI := w.types
  { o.batch (table w.runtime q.arms q.checked.ranks) with
    fixedBody? := some ⟨_, o.fixedBody⟩
    fixedLaw := by
      rintro _ ⟨⟩
      exact (solves_iff w.runtime q.arms q.checked.ranks q.corresponds _).mpr rfl }

theorem retained (o : Signed.Origin w s b) (q : Checked w o.body) :
    (primitives o q).fixedBody? = some ⟨o.ty, o.fixedBody⟩ := rfl

/-- Only the installation certificate changes. -/
theorem install_eq (o : Signed.Origin w s b) (q : Checked w o.body) :
    letI := w.types
    w.install (primitives o q) = w.install (o.batch (table w.runtime q.arms q.checked.ranks)) := rfl

def install {t rules ts} (w : World) (hr : w.rules = some rules) (s : Scope) (d : Surface.Decl)
    (p : Publication) (go : Elaboration.Recur w s.visible []) (b : Source.Binding)
    (src : d.val = .value (.recursive ts [b])) (sel : Elaboration.selected t ts = true)
    (pub : p = {values := [Source.name b]})
    (inc : ∀ v cs, Step t w.frame s d p v cs → rules.declarationStep w.frame s d p v cs) :
    Check (Elaboration.CheckedInstallation w s d p) :=
  (elaborateWith w s go b).bind fun o =>
    letI := w.types
    have on : w.rules.isSome := by simp [hr]
    match compile w on o.body with
    | none => reject b.body.span "cannot certify the accumulator-first quotient call"
    | some q =>
      let f := Elaboration.Extension.install w (primitives o q) on
      .ok (Elaboration.Installation.step f hr [o.premise]
        (inc _ _ ⟨ts, b, o.toPlan, src, sel, pub, rfl, q.arms, q.checked.ranks, q.corresponds, rfl⟩)
        (fun _ h => (List.mem_singleton.mp h).symm ▸ o.checked))

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator
