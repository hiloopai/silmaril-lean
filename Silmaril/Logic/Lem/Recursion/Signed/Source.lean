module

public import Silmaril.Logic.Lem.Recursion.Signed.Check
public import Silmaril.Logic.Lem.Recursion.Source.Batch
public import Silmaril.Logic.Lem.Recursion.Spine.Source
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Link the entire annotated signed power body under a local recursive name -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Core
open Elaboration (Scope World DeclPremise Publication Check reject)

structure Plan (v : Elaboration.Frame) (s : Scope) (b : Source.Binding) where
  base : Ty 0
  index : Ty 0
  specification : Spine.Specification s (Source.name b) ⟨[], type base index⟩
  fresh : v.lookup (s.key (Source.name b)) = none
  rhs : Surface.Expr
  original : ∃ x, Elaboration.bindingRhs b = some (x, rhs) ∧ x.val = Source.name b
  body : Body v.frag base index

variable {v : Elaboration.Frame} {w : World} {s : Scope} {b : Source.Binding}

namespace Plan
variable (o : Plan v s b)

abbrev ty := type o.base o.index

def premise : DeclPremise v.frag :=
  ⟨s.visible, [], [Source.name b], one o.ty, o.rhs.val, o.ty, o.body⟩

def names (key : Elaboration.Key) : Option (Elaboration.Entry (Spine.decl o.ty)) :=
  if key = s.key (Source.name b) then some ⟨_, .fresh⟩ else none

theorem named {x u} (h : o.names x = some u) : x = s.key (Source.name b) := by
  unfold names at h; split at h <;> simp_all

def Admitted (after : Elaboration.Frame) : Prop :=
  letI := v.types
  ∃ (h : @V v.types o.index = Int) (q : Program v.frag o.base),
    q.Validates v.runtime h o.body ∧ after = Source.batch v o.names (q.table v.runtime h)

end Plan

structure Origin (w : World) (s : Scope) (b : Source.Binding) extends Plan w.frame s b where
  checked : DeclPremise.Lowered (w := w) toPlan.premise

def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  ∃ (ts : Surface.Targets) (b : Source.Binding) (o : Plan v s b),
    d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ cs = [o.premise] ∧ o.Admitted after

def Declares (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) : Prop :=
  ∃ (ts : Surface.Targets) (b : Source.Binding) (o : Origin w s b),
    d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ o.Admitted after

/-- Check the same indexed function shape for signed and quotient
recursion. A proposed signature has no authority to lower the RHS. -/
def checkBody (w : World) (s : Scope) (go : Elaboration.Recur w s.visible []) (b : Source.Binding)
    (a i : Ty 0) (spec : Spine.Specification s (Source.name b) ⟨[], type a i⟩) :
    Check (Origin w s b) := do
  let fn := Source.name b
  match fresh : w.lookup (s.key fn), src : Elaboration.bindingRhs b with
  | none, some (x, rhs) =>
    if ok : x.val = fn then
      let t := type a i
      let u ← Elaboration.requireType (ps := []) rhs.span t (← go [fn] (one t) rhs (some t))
      return ⟨⟨a, i, spec, fresh, rhs, ⟨x, src, ok⟩, u.term⟩, u.lowers⟩
    else reject b.body.span "conflicting recursive name"
  | _, _ => reject b.body.span "expected a fresh recursive binding"

def elaborateWith (w : World) (s : Scope) (go : Elaboration.Recur w s.visible []) (b : Source.Binding) :
    Check (Origin w s b) := do
  let fn := Source.name b
  match spec : s.pending.lookup fn with
  | some ⟨[], .arr a (.arr i c)⟩ =>
    if ok : c = a ∧ s.visible.values.lookup fn = some (s.key fn) then
      checkBody w s go b a i (.signed (by rw [ok.1] at spec; exact spec) ok.2)
    else reject b.body.span "invalid indexed recursion signature or name"
  | _ => reject b.body.span "expected a monomorphic indexed function"

def Origin.batch (o : Origin w s b) (table : @Model w.types (Spine.decl o.ty)) : Elaboration.Primitives w :=
  { frag := Spine.decl o.ty, symbolEq := Elaboration.Single.symbolEq _, names := o.names
    fresh := fun _ _ h => (o.named h).symm ▸ o.fresh
    unique := fun _ _ _ h k => (o.named h).trans (o.named k).symm
    reference := table, implementation := table, correct := rfl
    abstractModel := fun [_] ty _ δ => (ty.body.denote δ).point }

/-- Keep the pre-install body for clients that recheck the selected operations. -/
def Origin.fixedBody (o : Origin w s b) (q : Checked w o.body) :
    letI := w.types
    Elaboration.FixedBody w (q.program.table w.runtime q.carrier) o.ty :=
  letI := w.types
  ⟨.fresh, o.body, (Program.solves_iff q.validates _).mpr rfl⟩

def Origin.primitives (o : Origin w s b) (q : Checked w o.body) : Elaboration.Primitives w :=
  letI := w.types
  { o.batch (q.program.table w.runtime q.carrier) with fixedBody? := some ⟨_,o.fixedBody q⟩ }

theorem Origin.retained (o : Origin w s b) (q : Checked w o.body) :
    (o.primitives q).fixedBody? = some ⟨o.ty,o.fixedBody q⟩ := rfl

/-- The witness is metadata on the installation. The resulting world
and implementation are exactly the original ones. -/
theorem Origin.install_eq (o : Origin w s b) (q : Checked w o.body) :
    letI := w.types
    w.install (o.primitives q) = w.install (o.batch (q.program.table w.runtime q.carrier)) := rfl

def install {t rules ts} (w : World) (hr : w.rules = some rules) (s : Scope) (d : Surface.Decl)
    (p : Publication) (go : Elaboration.Recur w s.visible []) (b : Source.Binding)
    (src : d.val = .value (.recursive ts [b])) (sel : Elaboration.selected t ts = true)
    (pub : p = {values := [Source.name b]})
    (inc : ∀ v cs, Step t w.frame s d p v cs → rules.declarationStep w.frame s d p v cs) :
    Check (Elaboration.CheckedInstallation w s d p) :=
  (elaborateWith w s go b).bind fun o =>
    have on : w.rules.isSome := by simp [hr]
    match compile w on o.body with
    | none => reject b.body.span "cannot certify both signed recursive calls and descent towards zero"
    | some q =>
      let f := Elaboration.Extension.install w (o.primitives q) on
      .ok (Elaboration.Installation.step f hr [o.premise]
        (inc _ _ ⟨ts, b, o.toPlan, src, sel, pub, rfl, q.carrier, q.program, q.validates, rfl⟩)
        (fun _ h => (List.mem_singleton.mp h).symm ▸ o.checked))

end Silmaril.Logic.Lem.Recursion.Signed
