module

public import Silmaril.Logic.Lem.Recursion.Iteration.Source
import Silmaril.Logic.Lem.Recursion.Iteration.Thms

/-! # Check and publish a bounded iteration or an explicitly completed tail loop -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core
open Elaboration (Scope World Check reject requireType)
open Spine.Ordered.Qualified (Slot)
variable {w : World} {s : Scope} {b : Source.Binding} {ps : List String} {a : Ty ps.length} {k : Kind}

structure Checked (slot : Slot w.frame s b ps (k.type a)) where
  rows : Rows s b k
  arms : Arms w.frag slot.dict a k
  children : ∀ c ∈ rows.premises (v := w.frame) slot.name arms, c.Lowered (w := w)

def check (go : Elaboration.Recur w s.visible ps) : (k : Kind) →
    (slot : Slot w.frame s b ps (k.type a)) → Check (Checked slot)
  | .bounded, slot => do
    let some p := NatMatch.split w s b .repeat 3 | reject b.body.span "expected exhaustive zero and successor arms"
    let base := p.rhs (p.base ⟨0, by decide⟩)
    let more := p.rhs p.step
    let t := countdown a
    let z ← requireType base.span t (← Spine.bindParameters go 3 [slot.name, Source.name b]
      ((one t).push slot.dict) base (some t))
    let u ← requireType more.span t (← Spine.bindParameters go 3 [slot.name, Source.name b, p.pred]
      (((one .nat).push t).push slot.dict) more (some t))
    return ⟨.bounded p, .bounded z.term u.term, by
      simp [Rows.premises]
      rintro _ (rfl | rfl) <;> first | exact z.lowers | exact u.lowers⟩
  | .unbounded, slot =>
    match src : Elaboration.bindingRhs b with
    | some (fn, rhs) => do
      let t := iter a
      let u ← requireType rhs.span t (← Spine.bindParameters go 2 [slot.name, Source.name b]
        ((one t).push slot.dict) rhs (some t))
      return ⟨.unbounded rhs ⟨fn, src⟩, .unbounded u.term, by
        simp only [Rows.premises, List.mem_singleton]
        rintro _ rfl; exact u.lowers⟩
    | none => reject b.body.span "expected a curried tail loop"

structure Origin (w : World) (s : Scope) (b : Source.Binding) extends Plan w.frame s b where
  checked : ∀ c ∈ toPlan.premises, c.Lowered (w := w)

def Kind.state? {n} : Kind → Ty n → Option (Ty n)
  | .bounded, .arr .nat (.arr _ (.arr a _)) | .unbounded, .arr _ (.arr a _) => some a
  | _, _ => none

abbrev Log (w : World) := Elaboration.NoteMap Classes.Adapter.Note w.frame.Note

def elaborate (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (b : Source.Binding) (k : Kind) (m : Log w) :
    Check {o : Origin w s b // o.slot.map = m} := do
  let fn := Source.name b
  let span := b.body.span
  let some ⟨ps, t, slot, same⟩ := Spine.Ordered.Qualified.resolveSlot w s b m
    | reject span "expected one frozen iteration constraint"
  let some a := k.state? t | reject span "unsupported recursive state signature"
  if ht : t = k.type a then
    let slot' : Slot w.frame s b ps (k.type a) := ht ▸ slot
    match fresh : w.lookup (s.key fn) with
    | none =>
      let x ← check (go ps) k slot'
      return ⟨⟨⟨ps, k, a, slot', fresh, x.rows, x.arms⟩, x.children⟩, by cases ht; exact same⟩
    | some _ => reject span "expected a fresh recursive name"
  else reject span "expected an endomorphism of the state type"

theorem Kernel.implements {I : TypeModel} {F : Fragment} {n} {d a : Ty n}
    (p : Kernel F d a) (M : Model F) (δ : TyEnv n) (q : k.Supply) :
    p.Implements M δ k (fun dm => p.solution M δ dm k q) := by
  cases k
  · rfl
  · exact fun _ _ => ⟨Loop.completes _ _ _, fun _ h => Loop.complete_outside _ q (fun _ => (a.denote δ).point) h⟩

def Kernel.retain {n} {d a : Ty n} (key : Elaboration.Key) (p : Kernel w.frag d a) :
    (k : Kind) → Option (Elaboration.BoundedProgram w (Spine.decl (.arr d (k.type a))))
  | .bounded => some ⟨key, n, d, a, .fresh, p⟩
  | .unbounded => none

def Origin.primitives (o : Origin w s b) (p : Kernel w.frag o.slot.dict o.state) (q : o.kind.Supply) :
    Elaboration.Primitives w :=
  letI := w.types
  { frag := Spine.decl o.slot.type, symbolEq := Elaboration.Single.symbolEq _, names := o.names
    fresh := fun _ _ h => (o.named h).symm ▸ o.fresh
    unique := fun _ _ _ h k => (o.named h).trans (o.named k).symm
    iteration? := some ⟨o.kind, s.key (Source.name b), o.ps.length, o.slot.dict, o.state, .fresh, p⟩
    iterationLaw := by
      rintro _ ⟨rfl⟩
      exact ⟨by simp [Plan.names], fun δ => p.implements w.runtime δ q⟩
    reference := p.table w.runtime q, implementation := p.table w.runtime q, correct := rfl
    abstractModel := fun [_] => p.table w.model q }

def supply (q : Option ForallNat) : (k : Kind) → Option k.Supply
  | .bounded => some ()
  | .unbounded => q

def install {t r ts d pub} (w : World) (hr : w.rules = some r) (s : Scope)
    (go : ∀ ps, Elaboration.Recur w s.visible ps) (b : Source.Binding) (k : Kind) (m : Log w)
    (allNat : Option ForallNat) (src : d.val = .value (.recursive ts [b]))
    (sel : Elaboration.selected t ts = true) (hp : pub = Spine.Ordered.Qualified.publication s b)
    (inc : ∀ v cs, Step t w.frame s d pub v cs → r.declarationStep w.frame s d pub v cs) :
    Check (Elaboration.CheckedInstallation w s d pub) :=
  (elaborate w s go b k m).bind fun ⟨o, _⟩ => do
    let some ⟨p, ok⟩ := compile w o.arms | reject d.span "cannot certify the stopping test and tail call"
    let some q := supply allNat o.kind | reject d.span "unbounded tail iteration requires full predicates"
    let v := w.install (o.primitives p q)
    let ext := (Elaboration.Extension.install w (o.primitives p q) (by simp [hr])).comp (.note v o.slot.mark)
    return Elaboration.Installation.step ext hr o.premises
      (inc _ _ ⟨ts, b, o.toPlan, src, sel, hp, rfl, p, q, ok, rfl⟩) o.checked

end Silmaril.Logic.Lem.Recursion.Iteration
