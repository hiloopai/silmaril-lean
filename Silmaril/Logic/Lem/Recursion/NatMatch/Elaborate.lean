module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Source
public import Silmaril.Logic.Lem.Recursion.NatMatch.Check

/-! # Install a validated natural number match at its declared scheme -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core
open Elaboration (World Scope Check reject)

/-- Syntactic routing only. The split rechecks annotations in the actual namespace. -/
def handles (b : Source.Binding) : Bool :=
  match b.body.val with
  | .cases (some _) ((p, _) :: _) => (literal (.mk [] [] []) p).isSome
  | _ => false

def rows : (k : Kind) → (rs : List Row) →
    Option {p : (Fin k.offset → Row) × Row // rs = List.ofFn p.1 ++ [p.2]}
  | .repeat, [z, s] => some ⟨(fun _ => z, s), rfl⟩
  | .generate, [z, s] => some ⟨(fun _ => z, s), rfl⟩
  | .square, [z, o, s] => some ⟨(Fin.cases z (fun _ => o), s), rfl⟩
  | _, _ => none

def split (w : World) (s : Scope) (b : Source.Binding) (k : Kind) (count : Nat := k.arity) : Option (Split s b k count) := do
  match head : b.head, tree : b.body.val with
  | .function f args, .cases (some e) rs =>
    guard (!(w.rules.any fun r => r.reserved s.visible e.val))
    match scrut : parameter s.visible e.val with
    | some x =>
      guard (!(w.rules.any fun r => r.reserved s.visible (.ident ⟨x, []⟩)))
      let ⟨(base, step), eq⟩ ← rows k rs
      let (y, _) ← offset step.1
      let names := y :: args.filterMap Spine.binder
      if argsOk : args[k.index]?.bind Spine.binder = some x.val ∧ args.length = count ∧
          ∀ p ∈ args, (Spine.binder p).isSome then
        if fresh : (Source.name b :: names).Nodup ∧ ∀ n ∈ names, s.visible.constructorAt [n] = none then
          if pats : (∀ i, literal s.visible (base i).1 = some i.val) ∧ offset step.1 = some (y, k.offset) then
            return ⟨args, base, step, y, ⟨f, head⟩, ⟨e, x, eq ▸ tree, scrut, argsOk.1⟩,
              argsOk.2.1, argsOk.2.2, fresh.1, fresh.2, pats.1, pats.2⟩
          else none
        else none
      else none
    | _ => none
  | _, _ => none

def elaborateWith (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (b : Source.Binding) : Check (Origin w s b) := do
  let fn := Source.name b
  match spec : s.pending.lookup fn, fresh : w.lookup (s.key fn) with
  | some ⟨[a], t⟩, none =>
    let k := if t = Kind.repeat.type then Kind.repeat else if t = Kind.generate.type then .generate else .square
    if ok : t = k.type ∧ s.visible.values.lookup fn = some (s.key fn) then
      let some q := split w s b k | reject b.body.span "expected disjoint literal and offset arms on nat"
      let base ← Elaboration.gather fun i => do
        let u := q.rhs (q.base i)
        Elaboration.requireType (ps := [a]) u.span k.type (← go [a] [fn] (one k.type) u (some k.type))
      let u := q.rhs q.step
      let step ← Elaboration.requireType (ps := [a]) u.span k.type
        (← go [a] [fn, q.pred] ((one .nat).push k.type) u (some k.type))
      let plan : Plan w.frame s b := ⟨k, a, ok.1 ▸ spec, fresh, ok.2, q, ⟨fun i => (base i).term, step.term⟩⟩
      return ⟨plan, by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact (base i).lowers
        · exact (List.mem_singleton.mp h).symm ▸ step.lowers⟩
    else reject b.body.span "unsupported recursive nat signature"
  | _, _ => reject b.body.span "expected a fresh polymorphic recursive function"

variable {w : World} {s : Scope} {b : Source.Binding}

def Origin.batch (o : Origin w s b) (q : Program w.frag o.kind) : Elaboration.Primitives w :=
  letI := w.types
  { frag := Spine.decl o.kind.type, symbolEq := Elaboration.Single.symbolEq _, names := o.names
    fresh := fun _ _ h => (o.named h).symm ▸ o.fresh
    unique := fun _ _ _ h k => (o.named h).trans (o.named k).symm
    reference := q.table w.runtime, implementation := q.table w.runtime, correct := rfl
    abstractModel := fun [_] => q.table w.model }

def Origin.natProgram (o : Origin w s b) (q : Program w.frag o.kind) :
    Elaboration.NatProgram w (Spine.decl o.kind.type) o.kind :=
  ⟨s.key (Source.name b), .fresh, q⟩

def Origin.primitives (o : Origin w s b) (q : Program w.frag o.kind) : Elaboration.Primitives w :=
  { o.batch q with
    natProgram? := some ⟨_, o.natProgram q⟩
    natLaw := by
      rintro _ ⟨⟩
      exact ⟨ite_eq_left rfl, fun _ => rfl⟩ }

theorem Origin.retained (o : Origin w s b) (q : Program w.frag o.kind) :
    (o.primitives q).natProgram? = some ⟨_,o.natProgram q⟩ := rfl

theorem Origin.install_eq (o : Origin w s b) (q : Program w.frag o.kind) :
    w.install (o.primitives q) = w.install (o.batch q) := rfl

def install {t rules ts} (w : World) (hr : w.rules = some rules) (s : Scope) (d : Surface.Decl)
    (p : Elaboration.Publication) (go : ∀ ps, Elaboration.Recur w s.visible ps) (b : Source.Binding)
    (src : d.val = .value (.recursive ts [b])) (sel : Elaboration.selected t ts = true)
    (pub : p = {values := [Source.name b]})
    (inc : ∀ v cs, Step t w.frame s d p v cs → rules.declarationStep w.frame s d p v cs) :
    Check (Elaboration.CheckedInstallation w s d p) :=
  (elaborateWith w s go b).bind fun o =>
    have on : w.rules.isSome := by simp [hr]
    match compile w on o.arms with
    | none => reject b.body.span "cannot certify the recursive nat arms or their operators"
    | some ⟨q, ok⟩ =>
      let f := Elaboration.Extension.install w (o.primitives q) on
      .ok (Elaboration.Installation.step f hr o.premises
        (inc _ _ ⟨ts, b, o.toPlan, src, sel, pub, rfl, q, ok, rfl⟩) o.checked)

end Silmaril.Logic.Lem.Recursion.NatMatch
