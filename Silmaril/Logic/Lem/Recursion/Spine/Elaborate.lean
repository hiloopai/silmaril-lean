module

public import Silmaril.Logic.Lem.Recursion.Spine.Local
public import Silmaril.Logic.Lem.Recursion.Spine.Infer

/-! # Checking curried list matches and their typed recursive references -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core
open Elaboration (Check reject Scope World)

def focus? {n : Nat} : (t : Ty n) → Nat → Option (Σ a, Focus a t)
  | .arr (.list a) r, 0 => some ⟨a, .here r⟩
  | .arr b r, i + 1 => do
    let ⟨a, p⟩ ← focus? r i
    return ⟨a, .next b p⟩
  | _, _ => none

def consArms (ns : Elaboration.Namespace) (live : List String) (tl : String) :
    (rows : List (Surface.Pattern × Surface.Expr)) →
      Check {xs : List (ConsArm ns live tl) // xs.map ConsArm.row = rows}
  | [] => .ok ⟨[], rfl⟩
  | row :: rest => do
    match cons : rowPattern row.1.val with
    | .cons h t =>
      match tail : Elaboration.simple t with
      | some (ys, none) =>
        if ok : ys.val = tl ∧ (Lem.Pattern.Linker.names ns h ++ tl :: live).Nodup then
          let arm : ConsArm ns live tl := ⟨row, h, ⟨t, ys, cons, tail, ok.1⟩, ok.2⟩
          let ⟨arms, eq⟩ ← consArms ns live tl rest
          return ⟨arm :: arms, congrArg (List.cons row) eq⟩
        else reject row.1.span "expected distinct binders and a common tail name"
      | _ => reject t.span "expected a tail variable"
    | _ => reject row.1.span "expected a cons row"

/-- Separate only the empty-list row. The subsequent cons check rejects
a second nil or a catch-all at any position. -/
structure NilRow (rows : List Row) where
  before : List Row
  arm : Row
  after : List Row
  empty : rowPattern arm.1.val = .list []
  order : rows = before ++ arm :: after

def takeNil? : (rows : List Row) → Option (NilRow rows)
  | [] => none
  | r :: rs =>
    match h : rowPattern r.1.val with
    | .list [] => some ⟨[], r, rs, h, rfl⟩
    | _ => do
      let n ← takeNil? rs
      return ⟨r :: n.before, n.arm, n.after, n.empty, congrArg (List.cons r) n.order⟩

def split (w : World) (s : Scope) (b : Source.Binding) (sig : Elaboration.Signature) :
    Check (Σ a, Σ p : Focus a sig.result, Split s.visible b p.index) := do
  let span := b.body.span
  match fn : b.head, tree : b.body.val with
  | .function n args, .cases (some e) terms =>
    if w.rules.any (fun r => r.reserved s.visible e.val) then
      reject e.span "reserved expression in recursive match"
    match var : e.val with
    | .ident ⟨x, []⟩ =>
      let some ⟨pre, (z, base), post, nil, order⟩ := takeNil? terms
        | reject span "expected an exhaustive outer list match"
      match cs : pre ++ post with
      | [] => reject span "expected an exhaustive outer list match"
      | row :: rest =>
        let .cons h t := rowPattern row.1.val | reject row.1.span "expected a cons row"
        let some ⟨a, p⟩ := focus? sig.result ((args.map binder).idxOf (some x.val))
          | reject e.span "expected a match on a list parameter"
        let some (ys, none) := Elaboration.simple t | reject t.span "expected a tail variable"
        let names := args.filterMap binder
        if dup : ¬ (Source.name b :: names).Nodup then
          reject span "expected distinct recursive function and parameter names"
        else if ok : args[p.index]?.bind binder = some x.val ∧ (∀ q ∈ args, (binder q).isSome) ∧
            ∀ k ∈ ys.val :: names, s.visible.constructorAt [k] = none then
          let shadow := (Lem.Pattern.Linker.names s.visible h).contains x.val
          let live := (stepArgs args p.index ys.val shadow).filterMap binder
          let ⟨rows, eq⟩ ← consArms s.visible live ys.val (row :: rest)
          if same : ∀ arm ∈ rows, (Lem.Pattern.Linker.names s.visible arm.pat).contains x.val = shadow then
            return ⟨a, p, args, ys.val, base, shadow, rows, by intro bad; simp [bad] at eq, ⟨n, fn⟩,
              ⟨e, x, z, pre, post, by rw [← order]; exact tree, eq.trans cs.symm, var, ok.1, nil, same⟩,
              ok.2.1, not_not.mp dup, ok.2.2⟩
          else reject span "inconsistent shadowing of the matched parameter"
        else reject span "expected variable parameters and a match on a list parameter"
    | _ => reject span "expected a list parameter as the scrutinee"
  | _, _ => reject span "expected an exhaustive outer list match"

/-- Keep the exact domains of generated variable lambdas. Re-inferring
a nominal domain can introduce a cast between propositionally equal
argument vectors. Leave annotated or reserved binders and the original
arm to the active checker. -/
def bindParameters {w : World} {ns : Elaboration.Namespace} {ps : List String}
    (go : Elaboration.Recur w ns ps) : Nat → Elaboration.Recur w ns ps
  | 0 => go
  | n + 1 => fun ls Γ e hint =>
    let simple := match e.val, hint with
      | .lambda (p :: _) _, some (.arr ..) => (Elaboration.simple p).any (·.2.isNone)
      | _, _ => false
    if simple && !(w.rules.any fun r => r.reserved ns e.val) then
      Elaboration.synthNode w ns ps n (bindParameters go n) ls Γ e hint
    else go ls Γ e hint

/-- Use the surrounding linker's checker for both original arms. It
sees the unchanged predecessor, including its typed imports and notes. -/
def elaborateWith (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (b : Source.Binding) : Check (Origin w s b) := do
  let x := Source.name b
  match fresh : w.lookup (s.key x) with
  | some _ => reject b.body.span "expected a fresh recursive name"
  | none =>
    let ⟨sig, spec⟩ ← signature w s b
    let ⟨a, pos, d⟩ ← split w s b sig
    if sep : x ≠ d.tl ∧ ∀ arm ∈ d.rows, x ∉ Lem.Pattern.Linker.names s.visible arm.pat then
      let check := bindParameters (go sig.params)
      let nil ← Elaboration.requireType d.base.span sig.result
        (← check d.args.length [x] (one sig.result) (d.rhs d.base) (some sig.result))
      let t := Ty.arr a (pos.stepType d.reuses)
      let count := 1 + (stepArgs d.args pos.index d.tl d.headShadows).length
      let cons ← Elaboration.requireType b.body.span t
        (← check count [x, d.tl] ((one (.list a)).push sig.result) d.stepRhs (some t))
      return ⟨⟨sig, spec, fresh, a, pos, d, sep, nil.term, cons.term⟩, nil.lowers, cons.lowers⟩
    else reject b.body.span "list pattern shadows recursive name"

def lowerWith (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (b : Source.Binding) : Check (Σ o : Origin w s b, Compiled o.arms) := do
  let o ← elaborateWith w s go b
  let some q := o.toPlan.compile | reject b.body.span "cannot prove a decrease at the same type instance"
  return ⟨o, q⟩

/-- Without a surrounding linker, do not adjudicate reserved forms. -/
def builtin (w : World) (s : Scope) (fuel : Nat) (ps : List String) : Elaboration.Recur w s.visible ps :=
  Elaboration.synthWith w (fun ns _ _ _ _ e _ =>
    if w.rules.any (fun r => r.reserved ns e.val) then
      some (reject e.span "reserved expression in recursive arm") else none) s.visible ps fuel

def elaborate (w : World) (s : Scope) (fuel : Nat) := elaborateWith w s (builtin w s fuel)

def lower (w : World) (s : Scope) (fuel : Nat) := lowerWith w s (builtin w s fuel)

end Silmaril.Logic.Lem.Recursion.Spine
