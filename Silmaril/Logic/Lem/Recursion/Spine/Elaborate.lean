module

public import Silmaril.Logic.Lem.Recursion.Spine.Source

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
    match cons : row.1.val with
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

def split (w : World) (s : Scope) (b : Source.Binding) (sig : Elaboration.Signature) :
    Check (Σ a, Σ p : Focus a sig.result, Split s.visible b p.index) := do
  let span := b.body.span
  match fn : b.head, tree : b.body.val with
  | .function n args, .cases (some e) ((z, base) :: row :: rest) =>
    if w.rules.any (fun r => r.reserved s.visible e.val) then
      reject e.span "reserved expression in recursive match"
    match var : e.val, nil : z.val, row.1.val with
    | .ident ⟨x, []⟩, .list [], .cons _ t =>
      let some ⟨a, p⟩ := focus? sig.result ((args.map binder).idxOf (some x.val))
        | reject e.span "expected a match on a list parameter"
      let some (ys, none) := Elaboration.simple t | reject t.span "expected a tail variable"
      let names := ys.val :: args.filterMap binder
      if ok : args[p.index]?.bind binder = some x.val ∧ (∀ q ∈ args, (binder q).isSome) ∧
          ∀ k ∈ names, s.visible.constructorAt [k] = none then
        let live := (stepArgs args p.index ys.val).filterMap binder
        let ⟨rows, eq⟩ ← consArms s.visible live ys.val (row :: rest)
        return ⟨a, p, args, ys.val, base, rows, by intro bad; simp [bad] at eq, ⟨n, fn⟩,
          ⟨e, x, z, by rw [eq]; exact tree, var, ok.1, nil⟩, ok.2.1, ok.2.2⟩
      else reject span "expected variable parameters and a match on a list parameter"
    | _, _, _ => reject span "expected a parameter match with nil then cons"
  | _, _ => reject span "expected an exhaustive outer list match"

/-- Use the surrounding linker's checker for both original arms. It
sees the unchanged predecessor, including its typed imports and notes. -/
def elaborateWith (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (b : Source.Binding) : Check (Origin w s b) := do
  let x := Source.name b
  match spec : s.pending.lookup x, fresh : w.lookup (s.key x) with
  | some sig, none =>
    if vis : s.visible.values.lookup x = some (s.key x) then
      let ⟨a, pos, d⟩ ← split w s b sig
      if sep : x ≠ d.tl ∧ ∀ arm ∈ d.rows, x ∉ Lem.Pattern.Linker.names s.visible arm.pat then
        let nil ← Elaboration.requireType d.base.span sig.result
          (← go sig.params [x] (one sig.result) (d.rhs d.base) (some sig.result))
        let t := Ty.arr a (pos.stepType d.reuses)
        let cons ← Elaboration.requireType b.body.span t
          (← go sig.params [x, d.tl] ((one (.list a)).push sig.result) d.stepRhs (some t))
        return ⟨⟨sig, spec, fresh, vis, a, pos, d, sep, nil.term, cons.term⟩, nil.lowers, cons.lowers⟩
      else reject b.body.span "list pattern shadows recursive name"
    else reject b.body.span "conflicting recursive name"
  | _, _ => reject b.body.span "expected a fresh recursive name with a pending signature"

def lowerWith (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (b : Source.Binding) : Check (Σ o : Origin w s b, Compiled o.arms) := do
  let o ← elaborateWith w s go b
  let some q := compile o.arms | reject b.body.span "cannot prove a decrease at the same type instance"
  return ⟨o, q⟩

/-- Without a surrounding linker, do not adjudicate reserved forms. -/
def builtin (w : World) (s : Scope) (fuel : Nat) (ps : List String) : Elaboration.Recur w s.visible ps :=
  Elaboration.synthWith w (fun ns _ _ _ _ e _ =>
    if w.rules.any (fun r => r.reserved ns e.val) then
      some (reject e.span "reserved expression in recursive arm") else none) s.visible ps fuel

def elaborate (w : World) (s : Scope) (fuel : Nat) := elaborateWith w s (builtin w s fuel)

def lower (w : World) (s : Scope) (fuel : Nat) := lowerWith w s (builtin w s fuel)

end Silmaril.Logic.Lem.Recursion.Spine
