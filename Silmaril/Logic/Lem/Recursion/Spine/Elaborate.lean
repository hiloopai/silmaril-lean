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

def split (w : World) (s : Scope) (b : Source.Binding) (sig : Elaboration.Signature) :
    Check (Σ a, Σ p : Focus a sig.result, Split s.visible b p.index) := do
  let span := b.body.span
  match fn : b.head, tree : b.body.val with
  | .function n args, .cases (some e) [(z, base), (c, step)] =>
    if w.rules.any (fun r => r.reserved s.visible e.val) then
      reject e.span "reserved expression in recursive match"
    match var : e.val, nil : z.val, cons : c.val with
    | .ident ⟨x, []⟩, .list [], .cons h t =>
      let some ⟨a, p⟩ := focus? sig.result ((args.map binder).idxOf (some x.val))
        | reject e.span "expected a match on a list parameter"
      match hd : Elaboration.simple h, tl : Elaboration.simple t with
      | some (y, none), some (ys, none) =>
        let names := ys.val :: y.val :: args.filterMap binder
        let live := ys.val :: y.val :: (stepArgs args p.index ys.val).filterMap binder
        if ok : args[p.index]?.bind binder = some x.val ∧ live.Nodup ∧
            ∀ k ∈ names, s.visible.constructorAt [k] = none then
          return ⟨a, p, args, y.val, ys.val, base, step, ⟨n, fn⟩,
            ⟨e, x, z, c, h, t, y, ys, tree, var, ok.1, nil, cons, hd, tl, rfl, rfl⟩, ok.2.1, ok.2.2⟩
        else reject c.span "expected distinct variable binders and a match on a list parameter"
      | _, _ => reject c.span "expected head and tail variables"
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
      if sep : x ≠ d.hd ∧ x ≠ d.tl then
        let nil ← Elaboration.requireType d.base.span sig.result
          (← go sig.params [x] (one sig.result) (d.rhs d.base) (some sig.result))
        let t := pos.stepType d.reuses
        let cons ← Elaboration.requireType d.step.span t
          (← go sig.params [x, d.tl, d.hd] ((stepCtx a).push sig.result) d.stepRhs (some t))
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
