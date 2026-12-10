module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Calls.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Calls.Proofs

open Core CoreAdapter Continuation ActionCache Generic.GuardJoin Occurrence

variable {p : TypedProfile.FileProjection} (lib : Library p)

theorem cutoff (c : Call) :
    one lib c = .error .cutoff ↔ 10 ≤ c.stack.count (key c.name) := by
  by_cases lt : c.stack.count (key c.name) < 10
  · have ok : c.push = some (key c.name :: c.stack) := ite_eq_left lt
    unfold one
    simp [ok,Option.attach, Nat.not_le.mpr lt]
    split <;> intro h <;> cases h
  · have no : c.push = none := ite_eq_right lt
    simp [one,no,Nat.le_of_not_gt lt]; rfl

theorem call_step (c : Call) (m : Nat) (rs : List (Entry lib))
    (h : descend lib c.effect (m+1) c.stack c.occurrence c.expr = .ok rs) :
    ∃ r below, one lib c = .ok r ∧ r.call = c ∧
      descend lib c.effect m r.inside (child c.occurrence 0) r.body = .ok below ∧ rs = below ++ [r] := by
  rw [Call.expr,descend] at h
  cases ho : one lib c with
  | error e =>
    rw [show (⟨c.effect,c.occurrence,c.ann,c.ty,c.name,c.args,c.stack⟩ : Call) = c from rfl,ho] at h
    contradiction
  | ok r =>
    rw [show (⟨c.effect,c.occurrence,c.ann,c.ty,c.name,c.args,c.stack⟩ : Call) = c from rfl,ho] at h
    change (do
      let below ← descend lib c.effect m r.inside (child c.occurrence 0) r.body
      pure (below ++ [r])) = Except.ok rs at h
    cases he : descend lib c.effect m r.inside (child c.occurrence 0) r.body with
    | error _ => rw [he] at h; contradiction
    | ok below =>
      rw [he] at h
      refine ⟨r,below,rfl,?_,he,(Except.ok.inj h).symm⟩
      unfold one at ho
      split at ho <;> try contradiction
      split at ho <;> try contradiction
      cases ho
      rfl

private theorem each {α β : Type} (f : α → Except Failure β) (xs : List α) (ys : List β)
    (h : xs.mapM f = .ok ys) : List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> rw [hx] at h
    · contradiction
    cases ht : xs.mapM f <;> rw [ht] at h
    · contradiction
    cases h
    exact .cons hx (ih _ ht)

variable {fuel n : Nat} (q : Selected p fuel) (a : EndOf q n)

theorem covered (rs : List (Entry lib)) (h : scan lib q a = .ok rs) (b : Bool) :
    ∃ vs batches, visits (Replay.scope q a b) (walkFuel q n) [] q.source = some vs ∧
      List.Forall₂ (fun v batch => visit lib q a v = .ok batch) vs batches ∧
      batches.flatten = rs ∧ (positions lib rs).Nodup := by
  unfold scan at h
  split at h
  · rename_i vs hv
    cases hb : vs.mapM (visit lib q a) with
    | error _ => rw [hb] at h; contradiction
    | ok rows =>
      rw [hb] at h
      change (if (positions lib rows.flatten).Nodup then Except.ok rows.flatten else
        Except.error Failure.alias) = .ok rs at h
      split at h
      · cases h
        exact ⟨vs,rows,(Replay.stable_visits q a _ _ _ _ _).trans hv,each _ _ _ hb,rfl,by assumption⟩
      · contradiction
  · contradiction

theorem permissions (rs : List (Entry lib)) :
    ∃ u, inputs lib q a rs = some u ∧ u.uid = uid ∧ u.underLimit = true ∧
      ∀ r ∈ rs, r.call.stack.count (key r.call.name) < 10 ∧
        r.inside = key r.call.name :: r.call.stack ∧ r.inside.tail = r.call.stack ∧
        u.pureExpand r.call.effect r.call.occurrence r.call.expr = some r.body := by
  unfold inputs supplies
  rw [ite_eq_left lib.commit]
  refine ⟨_,rfl,rfl,rfl,?_⟩
  intro r hr
  obtain ⟨lt,push,_,pop⟩ := (entered _ _ _ _).mp r.charged
  refine ⟨lt,push,pop,?_⟩
  have yes : allowed lib rs r.call.effect r.call.occurrence = true :=
    decide_eq_true (List.mem_map.mpr ⟨r,hr,rfl⟩)
  change expand lib (allowed lib rs) _ _ _ = _
  have ex := r.expanded
  exact (Taint.Inline.expand_congr _ _ _ _ _ _ _ _ _ (yes.trans (by rw [r.charged]; rfl))).trans ex

theorem virtual_children (b : Bool) :
    let root := q.body.spine.readerPath
    let run := root ++ [0,1,0,1]
    let save := root ++ [1]
    (Replay.scope q a b).expansion run = some (entries q a).run ∧
    (Replay.scope q a b).expansion save = some (entries q a).save ∧
    stackAt q a (child run 0) = some [key (.sym a.ctl.runLabel)] ∧
    stackAt q a (child save 0) = some [] := by
  have ne : pathCode (q.body.spine.readerPath ++ [1]) ≠
      pathCode (q.body.spine.readerPath ++ [0,1,0,1]) := by
    intro eq
    simpa using congrArg List.length (code_injective eq)
  simp [Replay.scope,Producer.Tables.scope,Scope.expansion,Replay.tables,uid,entries,Inline.registered,
    Inline.Entries.lookup,ne,stackAt,child,List.append_assoc,enter,Site.name,Site.limit,pinned]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Calls.Proofs
