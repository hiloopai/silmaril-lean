module

public import Silmaril.Proofs.Calculi.Forth.Embedding.Encoding

public section

namespace Silmaril.Calculi.Forth.Embedding.Proofs

open Forsp (Step Runs graph)
variable {A N P : Type} [DecidableEq N] {M : Machine A N P} {T : Target A N P}

inductive Matches (T : Target A N P) : Move A N P → Result A N P → Prop where
  | more (c) : Matches T (.more c) (.more (T.config c))
  | halt {o r} : T.Represents o r → Matches T (.halt o) r

private theorem enter (T : Target A N P) : Forsp.lookup .enter T.env = some (.prim .enter) := by
  simp [Target.env, Forsp.lookup]

private theorem force (T : Target A N P) : Forsp.lookup .force T.env = some (.prim .force) := by
  simp [Target.env, Forsp.lookup]

private theorem choose (T : Target A N P) : Forsp.lookup .choose T.env = some (.prim .choose) := by
  simp [Target.env, Forsp.lookup]

theorem dispatch (h : T.Implements M) (c : State A N P) :
    ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ ∃ r, Runs rules (graph T.handler) k (T.config c) r ∧
      Matches T (M.step c) r := by
  rcases c with ⟨ws, s, ks⟩
  cases ws with
  | nil =>
    cases ks with
    | nil => exact ⟨1, by decide, by decide, _, .done .done, .halt (.ok s)⟩
    | cons k ks => exact ⟨1, by decide, by decide, _, Step.ret.single, .more ⟨k, s, ks⟩⟩
  | cons w ws =>
    cases w with
    | lit a =>
      exact ⟨1, by decide, by decide, _, (Step.literal rfl).single, .more ⟨ws, a :: s, ks⟩⟩
    | call n =>
      have he := envLookup T n
      rw [h.dict] at he
      cases hd : M.dict n with
      | none =>
        simp only [hd, Option.map_none] at he
        simp only [Machine.step, hd]
        refine ⟨1, by decide, by decide, _, ?_, .halt (.unbound n (T.store s))⟩
        exact .error (.unbound (by simp [rules]) he)
      | some body =>
        simp only [hd, Option.map_some] at he
        simp only [Machine.step, hd]
        refine ⟨5, by decide, by decide, _, ?_, .more ⟨body, s, ws :: ks⟩⟩
        refine .step (.resolve (by simp [rules]) he) ?_
        refine .step (.passive (passive body)) ?_
        refine .step (.resolve (by simp [rules]) (enter T)) ?_
        refine .step (.force (v := .closure (encode body) T.env) (st' := T.store s) rfl) ?_
        exact Step.call.single
    | prim p =>
      have hop := h.op p s
      cases hp : M.applyPrim p s with
      | error e =>
        simp only [Machine.step, hp]
        refine ⟨4, by decide, by decide, _, ?_, .halt (.fail e (T.store s))⟩
        refine .step (.literal rfl) ?_
        refine .step (.resolve (by simp [rules]) (force T)) ?_
        refine .step (.force (v := .prim (Op.user p)) (st' := T.store s) rfl) ?_
        exact .error (.fail (by simp [graph, Target.handler, Target.store, hop, hp, Except.map]))
      | ok t =>
        simp only [Machine.step, hp]
        refine ⟨4, by decide, by decide, _, ?_, .more ⟨ws, t, ks⟩⟩
        refine .step (.literal rfl) ?_
        refine .step (.resolve (by simp [rules]) (force T)) ?_
        refine .step (.force (v := .prim (Op.user p)) (st' := T.store s) rfl) ?_
        exact (Step.next (by simp [graph, Target.handler, Target.store, hop, hp, Except.map])).single
    | branch y n =>
      cases s with
      | nil =>
        let st : Store A N P :=
          ⟨T.env, [.closure (call n .nil) T.env, .closure (call y .nil) T.env], ()⟩
        refine ⟨4, by decide, by decide, _, ?_, .halt (.fail .underflow st)⟩
        refine .step (.thunk rfl) ?_
        refine .step (.thunk rfl) ?_
        refine .step (.resolve (by simp [rules]) (choose T)) ?_
        exact .error (.fail rfl)
      | cons a s =>
        let dst := if M.test a then y else n
        refine ⟨5, by decide, by decide, _, ?_, .more ⟨[.call dst], s, ws :: ks⟩⟩
        refine .step (.thunk rfl) ?_
        refine .step (.thunk rfl) ?_
        refine .step (.resolve (by simp [rules]) (choose T)) ?_
        refine .step (.force (v := .closure (call dst .nil) T.env) (st' := T.store s) ?_) ?_
        · cases ha : M.test a <;>
            simp [graph, Target.handler, Target.store, cells, rules, dst, h.test, ha]
        · exact Step.call.single

end Silmaril.Calculi.Forth.Embedding.Proofs
