module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Session.Defs

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Session.Proofs

open ForthEngine.Session (Reply Transition Exact)
open ForthEngine.Session.Engine (Cmd)

variable {S T : Type} {f : Transition S Cmd Reply} {g : Transition T Cmd Reply}
variable {R : S → T → Prop} {s t : S} {cmds : List Cmd} {out : Outcome}

theorem transfer
    (forth : ∀ {s u q t a}, R s u → f s q t a → ∃ v, g u q v a ∧ R t v)
    {u : T} (rep : R s u) (h : Submitted f s cmds t out) :
    ∃ v, Submitted g u cmds v out ∧ R t v := by
  induction h generalizing u with
  | nil => exact ⟨u, .nil _, rep⟩
  | stop h ne =>
    obtain ⟨v, h', rep'⟩ := forth rep h
    exact ⟨v, .stop h' ne, rep'⟩
  | more h _ ih =>
    obtain ⟨v, h', rep'⟩ := forth rep h
    obtain ⟨w, hs, hr⟩ := ih rep'
    exact ⟨w, .more h' hs, hr⟩

theorem ready : Submitted f s cmds t .ready ↔
    ForthEngine.Session.Run f s cmds t (List.replicate cmds.length ack) := by
  induction cmds generalizing s with
  | nil =>
    constructor <;> intro h <;> cases h <;> exact .nil _
  | cons q qs ih =>
    simp only [List.length_cons, List.replicate_succ]
    constructor
    · intro h; cases h with | more a b => exact .cons a (ih.mp b)
    · intro h; cases h with | cons a b => exact .more a (ih.mpr b)

theorem join {u : S} {xs ys : List Cmd} (done : Submitted f s xs u .ready)
    (rest : Submitted f u ys t out) : Submitted f s (xs ++ ys) t out := by
  induction xs generalizing s with
  | nil => cases done; exact rest
  | cons q qs ih =>
    cases done with
    | more a b => exact .more a (ih b)

theorem stopped {reply : Reply} {pending : List Cmd} :
    Submitted f s cmds t (.stopped reply pending) ↔
      ∃ xs q qs u, cmds = xs ++ pending ∧ pending = q :: qs ∧
        Submitted f s xs u .ready ∧ f u q t reply ∧ reply ≠ ack := by
  constructor
  · intro h
    induction cmds generalizing s with
    | nil => cases h
    | cons q qs ih =>
      cases h with
      | stop a ne => exact ⟨[], q, qs, _, rfl, rfl, .nil _, a, ne⟩
      | more a b =>
        obtain ⟨xs, p, ps, u, e, hp, pass, fail, ne⟩ := ih b
        exact ⟨q :: xs, p, ps, u, by rw [e]; rfl, hp, .more a pass, fail, ne⟩
  · rintro ⟨_, _, _, _, rfl, rfl, pass, fail, ne⟩
    exact join pass (.stop fail ne)

end Silmaril.Wasm.Execution.ForthEngine.Source.Session.Proofs
