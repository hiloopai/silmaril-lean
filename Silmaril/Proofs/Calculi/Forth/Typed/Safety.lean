module

public import Silmaril.Calculi.Forth.Typed.State
public import Silmaril.Calculi.Forth.Thms

/-! # Safety under a possibly recursive dictionary -/

public section
namespace Silmaril.Calculi.Forth.Typed.Proofs

variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
variable {M : Machine A N P} {d : Dictionary A N P}
variable {i o : Shape T} {n : N} {c : State A N P}

theorem resolve (hd : DictTyped S sig d) (h : CallType sig n i o) :
    ∃ ws, d n = some ws ∧ Nonempty (HasType S sig ws i o) := by
  obtain ⟨e, he, u, rfl, rfl⟩ := h
  obtain ⟨ws, hw, ⟨f⟩⟩ := hd n e he
  exact ⟨ws, hw, ⟨f.frame u⟩⟩

theorem progress (hd : DictTyped S sig M.dict) (hp : SafePrim S M) (hc : Ready S sig c o) :
    Progress S sig o (M.step c) := by
  obtain ⟨hs, f, hk⟩ := hc
  cases f with
  | nil =>
    cases hk with
    | nil => exact hs
    | cons k ks => exact .mk hs k ks
  | cons h rest =>
    cases h with
    | lit a => exact .mk (.cons (S.literal a) hs) rest hk
    | call h =>
      obtain ⟨ws, he, ⟨body⟩⟩ := resolve hd h
      simp only [Machine.step, he]
      exact .mk hs body (.cons rest hk)
    | prim h =>
      obtain ⟨out, he⟩ := hp _ _ _ h ⟨_, hs⟩
      simp only [Machine.step, he]
      exact .mk out.property rest hk
    | branch _ yes no =>
      cases hs with
      | @cons _ a _ _ _ tail =>
        simp only [Machine.step]
        split
        · exact .mk tail (.cons (.call yes) .nil) (.cons rest hk)
        · exact .mk tail (.cons (.call no) .nil) (.cons rest hk)

theorem eval_safe (hd : DictTyped S sig M.dict) (hp : SafePrim S M)
    (hc : Ready S sig c o) {r : Outcome A} (hr : Eval M c r) : Returns S o r := by
  induction hr with
  | halt h => simpa only [h, Progress] using progress hd hp hc
  | more h _ ih => exact ih (by simpa only [h, Progress] using progress hd hp hc)

end Silmaril.Calculi.Forth.Typed.Proofs
