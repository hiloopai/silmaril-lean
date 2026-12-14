module

public import Silmaril.Calculi.Forth.Typed.Open.Defs
public import Silmaril.Calculi.Forth.Typed.Thms
public import Silmaril.Calculi.Forth.Effects.Thms

/-! # Preservation and progress for the independent relational machine -/

public section
namespace Silmaril.Calculi.Forth.Typed.Proofs

open Effects Typed.Open

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T} {Q : Policy A W}
variable {rules : Rules A N P} {rel : PrimSpec A P W} {o : Shape T}
variable {c : Config A N P W} {r : Result A N P W}

theorem step_ok (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (hc : Live S Q sig o c) (hs : Step rules rel c r) : Good S Q sig o r := by
  obtain ⟨_, w⟩ := c
  obtain ⟨⟨hx, f, hk⟩, hw⟩ := hc
  cases f with
  | nil =>
    cases hk with
    | nil => cases hs; exact ⟨hx, hw⟩
    | cons k ks => cases hs; exact ⟨.mk hx k ks, hw⟩
  | cons h rest =>
    cases h with
    | lit a => cases hs; exact ⟨.mk (.cons (S.literal a) hx) rest hk, hw⟩
    | call h =>
      obtain ⟨body, found, ⟨g⟩⟩ := hd.resolve h
      cases hs with
      | unknown he => rw [found] at he; cases he
      | call he =>
        cases Option.some.inj (found.symm.trans he)
        exact ⟨.mk hx g (.cons rest hk), hw⟩
    | prim h =>
      cases hs with
      | primOk hr =>
        obtain ⟨hy, hw'⟩ := hp _ _ _ h ⟨_, w⟩ ⟨hx, hw⟩ _ hr
        exact ⟨.mk hy rest hk, hw'⟩
      | primError hr => exact hp _ _ _ h ⟨_, w⟩ ⟨hx, hw⟩ _ hr
    | branch _ yes no =>
      cases hx with
      | @cons _ a _ _ _ tail =>
        cases hs
        split
        · exact ⟨.mk tail (.cons (.call yes) .nil) (.cons rest hk), hw⟩
        · exact ⟨.mk tail (.cons (.call no) .nil) (.cons rest hk), hw⟩

theorem runs_ok (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (hc : Live S Q sig o c) {n : Nat} (hs : Runs rules rel n c r) : Good S Q sig o r := by
  induction hs with
  | zero => exact hc
  | halt h => exact step_ok hd hp hc h
  | step h _ ih => exact ih (step_ok hd hp hc h)

theorem enabled (hd : DictTyped S sig rules.dict) (he : Enabled S Q rel)
    (hc : Live S Q sig o c) : ∃ r, Step rules rel c r := by
  obtain ⟨_, w⟩ := c
  obtain ⟨⟨hx, f, hk⟩, hw⟩ := hc
  cases f with
  | nil => cases hk <;> first | exact ⟨_, .done⟩ | exact ⟨_, .ret⟩
  | cons h _ =>
    cases h with
    | lit => exact ⟨_, .lit⟩
    | call h =>
      obtain ⟨_, found, _⟩ := hd.resolve h
      exact ⟨_, .call found⟩
    | prim h =>
      obtain ⟨r, hr⟩ := he _ _ _ h ⟨_, w⟩ ⟨hx, hw⟩
      cases r with
      | ok _ => exact ⟨_, .primOk hr⟩
      | error _ _ => exact ⟨_, .primError hr⟩
    | branch => cases hx; exact ⟨_, .branch⟩

variable {M : Machine A N P}

public theorem pure_preserves (hp : SafePrim S M) :
    Preserves S (Policy.safe (W := W)) (graph (pureHandler M)) := by
  rintro p i o h s ⟨hx, _⟩ _ rfl
  obtain ⟨ys, he⟩ := hp p i o h ⟨s.stack, hx⟩
  simp only [pureHandler, he]
  exact ⟨ys.property, trivial⟩

end Silmaril.Calculi.Forth.Typed.Proofs
