module

public import Silmaril.Calculi.Forth.Typed.Open.Defs
public import Silmaril.Calculi.Forth.Typed.Thms
public import Silmaril.Calculi.Forth.Effects.Thms
import Silmaril.Proofs.Calculi.Forth.Typed.Open

/-! # Recursive effect safety at every finite prefix -/

public section
namespace Silmaril.Calculi.Forth.Typed.Open

open Effects

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T} {Q : Policy A W}
variable {rules : Rules A N P} {rel : PrimSpec A P W} {i o : Shape T}
variable {c : Config A N P W} {r : Result A N P W} {n : Nat}

theorem start {ws : Code A N P} {s : Store A W} (f : HasType S sig ws i o)
    (hs : StoreOK S Q i s) : Live S Q sig o (.start ws s.stack s.world) :=
  ⟨.mk hs.1 f .nil, hs.2⟩

/-- Universal over the replies of each primitive. No enabling assumption. -/
theorem preservation (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (hc : Live S Q sig o c) (hs : Step rules rel c r) : Good S Q sig o r :=
  Proofs.step_ok hd hp hc hs

theorem runs_safe (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (hc : Live S Q sig o c) (hs : Runs rules rel n c r) : Good S Q sig o r :=
  Proofs.runs_ok hd hp hc hs

theorem exec_safe (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (hc : Live S Q sig o c) {t : Reply A W} (h : Exec rules rel c t) : ReplyOK S Q o t :=
  let ⟨_, hr⟩ := h
  runs_safe hd hp hc hr

/-- Existence is separate from preservation. It needs an enabled reply. -/
theorem progress (hd : DictTyped S sig rules.dict) (he : Enabled S Q rel)
    (hc : Live S Q sig o c) : ∃ r, Step rules rel c r :=
  Proofs.enabled hd he hc

theorem prefix_not_stuck (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (he : Enabled S Q rel) (hc : Live S Q sig o c) {d : Config A N P W}
    (hs : Runs rules rel n c (.inr d)) : ¬ Stuck rules rel d :=
  fun bad => bad (progress hd he (runs_safe hd hp hc hs))

universe v

/-- The same contract covers suspended and terminal results of any
bounded handler with an exact possible-value semantics. -/
theorem runM_safe {m : Type → Type v} [Monad m] (O : Support m) (h : HandlerM m A P W)
    (hd : DictTyped S sig rules.dict) (hp : Preserves S Q (O.spec h))
    (hc : Live S Q sig o c) (hr : O.returns (runM rules h n c) r) : Good S Q sig o r := by
  have hs := (runM_iff O h).mpr hr
  cases r with
  | inl _ => obtain ⟨_, _, h⟩ := hs; exact runs_safe hd hp hc h
  | inr _ => exact runs_safe hd hp hc hs

theorem graph_enabled (h : Effects.Handler A P W) : Enabled S Q (graph h) :=
  fun _ _ _ _ _ _ => ⟨_, rfl⟩

theorem ofMachine_preserves {M : Machine A N P} (hp : SafePrim S M) :
    Preserves S (Policy.safe (W := W)) (graph (pureHandler M)) :=
  Proofs.pure_preserves hp

end Silmaril.Calculi.Forth.Typed.Open
