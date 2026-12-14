module

public import Silmaril.Calculi.Forth.Typed.Interpretation.Thms
public import Silmaril.Calculi.Forth.Denotation.Composition.Thms
public import Silmaril.Calculi.Forth.Denotation.Relational.Thms

/-! # Complete Elgot interpretation and path safety of typed Forth -/

public section
namespace Silmaril.Calculi.Forth.Typed

open Effects Denotation Elgot
open scoped Elgot.Nondet

variable {A N P T W : Type} {S : Spec A P T} {i o : Shape T} {ws : Code A N P}
variable {rules : Rules A N P} {rel : PrimSpec A P W}

section Iteration
universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- The chosen recursive solution agrees with the ordinary fold for
every raw input and handler. This includes the open request tree. -/
theorem Finite.code_eq_execute (f : Finite S rules.dict ws i o) (h : HandlerM m A P W)
    (s : Store A W) : code rules h ws s = f.execute rules.test h s :=
  (runM_denote rules h (f.cost + 1) _).symm.trans
    (f.resume_eq_execute h s (Nat.le_refl _) (Denotation.denote rules h))

/-- Elgot iteration is needed only in the base monad of the raw
interpretation. The typed computation uses ordinary state and bind. -/
theorem Finite.code_eq_lower (f : Finite S rules.dict ws i o)
    {h : HandlerM m A P W} {k : Typed.Handler S (StateT W m)}
    (agree : Open.Encodes h k) (x : Stack S i) (w : W) :
    code rules h ws ⟨x.val, w⟩ = Open.lower (f.denote rules.test k x) w :=
  (f.code_eq_execute h _).trans (f.execute_lower rules.test agree x w)

end Iteration

/-- Equality before restricting replies or choosing a concrete handler. -/
theorem Finite.tree_eq_execute (f : Finite S rules.dict ws i o) (s : Store A W) :
    tree rules (.start ws s.stack s.world) = f.execute rules.test request s :=
  f.code_eq_execute request s

/-- Even arbitrary replies cannot cause further dispatch after the bound.
They can still cause underflow, a primitive fault or a blocked path. -/
theorem Finite.no_suspension (f : Finite S rules.dict ws i o) (s : Store A W)
    {n : Nat} (hn : f.cost + 1 ≤ n) (d : Config A N P W) :
    ¬ Runs rules rel n (.start ws s.stack s.world) (.inr d) := by
  change ¬ Within rules (support.spec (relational rel)) n (.start ws s.stack s.world) (.inr d)
  rw [runM_iff, f.runM_eq_execute _ s hn, support.bind_iff]
  simp [support.pure_iff]

theorem Finite.not_mayDiverge (f : Finite S rules.dict ws i o) (s : Store A W) :
    ¬ MayDiverge rel (tree rules (.start ws s.stack s.world)) := by
  intro h
  obtain ⟨d, hd⟩ := (mayDiverge_iff.mp h).prefixes (f.cost + 1)
  exact f.no_suspension s (Nat.le_refl _) d hd

namespace Open

variable {sig : Signatures N T} {Q : Policy A W} {c : Config A N P W} {r : Reply A W} {n : Nat}

theorem returns_safe (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (hc : Live S Q sig o c) (hr : Denotation.Returns rel (tree rules c) r) : ReplyOK S Q o r :=
  exec_safe hd hp hc (returns_iff.mp hr)

theorem mem_safe (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (hc : Live S Q sig o c) (hr : r ∈ₘ denote rules (relational rel) c) : ReplyOK S Q o r :=
  exec_safe hd hp hc ((mem_denote rules rel c r).mp hr)

/-- Recursion can diverge even when no permitted path can block. -/
theorem not_mayBlock (hd : DictTyped S sig rules.dict) (hp : Preserves S Q rel)
    (he : Enabled S Q rel) (hc : Live S Q sig o c) : ¬ MayBlock rel (tree rules c) := by
  rw [mayBlock_iff]
  rintro ⟨_, _, hr, bad⟩
  exact prefix_not_stuck hd hp he hc hr bad

theorem Bounded.returns_safe (hb : Bounded S Q rules rel o n c)
    (hr : Denotation.Returns rel (tree rules c) r) : ReplyOK S Q o r :=
  let ⟨_, run⟩ := returns_iff.mp hr
  (hb.2 _ _ run).2

theorem Bounded.not_mayDiverge (hb : Bounded S Q rules rel o n c) :
    ¬ MayDiverge rel (tree rules c) :=
  fun h => hb.not_diverges (mayDiverge_iff.mp h)

theorem Bounded.not_mayBlock (hb : Bounded S Q rules rel o n c) (he : Enabled S Q rel) :
    ¬ MayBlock rel (tree rules c) := by
  rw [mayBlock_iff]
  rintro ⟨_, _, hr, bad⟩
  exact (hb.1 _ _ hr).2 he bad

theorem Bounded.returns (hb : Bounded S Q rules rel o n c) (he : Enabled S Q rel) :
    ∃ r, Denotation.Returns rel (tree rules c) r :=
  let ⟨r, hr⟩ := hb.exec he
  ⟨r, returns_iff.mpr hr⟩

end Open
end Silmaril.Calculi.Forth.Typed
