module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Examples.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Powerset.Thms

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Proofs

open Powerset SmallStep Silmaril.Elgot

private abbrev jump := resume (mutable enumerate.blocks (obs (α := Nat)))
private abbrev decideAt (σ : Nat → Nat) (a : Nat) : Cursor Nat Bool Unit Nat :=
  .split a σ 1 (.br true (.var 0)) 0 (.br false (.var 0))

private theorem select (σ : Nat → Nat) (a : Nat) (h : a = 0 ∨ a = σ 0 + 1) :
    Move choose jump (.exec (again, σ)) (.inr (decideAt σ a)) :=
  ⟨a, h, rfl⟩

private theorem visits (n : Nat) (σ : Nat → Nat) :
    Runs choose jump (.exec (again, σ)) (true, σ 0 + n) := by
  induction n generalizing σ with
  | zero =>
    refine .more (select σ 0 (.inl rfl)) (.more (d := .exec (.term (.br true (.var 0)), upd σ 1 0)) ?_ (.stop ?_))
    · exact ⟨Sum.inl 0, Nondet.mem_pure _, rfl⟩
    · exact ⟨σ 0, Nondet.mem_pure _, rfl⟩
  | succ n ih =>
    let v := σ 0 + 1
    let τ := upd σ 0 v
    have tail := ih (upd τ 0 v)
    have eq : (upd τ 0 v) 0 + n = σ 0 + (n + 1) := by
      change σ 0 + 1 + n = _
      omega
    rw [eq] at tail
    refine .more (select σ v (.inr rfl)) (.more (d := .exec (.term (.br false (.var 0)), τ)) ?_ (.more ?_ tail))
    · exact ⟨Sum.inr v, Nondet.mem_pure _, rfl⟩
    · exact ⟨v, Nondet.mem_pure _, rfl⟩

theorem enumeration (label : Bool) (n : Nat) :
    RunsRTL choices.val enumerate (input 0) obs (label, n) ↔ label = true := by
  constructor
  · intro h
    have missing := external choices.val enumerate (input 0) (label, n) h
    cases label
    · contradiction
    · rfl
  · rintro rfl
    have h := visits n (input 0)
    change RunsRTL choices.val enumerate (input 0) obs (true, 0 + n) at h
    rwa [Nat.zero_add] at h

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Proofs
