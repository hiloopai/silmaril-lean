module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Examples.Defs
public import Silmaril.Semantics.Elgot.Thms

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Proofs

open Silmaril.Elgot Comparison Examples

private def next (σ : Nat → Nat) (n k : Nat) :=
  upd (upd (upd σ 0 n) 1 (σ 1 + 1)) 0 k

private abbrev tick := step partialCounter.val counted.blocks

private theorem visits (n : Nat) (σ : Nat → Nat) :
    ∃ τ, Silmaril.Elgot.Part.Runs tick (0, n, σ) (1, σ 1 + n + 1, τ) := by
  induction n generalizing σ with
  | zero =>
    refine ⟨next σ 0 0, .more (a' := (1, σ 1 + 1, next σ 0 0)) ?_ (.done ?_)⟩
    · simp [tick, step, counted, partialCounter, toPartModel, counter, Body.exec, Term.exec,
        Op.eval, Val.eval, next, upd]
    · exact Part.mem_some _
  | succ n ih =>
    obtain ⟨τ, tail⟩ := ih (next σ (n + 1) n)
    have eq : next σ (n + 1) n 1 + n + 1 = σ 1 + (n + 1) + 1 := by
      change σ 1 + 1 + n + 1 = _
      omega
    rw [eq] at tail
    refine ⟨τ, .more ?_ tail⟩
    simp [tick, step, counted, partialCounter, toPartModel, counter, Body.exec, Term.exec,
        Op.eval, Val.eval, next, upd]

theorem counted_value (n : Nat) :
    obs <$> denoteRTL partialCounter.val counted (input n) = Part.some (1, n + 1) := by
  obtain ⟨τ, run⟩ := visits n (input n)
  rw [denoteRTL_eq_run]
  change obs <$> iter tick (0, n, input n) = _
  rw [Part.eq_some_iff.mpr ((Silmaril.Elgot.Part.mem_iter_iff _ _ _).mpr run)]
  simp [input, obs, Part.map_eq_map]

private theorem noBlocks (m : PairModel Unit Part Nat) (a : Transfer Nat Nat Nat) :
    iter (step m.val []) a = Part.some a := by
  rw [congrFun (LawfulElgotMonad.fixpoint (step m.val [])) a]
  simp [step]

theorem dead_write : (rtlSetoid (M := Part) (α := Nat)).r keep clear := by
  intro m σ
  simp only [rtlObserve, Cyclic.run, clear, keep, Body.exec, Term.exec, Op.eval, Val.eval, pure_bind]
  change obs <$> iter (step m.val []) (1, m.val.unit, σ) =
    obs <$> iter (step m.val []) (1, m.val.unit, upd σ 0 m.val.unit)
  rw [noBlocks, noBlocks]
  rfl

theorem stores_differ :
    denoteRTL partialCounter.val keep (input 1) ≠ denoteRTL partialCounter.val clear (input 1) := by
  rw [denoteRTL_eq_run, denoteRTL_eq_run]
  simp only [Cyclic.run, clear, keep, Body.exec, Term.exec, Op.eval, Val.eval, pure_bind]
  change iter (step partialCounter.val []) (1, 0, input 1) ≠
    iter (step partialCounter.val []) (1, 0, upd (input 1) 0 0)
  rw [noBlocks, noBlocks]
  intro h
  have bad := congrArg (fun t => t.2.2 0) (Part.some_injective h)
  exact Nat.one_ne_zero bad

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Proofs
