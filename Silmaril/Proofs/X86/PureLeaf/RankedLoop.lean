module

public import Silmaril.X86.PureLeaf.Loop.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.X86.PureLeaf.RankedLoop

open Silmaril.X86 Silmaril.X86.PureLeaf
open CFG

theorem firstReturn {exit : Word} {slot : Nat} {I : Nat → MState → Prop} {Q : MState → Prop}
    (progress : ∀ budget m, I budget m →
      (∃ n final, n < budget ∧ Q final ∧ CFG.FirstReturn exit slot n m final) ∨
      (∃ remaining n next, remaining < budget ∧ n + remaining ≤ budget ∧
        Loop.Prefix exit slot n m next ∧ I remaining next))
    {budget : Nat} {m : MState} (start : I budget m) :
    ∃ n final, n < budget ∧ Q final ∧ CFG.FirstReturn exit slot n m final := by
  induction budget using Nat.strong_induction_on generalizing m with
  | ind budget ih =>
    rcases progress budget m start with done | ⟨remaining, n, next, smaller, cost, segment, inv⟩
    · exact done
    · obtain ⟨k, final, bound, post, tail⟩ := ih remaining smaller inv
      exact ⟨k + n, final, by omega, post, segment tail⟩

end Silmaril.Proofs.X86.PureLeaf.RankedLoop
