module

public import Silmaril.X86.PureLeaf.Loop.Defs
import Silmaril.Proofs.X86.PureLeaf.RankedLoop

public section

namespace Silmaril.X86.PureLeaf.Loop

open CFG (FirstReturn)

theorem check_listing {f : FunctionObject} {code : List Listing.Entry} {head : Nat}
    {scratch : List Reg} (ok : check f code head scratch = true) : Listing.check f code = true := by
  simp only [check, Bool.and_eq_true] at ok
  exact ok.1.1.1.1

/-- A budget includes the final RET. Each nonreturning segment spends part
of the budget, preserves the invariant and strictly decreases the budget. -/
theorem firstReturn {exit : Word} {slot : Nat} {I : Nat → MState → Prop} {Q : MState → Prop}
    (progress : ∀ budget m, I budget m →
      (∃ n final, n < budget ∧ Q final ∧ CFG.FirstReturn exit slot n m final) ∨
      (∃ remaining n next, remaining < budget ∧ n + remaining ≤ budget ∧
        Prefix exit slot n m next ∧ I remaining next))
    {budget : Nat} {m : MState} (start : I budget m) :
    ∃ n final, n < budget ∧ Q final ∧ CFG.FirstReturn exit slot n m final :=
  Proofs.X86.PureLeaf.RankedLoop.firstReturn progress start

end Silmaril.X86.PureLeaf.Loop
