module

public import Silmaril.SSA.RecordDerivations.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Backward.Thms

/-! # Exit obligations for changing a stoup during cut elimination

New definitions for **Neel Krishnaswami**'s *ssa-v2*, base §1.9.
See the [guide](../README.md).
-/

@[expose] public section
namespace SSA.WitnessCuts

open Ref SSA.Std Nom Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}

/-- Ordinary SSA with read, write, free, scheduler choice and arbitrary recursion. -/
def Nonallocating (t : RTm (model N) Γ l p) : Prop :=
  ∃ s : LTm sig Γ l p, ConcurrentSyntax.Within (fun f => f ≠ SEOp.alloc) s ∧ embed (model N) s = t

/-- A test on the owned heap alone. Check safety and only those nominal outcomes
representable with no bound names. The run producing one may have private names. -/
def Fits (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) : Prop :=
  ∀ γ x w, w ∈ M.at γ x → ¬ (model N).M.Faults (t.den γ x) w ∧
    ∀ z h, (model N).M.ExitsTo (t.den γ x) w (Res.mk ∅ (z, h)) → h ∈ L.at γ z

end SSA.WitnessCuts
