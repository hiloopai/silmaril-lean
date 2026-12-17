module

public import Silmaril.SSA.CASChoice.Runs.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Ctx.Thms

@[expose] public section
namespace SSA.CASChoice

open Nom RAV Designated.Ref
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

abbrev Closed := CTm (tested A).threads [] .nil (.arr (.sum .unit .unit)) .reg

/-- Run the hole, allocate an ordinary cell initialized to zero, then
return the bit. Keep the new cell in memory at exit. -/
noncomputable def publish :
    CCtx (tested A).threads [] .nil (.arr (.sum .unit .unit))
      [] .nil (.arr (.sum .unit .unit)) .reg :=
  .sletR (.lam (.op (.inl .alloc) (testedNum (A := A) 0) (.app .stoup (.var (.s .z))))) .hole

variable {A}

noncomputable abbrev plugged (r : Closed A) : Pool A Bit :=
  St.init (Tree.forget (((publish A).plug r).den .unit))

/-- The continuation of `publish` in the pool without ghost operations. -/
noncomputable def keep (b : Bit) : CASWinners.Flip.Program A Bit :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.alloc), Val.num 0⟩ fun _ => Tree.ret b

end SSA.CASChoice
