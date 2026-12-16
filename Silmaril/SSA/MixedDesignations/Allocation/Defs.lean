module

public import Silmaril.SSA.MixedDesignations.Typing.Defs
public import Silmaril.SSA.MixedDerivations.Program.Defs

/-! The designated syntax of the mixed allocation client. Keep
the same heap predicate, protocol contract and guarded policy. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedDesignations.Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref
open MixedDerivations.Allocation (loc valTy ctx mark)
open scoped ProdAlg

abbrev interp := dsimp% [Guarded.Ref.Interpretation.indexEquiv]
  (Guarded.Ref.Interpretation.indexEquiv MixedDerivations.Allocation.interp).2
abbrev threads := dsimp% [Guarded.Ref.ThrModel.indexEquiv]
  (Guarded.Ref.ThrModel.indexEquiv _ MixedDerivations.Allocation.threads).2

def specs : Specs interp where
  sp k := indexSpec (I := interp) (MixedDerivations.Allocation.specs.sp k)
  fresh := MixedDerivations.Allocation.specs.fresh
  ax _ _ _ _ := False

def original : CAssn threads ctx :=
  ⟨MixedDerivations.Allocation.original.sat, MixedDerivations.Allocation.original.smul_mem⟩

def probe : Assn interp (valTy :: loc :: ctx) :=
  ⟨MixedDerivations.Allocation.probe.sat, MixedDerivations.Allocation.probe.smul_mem⟩

def token : CAssn threads (loc :: ctx) :=
  liftA threads ((specs.sp (.inr .allocAt)).postAt (.var .z) .unit)

def pre : CAssn threads ctx :=
  (liftA threads ((specs.sp (.inr .allocAt)).preAt (.var .z) .unit)).star original

def target : LTyR threads.parts ctx (.arr loc) := .arr loc (token.star original.wk) Fx.one

def program : CTm threads ctx mark (.arr loc) .reg :=
  .op (.inr .allocAt) (.var .z) (.observe valTy probe (.app .stoup (.var .z)))

def grade (E : CEffAlg threads) : E.E ctx :=
  E.seq (E.act (.inr .allocAt) (.var .z)) (E.seq E.observe E.one)

def laws : CAx threads := fun _ _ _ _ => False

end Silmaril.SSA.MixedDesignations.Allocation
