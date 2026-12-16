module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms

/-! # Action specifications for concurrent SSA derivations -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

open _root_.SSA Ref SepAlg

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)

def choiceSpec : Spec (model fresh policy) Action.choice where
  G := .unit
  pre := fun _ _ => {emp}
  post := fun _ _ (r : Bulk.Outcome) => {w | (r = .ok 0 ∨ r = .ok 1) ∧ w = emp}
  pre_smul := fun _ _ _ _ h => h
  post_smul := fun _ _ _ _ _ h => h

/-- There are no additional signature equations and neither action binds a name. -/
def specs : Specs (model fresh policy) where
  sp := fun | .choice => choiceSpec fresh policy | .bulk => spec fresh policy
  fresh _ := False
  ax _ _ _ _ := False

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent
