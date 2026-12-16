module

public import Silmaril.SSA.SignatureRestriction.Contracts.Thms
public import Silmaril.SSA.SignatureRestriction.Den.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms

/-! Two source instructions sharing one implementation in Krishnaswami's standard heap. -/

@[expose] public section

namespace SSA.SignatureRestriction

namespace Coins

open Nom Designated.Ref
open scoped ProdAlg

/-- Double the sorts of the target and give each of two coins its own opcode. -/
abbrev sig : Sig where
  Base := Std.SBase × Bool
  POp := Empty
  EOp := Bool
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc := fun _ => .unit
  etrg := fun _ => .sum .unit .unit

def merge : Sig.Hom sig Std.sigD16 where
  base := Prod.fst
  pop := Empty.elim
  eop := fun _ => .flip
  psrc := fun p => p.elim
  ptrg := fun p => p.elim
  esrc := fun _ => rfl
  etrg := fun _ => rfl

abbrev baseDes : sig.BaseDes := ⟨⟨false, rfl, rfl⟩, (.loc, false)⟩
abbrev thrDes : sig.ThrDes := ⟨(.tid, true), (.lck, false)⟩

noncomputable abbrev heap := Designated.SC.Std.model ℕ
abbrev std := Designated.SC.Std.thr ℕ
noncomputable abbrev model := reduct (B := baseDes) merge heap rfl rfl
noncomputable abbrev thr := threads (B := baseDes) (N := thrDes) merge heap rfl rfl std

/-- Return the actual reply, so both results of choice are observable. -/
noncomputable def coin (k : Bool) : CTm thr [] .nil (.arr (.sum .unit .unit)) .reg :=
  .op k .unit (.app .stoup (.var .z))

noncomputable def exits : LTyR thr.parts [] (.arr (.sum .unit .unit)) :=
  .arr _ .emp ⟨False, False, False⟩

/-- The source accepts either ghost bit. The target specification has a unit ghost. -/
def spec (k : Bool) : Spec model.toInterpretation k where
  G := .sum .unit .unit
  pre := fun _ _ => {SepAlg.emp}
  post := fun _ _ _ => {SepAlg.emp}
  pre_smul := fun π _ _ _ he => he ▸ NomSepAlg.smul_emp π
  post_smul := fun π _ _ _ _ he => he ▸ NomSepAlg.smul_emp π

/-- The same machine with a policy that forbids every observation. -/
noncomputable def closedModel : Designated.Ref.Model ℕ Designated.SC.Std.des (Heap ℕ) :=
  { heap with Observable := fun _ _ => False }

end Coins

end SSA.SignatureRestriction
