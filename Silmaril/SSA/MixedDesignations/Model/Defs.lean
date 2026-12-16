module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Model.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Ref.Model.Thms

/-! Neel Krishnaswami's base designation (ssa-v2, 311db28d).
The state algebra is fixed. In particular, packing must copy
the observation policy on that algebra. -/

@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.Designated.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes}

/-- Put the two designated fields back in the interpretation. -/
abbrev pack (I : Interpretation 𝔸 B W) : Guarded.Ref.Interpretation 𝔸 S W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  loc := B.loc
  ofName := I.ofName
  ofName_smul := I.ofName_smul
  flip := B.flip
  Observable := I.Observable

abbrev baseDes (I : Guarded.Ref.Interpretation 𝔸 S W) : S.BaseDes := ⟨I.flip, I.loc⟩

/-- Make the base designation a parameter without changing the policy. -/
abbrev unpack (I : Guarded.Ref.Interpretation 𝔸 S W) : Interpretation 𝔸 (baseDes I) W where
  base := I.base
  nom := I.nom
  pop := I.pop
  pop_smul := I.pop_smul
  ofName := I.ofName
  ofName_smul := I.ofName_smul
  Observable := I.Observable

theorem pack_unpack (I : Guarded.Ref.Interpretation 𝔸 S W) : pack (unpack I) = I := rfl

theorem unpack_pack (I : Interpretation 𝔸 B W) : unpack (pack I) = I := rfl

theorem pack_observable (I : Interpretation 𝔸 B W) : (pack I).Observable = I.Observable := rfl

end Silmaril.SSA.MixedDesignations
