module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.Model.Thms

/-!
# Moving designated names from fields to indices

Silmaril adapters for Neel Krishnaswami's *ssa-v2* at
`311db28ddf11fee11b2e8cc2f9234134fc68839f`, `lean/SSA/Generic/Syntax/Sig/Des.lean`
and `lean/SSA/Generic/Calculus/{Ref,Conc}/Model.lean`.
See `docs/ssa/ssa-v2/krishnaswami-designations.md`.
-/

@[expose] public section

namespace SSA

open Nom

/-- Split the original four fields into the two independent designations. -/
def Sig.Des.splitEquiv (S : Sig) : S.Des ≃ S.BaseDes × S.ThrDes where
  toFun d := (⟨d.flip, d.loc⟩, ⟨d.tid, d.lck⟩)
  invFun p := ⟨p.1.flip, p.1.loc, p.2.tid, p.2.lck⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- Index an interpretation by its own choice action and location type.
    Both directions copy the observation policy. -/
def Guarded.Ref.Interpretation.indexEquiv :
    Guarded.Ref.Interpretation 𝔸 S W ≃
      (Σ D : S.BaseDes, Designated.Ref.Interpretation 𝔸 D W) where
  toFun I := ⟨⟨I.flip, I.loc⟩,
    { base := I.base, nom := I.nom, pop := I.pop, pop_smul := I.pop_smul,
      ofName := I.ofName, ofName_smul := I.ofName_smul, Observable := I.Observable }⟩
  invFun p :=
    { base := p.2.base, nom := p.2.nom, pop := p.2.pop, pop_smul := p.2.pop_smul,
      loc := p.1.loc, ofName := p.2.ofName, ofName_smul := p.2.ofName_smul,
      flip := p.1.flip, Observable := p.2.Observable }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same change of indices preserves the machine and its two-outcome choice law. -/
def Guarded.Ref.Model.indexEquiv :
    Guarded.Ref.Model 𝔸 S W ≃ (Σ D : S.BaseDes, Designated.Ref.Model 𝔸 D W) where
  toFun M :=
    let p := Guarded.Ref.Interpretation.indexEquiv M.toInterpretation
    ⟨p.1, ⟨p.2, M.mach, M.flip_step⟩⟩
  invFun p := ⟨Guarded.Ref.Interpretation.indexEquiv.symm ⟨p.1, p.2.toInterpretation⟩,
    p.2.mach, p.2.flip_step⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport the name injections, retractions, formulas, meanings and levels together. -/
def Guarded.Ref.ThrModel.indexEquiv (I : Guarded.Ref.Interpretation 𝔸 S W) :
    Guarded.Ref.ThrModel I ≃
      (Σ N : S.ThrDes, Designated.Ref.ThrModel (Guarded.Ref.Interpretation.indexEquiv I).2 N) where
  toFun T := ⟨⟨T.tid, T.lck⟩,
    { tidN := ⟨T.tidN.of, T.tidN.nm, T.tidN.of_smul, T.tidN.nm_smul, T.tidN.nm_of⟩,
      lckN := ⟨T.lckN.of, T.lckN.nm, T.lckN.of_smul, T.lckN.nm_smul, T.lckN.nm_of⟩,
      Fml := T.Fml, nomF := T.nomF, sem := T.sem, sem_smul := T.sem_smul,
      lvl := T.lvl, lvl_smul := T.lvl_smul }⟩
  invFun p :=
    let T := p.2
    { tid := p.1.tid, lck := p.1.lck,
      tidN := ⟨T.tidN.of, T.tidN.nm, T.tidN.of_smul, T.tidN.nm_smul, T.tidN.nm_of⟩,
      lckN := ⟨T.lckN.of, T.lckN.nm, T.lckN.of_smul, T.lckN.nm_smul, T.lckN.nm_of⟩,
      Fml := T.Fml, nomF := T.nomF, sem := T.sem, sem_smul := T.sem_smul,
      lvl := T.lvl, lvl_smul := T.lvl_smul }
  left_inv _ := rfl
  right_inv _ := rfl

end SSA
