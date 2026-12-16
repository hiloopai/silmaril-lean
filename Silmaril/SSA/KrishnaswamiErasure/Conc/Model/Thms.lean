module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Model.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {W : Type} [NomSepAlg 𝔸 W]

/-- The names of ids and of locks, over an interpretation and the designated names `𝒩` of the
thread layer: the base types `𝒩.tid` and `𝒩.lck` are types of names.  It has no formula and no
machine: it is the interpretation with the names (notes/concurrent/bridge.md 2.5). -/
structure ThrNames (I : Interpretation 𝔸 𝒟 W) (𝒩 : S.ThrDes) where
  /-- the base type `Tid` is a type of names -/
  tidN : NameTy I 𝒩.tid
  /-- the base type `Lock` is a type of names -/
  lckN : NameTy I 𝒩.lck

/-- What the model of threads adds to an interpretation, over the designated names `𝒩` of the
thread layer: the names of the ids and of the locks (`ThrNames I 𝒩`), and the closed formulas,
their meaning and their level. -/
structure NamedThrModel (I : Interpretation 𝔸 𝒟 W) (𝒩 : S.ThrDes) extends ThrNames I 𝒩 where
  /-- the closed formulas -/
  Fml : Type
  [nomF : Nominal 𝔸 Fml]
  /-- the meaning of a formula: a set of parts with no obligation token -/
  sem : Fml → Set (Part 𝔸 W Fml)
  sem_smul : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- the level of a formula -/
  lvl : Fml → ℕ
  lvl_smul : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ

/-! ## Silmaril conversions to the indexed calculus -/

variable {I : Interpretation 𝔸 𝒟 W} {𝒩 : S.ThrDes}

/-- Retain only the name interpretations. -/
abbrev ThrModel.toThrNames (T : ThrModel I 𝒩) : ThrNames I 𝒩 := ⟨T.tidN, T.lckN⟩

/-- Pair the name interpretations with the existing formula data. -/
abbrev ThrModel.groupNames (T : ThrModel I 𝒩) : NamedThrModel I 𝒩 where
  toThrNames := T.toThrNames
  Fml := T.Fml
  nomF := T.nomF
  sem := T.sem
  sem_smul := T.sem_smul
  lvl := T.lvl
  lvl_smul := T.lvl_smul

/-- Recover the thread model used to index the calculus. -/
abbrev NamedThrModel.flat (T : NamedThrModel I 𝒩) : ThrModel I 𝒩 where
  tidN := T.tidN
  lckN := T.lckN
  Fml := T.Fml
  nomF := T.nomF
  sem := T.sem
  sem_smul := T.sem_smul
  lvl := T.lvl
  lvl_smul := T.lvl_smul

/-- The constructor with a names parent, returning the existing model type. -/
abbrev ThrModel.ofNames (N : ThrNames I 𝒩) (Fml : Type) [Nominal 𝔸 Fml] :=
  fun sem sem_smul lvl lvl_smul =>
    (NamedThrModel.mk N Fml sem sem_smul lvl lvl_smul).flat

theorem ThrModel.flat_groupNames (T : ThrModel I 𝒩) : T.groupNames.flat = T := rfl

theorem NamedThrModel.groupNames_flat (T : NamedThrModel I 𝒩) : T.flat.groupNames = T := rfl

end SSA.Designated.Ref
