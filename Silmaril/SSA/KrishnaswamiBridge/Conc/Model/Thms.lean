module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Ref.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Model.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA.Ref

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- The base type `b` is a type of names, in an interpretation. -/
structure Interpretation.NameTy (J : Interpretation 𝔸 S W) (b : S.Base) where
  /-- a name as an element -/
  of : 𝔸 → J.base b
  /-- the name of an element -/
  nm : J.base b → 𝔸
  of_smul : ∀ (π : FinPerm 𝔸) (a : 𝔸), of (π a) = π • of a
  nm_smul : ∀ (π : FinPerm 𝔸) (x : J.base b), nm (π • x) = π (nm x)
  nm_of : ∀ a, nm (of a) = a

/-- **The names of threads and of locks in an interpretation**: the base types `Tid` and `Lock`,
each a type of names.  With an interpretation this is what the erased calculus with the thread
operations is read in (notes/concurrent/bridge.md 2.5). -/
structure ThrNames (J : Interpretation 𝔸 S W) where
  /-- the base type `Tid` -/
  tid : S.Base
  tidN : Interpretation.NameTy J tid
  /-- the base type `Lock` -/
  lck : S.Base
  lckN : Interpretation.NameTy J lck

namespace Structured

/-- What the model of threads adds to a model: the base types of the ids and of the locks, and
the closed formulas, their meaning and their level. -/
structure ThrModel (I : Model 𝔸 S W) extends ThrNames I.toInterpretation where
  /-- the closed formulas -/
  Fml : Type
  [nomF : Nominal 𝔸 Fml]
  /-- the meaning of a formula: a set of parts with no obligation token -/
  sem : Fml → Set (Part 𝔸 W Fml)
  sem_smul : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- the level of a formula -/
  lvl : Fml → ℕ
  lvl_smul : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ

namespace ThrModel

variable {I : Model 𝔸 S W} (T : ThrModel I)

/-- The designated things of the signature, in a model with its thread model: the action `flip`
and the base type `Loc` of the model, and the base types `Tid` and `Lock` of the thread model. -/
def des : S.Des := ⟨I.flip, I.loc, T.tid, T.lck⟩

end ThrModel

end Structured

/-! ## Silmaril conversions for the existing thread calculus -/

variable {I : ModelD16 𝔸 S W} {b : S.Base}

/-- Read the name operations without the machine. -/
abbrev NameTyD16.toNameTy (N : NameTyD16 I b) : Interpretation.NameTy I.toInterpretation b :=
  ⟨N.of, N.nm, N.of_smul, N.nm_smul, N.nm_of⟩

/-- Use the name operations with any model of this interpretation. -/
abbrev Interpretation.NameTy.forModel (N : Interpretation.NameTy I.toInterpretation b) :
    NameTyD16 I b :=
  ⟨N.of, N.nm, N.of_smul, N.nm_smul, N.nm_of⟩

theorem NameTyD16.forModel_toNameTy (N : NameTyD16 I b) : N.toNameTy.forModel = N := rfl

theorem Interpretation.NameTy.toNameTy_forModel (N : Interpretation.NameTy I.toInterpretation b) :
    (N.forModel (I := I)).toNameTy = N := rfl

/-- Project the two types of names, independently of the formula interpretation. -/
abbrev ThrModelD16.toThrNames (T : ThrModelD16 I) : ThrNames I.toInterpretation :=
  ⟨T.tid, T.tidN.toNameTy, T.lck, T.lckN.toNameTy⟩

abbrev ThrModelD16.structured (T : ThrModelD16 I) : Structured.ThrModel I.structured where
  toThrNames := T.toThrNames
  Fml := T.Fml
  nomF := T.nomF
  sem := T.sem
  sem_smul := T.sem_smul
  lvl := T.lvl
  lvl_smul := T.lvl_smul

abbrev Structured.ThrModel.flat {J : Structured.Model 𝔸 S W} (T : Structured.ThrModel J) :
    ThrModelD16 J.flat where
  Fml := T.Fml
  nomF := T.nomF
  sem := T.sem
  sem_smul := T.sem_smul
  lvl := T.lvl
  lvl_smul := T.lvl_smul
  tid := T.tid
  tidN := T.tidN.forModel (I := J.flat)
  lck := T.lck
  lckN := T.lckN.forModel (I := J.flat)

/-- The same designations at the flat model. -/
abbrev ThrModelD16.des (T : ThrModelD16 I) : S.Des := T.structured.des

theorem ThrModelD16.flat_structured (T : ThrModelD16 I) : T.structured.flat = T := rfl

theorem Structured.ThrModel.structured_flat {J : Structured.Model 𝔸 S W}
    (T : Structured.ThrModel J) : T.flat.structured = T := rfl

/-- Interpret formulas for an existing model with the chosen thread and lock names. -/
abbrev ThrModelD16.ofNames (N : ThrNames I.toInterpretation) (Fml : Type) [Nominal 𝔸 Fml]
    (sem : Fml → Set (Part 𝔸 W Fml))
    (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (lvl : Fml → ℕ) (hl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ) :
    ThrModelD16 I :=
  (Structured.ThrModel.mk (I := I.structured) N Fml sem hs lvl hl).flat

end SSA.Ref
