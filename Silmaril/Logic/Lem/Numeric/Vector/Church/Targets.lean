module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Primitives
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Vector.Church.Primitives

/-! # Realizing the entire vector signature from translated closed terms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core (Model TypeModel TyEnv Term Val)
open HOL4.FromLem.Family (Vocabulary read)

variable (T U : TypeModel) {s : Core.Scheme} (c : Sym s) (δ : TyEnv s.arity)

theorem observe_body :
    letI := U
    observe T U c δ ((body c).value (noGlobals U) δ) = model T s c δ :=
  Proofs.observe_body T U c δ

variable {n : Nat} {a : Core.Ty n}

/-- Decode a closed Isabelle term at the carrier of its Core type. -/
noncomputable def readIsabelle (t : Term pure Fin.elim0 a) (δ : TyEnv n) : @Val _ U δ a :=
  letI := U
  (ToIsabelle.nativeEquiv U δ a).symm (ToIsabelle.value (ToIsabelle.encodeTable (noGlobals U)) t δ)

theorem readIsabelle_eq (t : Term pure Fin.elim0 a) (δ : TyEnv n) :
    letI := U
    readIsabelle U t δ = t.value (noGlobals U) δ := by
  let _ := U
  rw [readIsabelle, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]

/-- Each HOL4 symbol gets a fresh definition in its own translated layout. -/
noncomputable def hol4Model (v : ∀ n, Vocabulary n) : @Model (types T) fragment :=
  letI := U
  fun _ c δ => observe T U c δ (read (v _) (body c) "vector" (noGlobals U) δ)

noncomputable def isabelleModel : @Model (types T) fragment :=
  fun _ c δ => observe T U c δ (readIsabelle U (body c) δ)

theorem hol4Model_eq (v : ∀ n, Vocabulary n) : hol4Model T U v = model T := by
  let _ := U
  funext s c δ
  exact (congrArg (observe T U c δ) (HOL4.FromLem.Family.read_eq _ _ _ _ _)).trans (observe_body T U c δ)

theorem isabelleModel_eq : isabelleModel T U = model T := by
  funext s c δ
  exact (congrArg (observe T U c δ) (readIsabelle_eq U _ _)).trans (observe_body T U c δ)

end Silmaril.Logic.Lem.Numeric.Vector.Church
