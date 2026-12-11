module

public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

/-! # Translate the saved body of a public Lem definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Value
open Core Elaboration

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File} {k : Key} {s : Scheme}
  {b : Build t reg w fs} (v : Value b k s) (h : (b.world.bodyAt v.key).isSome)

/-- Recover the installed body at the exported scheme. Both lookups
carry the same canonical key, so their schemes must be equal. -/
def saved : Body b.world.frag s :=
  let a := (b.world.bodyAt v.key).get h
  have eq : a.scheme = s := (Sigma.mk.inj (Option.some.inj (a.found.symm.trans v.found))).1
  eq ▸ a.term

theorem saved_eq (δ : TyEnv s.arity) :
    @Term.value _ w.types _ _ (b.world.runtimeAt b.files.extension.types_eq) (v.saved h) δ = v.apply δ := by
  let a := (b.world.bodyAt v.key).get h
  have eq : a.scheme = s := (Sigma.mk.inj (Option.some.inj (a.found.symm.trans v.found))).1
  exact (v.apply_saved a _ (Sigma.ext eq (eqRec_heq eq a.term).symm) δ).symm

/-- Read the closed body, including its conditionals, as a conservative
definition in the generated HOL4 family. -/
noncomputable def readHOL4 (V : HOL4.FromLem.Family.Vocabulary s.arity) (stem : String) (δ : TyEnv s.arity) :
    @Val _ w.types δ s.body :=
  HOL4.FromLem.Family.read V (v.saved h) stem (b.world.runtimeAt b.files.extension.types_eq) δ

theorem readHOL4_eq (V : HOL4.FromLem.Family.Vocabulary s.arity) (stem : String) (δ : TyEnv s.arity) :
    v.readHOL4 h V stem δ = v.apply δ :=
  (HOL4.FromLem.Family.read_eq ..).trans (v.saved_eq h δ)

/-- Read the checked body in the induced Isabelle/HOL frame. Convert even
function spaces back to the prepared carriers before applying arguments. -/
noncomputable def readIsabelle (δ : TyEnv s.arity) : @Val _ w.types δ s.body :=
  (ToIsabelle.nativeEquiv w.types δ s.body).symm
    (ToIsabelle.value (ToIsabelle.encodeTable (b.world.runtimeAt b.files.extension.types_eq)) (v.saved h) δ)

theorem readIsabelle_eq (δ : TyEnv s.arity) : v.readIsabelle h δ = v.apply δ := by
  rw [readIsabelle, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, saved_eq, Equiv.symm_apply_apply]

end Silmaril.Logic.Lem.Shallow.Value
