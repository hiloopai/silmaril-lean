module

public import Silmaril.Calculi.Forth.Variants.Semantics.Thms
public import Silmaril.Calculi.Forth.Denotation.Relational.Defs

/-! # Every relational system is an indexed powerset interpreter -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants.Dialect

open CategoryTheory Institution Silmaril.Logic.Institution

/-- Reify all permitted primitive replies, without a determinism or
enumerability requirement. -/
def powerset (t : System) : Dialect SetM :=
  ⟨t.sig, t.World, t.rules, Denotation.relational t.spec⟩

def powersetModel {X : Alphabet} (M : Model X System.sig) : Model X (sig (m := SetM)) :=
  ⟨powerset M.target, M.names⟩

@[simp] theorem model_powerset {X : Alphabet} (M : Model X System.sig) :
    model Denotation.support (powersetModel M) = M := rfl

@[simp] theorem powerset_model {X : Alphabet} (M : Model X (sig (m := SetM))) :
    powersetModel (model Denotation.support M) = M := rfl

def fromFinite : Inst.Hom finiteInstitution (indexedInstitution Denotation.support) where
  Φ := 𝟭 Alphabet
  η.app _ := ⟨id, Discrete.functor (fun M => Discrete.mk (powersetModel M)),
    fun M φ => (sat_model Denotation.support (powersetModel M.as) φ).symm⟩
  η.naturality _ _ _ := Corridor.ext rfl (Discrete.functor_ext fun _ => rfl)

/-- For finite may observations of *all* terminating replies, indexed
powerset interpreters and the operational institution are isomorphic. -/
def powersetIso : Iso (C := Ins) (indexedInstitution Denotation.support) finiteInstitution where
  hom := toFinite Denotation.support
  inv := fromFinite
  hom_inv_id := by rfl
  inv_hom_id := by rfl

end Silmaril.Calculi.Forth.Variants.Dialect
