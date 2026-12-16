module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Linked

/-! # Linked institution comparisons beyond the pure image -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational.Linked

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.MLIR.Institution (Model reductFunctor Syntax.Context)
open Silmaril.SSA.CalculusInstitution (Language Semantics)

variable {S T : Vocabulary}

/-- All native linked region equations, interpreted in the standard models. -/
def room (S : Vocabulary) : Room.{1,1,1} where
  Sen := (semantics.room (nativeSignatures.obj S)).Sen
  Mod := Cat.of (Discrete (Model S))
  Sat M e := (semantics.room (nativeSignatures.obj S)).Sat (model M.as) e

def institution : Vocabulary ⥤ Room.{1,1,1} where
  obj := room
  map f := ⟨(semantics.institution.map (nativeSignatures.map f)).sen, reductFunctor f,
    fun M e => (semantics.satisfaction (nativeSignatures.map f) (model M.as) e).trans
      (iff_of_eq (congrArg (fun N => (semantics.room _).Sat N e) (model_reduct f M.as)))⟩
  map_id S := by
    have h := congrArg Corridor.sen ((nativeSignatures ⋙ semantics.institution).map_id S)
    exact Room.hom_ext h (Silmaril.MLIR.Institution.reductFunctor_id S)
  map_comp f g := by
    have h := congrArg Corridor.sen ((nativeSignatures ⋙ semantics.institution).map_comp f g)
    exact Room.hom_ext h (Silmaril.MLIR.Institution.reductFunctor_comp f g)

/-- Model expansion and import of arbitrary native equations along
the actual SSA signature functor. -/
def morphism : Inst.Hom ⟨_, institution⟩ semantics.inst where
  Φ := nativeSignatures
  η.app S := ⟨id, Discrete.functor (fun M : Model S => model M), fun _ _ => Iff.rfl⟩
  η.naturality _ T f := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun (M : Discrete (Model T)) =>
    model_reduct f M.as))

/-- Present isolated MLIR with explicit imports, using the existing
calculus institution's syntax of local judgments and links. -/
def language : Language Vocabulary where
  Judgment S := Syntax.Context S × Syntax.Context S
  Term {S} j := Silmaril.MLIR.Institution.Block S j.1.ty j.2.ty

def source : Semantics language where
  models := modelFunctor (Silmaril.MLIR.Institution.institution (withRegions := true))
  Den M j := Silmaril.MLIR.Institution.Assignment M.as.carrier j.1.ty →
    Silmaril.MLIR.Institution.Assignment M.as.carrier j.2.ty
  eval M _ b := Observable.run M.as b

def localEquation (e : Silmaril.SSA.CalculusInstitution.Equation language S) :
    Silmaril.MLIR.Institution.Equation S :=
  ⟨_, _, e.judgment.1.ty, e.judgment.2.ty, e.lhs, e.rhs⟩

def translate (p : Silmaril.SSA.CalculusInstitution.Sentence language S) : (room S).Sen :=
  ⟨_, nativeSignatures.map p.link, compile (localEquation p.equation)⟩

theorem translate_sat (M : Model S) (p : Silmaril.SSA.CalculusInstitution.Sentence language S) :
    (room S).Sat ⟨M⟩ (translate p) ↔ (source.room S).Sat ⟨M⟩ p :=
  ((satisfaction p.link M _).trans (Silmaril.MLIR.Institution.satisfaction p.link M _)).trans
    ⟨fun h => funext fun x => funext (h x), fun h x => congrFun (congrFun h x)⟩

def inclusion : source.institution ⟶ institution where
  app _ := ⟨translate, 𝟭 _, fun M => translate_sat M.as⟩
  naturality _ _ f := Room.hom_ext (funext fun p =>
    congrArg (fun k => Silmaril.SSA.CalculusInstitution.Sentence.mk _ k (compile (localEquation p.equation)))
      (nativeSignatures.map_comp p.link f)) rfl

end SSA.Indexed.MLIR.Regions.Relational.Linked
