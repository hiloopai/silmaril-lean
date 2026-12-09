module

public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Institution.Defs
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Separation.DependentRequestTree.Native.OpenOperands.Step.Silent.Dispatch.Product.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Institution.Relabel

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.Institution

open CategoryTheory
open Silmaril.Logic.Institution (Room Inst)
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.Institution.Observational (lambdaSSA)
open Shape.Category.FiniteIteration.CFG.Dependent.Native (withExitUB)
open Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch (CodedEntry CodedModel)
open Shape.Category.FiniteIteration.Syntax (StatePrimitives)

universe s

local notation "Ty" => Shape.Category.FiniteIteration.Syntax.Ty

variable {ε : Type} {P Q U : InstrSig Ty ε} {A : Ty} {L : List Ty}

/-- The typed reduct agrees with the reduct of the existing stateful
observation record on all three primitive relations. -/
theorem raw_reduct (f : P ⟶ Q) (M : CodedModel.{0,s} Q.Instr A) :
    (reduct f M).raw = M.raw.relabelReduct f.instr :=
  Proofs.raw_reduct f M.handler _

theorem observations_map (f : P ⟶ Q) (M : CodedModel.{0,s} Q.Instr A)
    (e : CodedEntry P.Instr A L) :
    M.observations (mapEntry f e) = (reduct f M).observations e :=
  Proofs.satisfaction f M e

/-- The signature translation preserves and reflects satisfaction of
decorated sentences, with separate endpoint decoders. -/
theorem satisfaction (f : P ⟶ Q) (M : CodedModel.{0,s} Q.Instr A)
    (φ : Sentence (CodedEntry P.Instr A L)) :
    M.Sat (φ.map (mapEntry f)) ↔ (reduct f M).Sat φ := by
  cases φ <;> simp only [Sentence.map, CodedModel.Sat, Sentence.Holds, observations_map]

@[simp] theorem mapEntry_id (e : CodedEntry P.Instr A L) : mapEntry (𝟙 P) e = e := by
  cases e
  simp [mapEntry, Proofs.map_id]

theorem mapEntry_comp (f : P ⟶ Q) (g : Q ⟶ U) (e : CodedEntry P.Instr A L) :
    mapEntry (f ≫ g) e = mapEntry g (mapEntry f e) := by
  cases e with
  | mk capture decode r =>
    exact congrArg (CodedEntry.mk capture decode)
      (Proofs.map_comp f.instr g.instr r (preservesTypes f) (preservesTypes g) (preservesTypes (f ≫ g))).symm

@[expose] def reductFunctor (f : P ⟶ Q) : (room.{s} A L Q).Mod ⥤ (room.{s} A L P).Mod :=
  Discrete.functor fun M => Discrete.mk (reduct f M)

@[expose] def corridor (f : P ⟶ Q) : room.{s} A L P ⟶ room.{s} A L Q where
  sen φ := φ.map (mapEntry f)
  mod := reductFunctor f
  sat M φ := satisfaction f M.as φ

/-- Identity capture decoding and forwarding exits recover satisfaction
in the installed native LambdaSSA observation room at the same model. -/
theorem forwarding_sat_iff (M : CodedModel.{0,s} P.Instr A)
    (r t : Shape.Category.FiniteIteration.CFG.Dependent.Native.Typed P.Instr [A] L) :
    (room.{s} A L P).Sat (Discrete.mk M)
      (.le ⟨A, id, withExitUB r (fun _ => false)⟩ ⟨A, id, withExitUB t (fun _ => false)⟩) ↔
    ((lambdaSSA.{0,0,s} P.Instr L.length).room 1).Sat (Discrete.mk M.raw)
      (.le ⟨r.val, r.property.scoped⟩ ⟨t.val, t.property.scoped⟩) :=
  M.sat_native_iff r t

/-- The existing fixed-type, fixed-effect instruction category acts on the
decorated rooms at each exact caller and ordered exit interface. -/
@[expose] def roomFunctor (A : Ty) (L : List Ty) : InstrSig Ty ε ⥤ Room.{0,s + 1,s + 1} where
  obj := room A L
  map := corridor
  map_id P := by
    apply Room.hom_ext
    · funext φ
      change φ.map (mapEntry (𝟙 P)) = φ
      cases φ <;> simp only [Sentence.map, mapEntry_id]
    · exact CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (show reduct (𝟙 P) M.as = M.as from rfl))
  map_comp f g := by
    apply Room.hom_ext
    · funext φ
      change φ.map (mapEntry (f ≫ g)) = (φ.map (mapEntry f)).map (mapEntry g)
      cases φ <;> simp only [Sentence.map, mapEntry_comp]
    · exact CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (Proofs.reduct_comp f g M.as))

@[expose] def institution (ε : Type) (A : Ty) (L : List Ty) : Inst.{1,0,0,s + 1,s + 1} :=
  ⟨InstrSig Ty ε, roomFunctor A L⟩

end Silmaril.Isotope.LambdaSSA.UB.Overlay.Institution
