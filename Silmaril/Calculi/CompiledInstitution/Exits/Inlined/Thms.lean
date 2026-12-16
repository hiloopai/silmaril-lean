module

public import Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Relabel

/-!
# Compiled numbered exits with the vocabulary link eliminated

The kernel retains only the ambient judgment and the two emitted
regions with their instructions relabeled. The target does not store
a local signature, link, graph or dominance derivation.
-/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined

open CategoryTheory Logic.Institution CalculusInstitution
open _root_.SSA (Sig)
open Calculi.SSABridge (context)

universe u
variable {S T U : Sig}

/-- Exact syntax at the ambient signature. -/
structure Code (S : Sig) where
  judgment : Interface S
  lhs : Region S
  rhs : Region S

def relabel (f : SigMap S T) (e : Code S) : Code T :=
  ⟨(f.ctx e.judgment.1, f.ctx e.judgment.2), e.lhs.mapInstr (opcode f), e.rhs.mapInstr (opcode f)⟩

theorem relabel_id (e : Code S) : relabel (SigMap.identity S) e = e := by
  have h : opcode (SigMap.identity S) = id := funext fun x => by cases x <;> rfl
  simp [relabel, h]

theorem relabel_comp (f : SigMap S T) (g : SigMap T U) (e : Code S) :
    relabel (f.comp g) e = relabel g (relabel f e) := by
  have h : opcode (f.comp g) = opcode g ∘ opcode f := funext fun x => by cases x <;> rfl
  simp [relabel, h, SigMap.ctx_comp]

variable (P : Presentation)

def spell (p : Sentence P.language S) : Code S :=
  relabel p.link ⟨p.equation.judgment, P.emit p.equation.lhs, P.emit p.equation.rhs⟩

theorem spell_native (e : Equation P.language S) :
    spell P e.native = ⟨e.judgment, P.emit e.lhs, P.emit e.rhs⟩ := relabel_id _

theorem spell_map (f : SigMap S T) (p : Sentence P.language S) :
    spell P (p.map f) = relabel f (spell P p) := relabel_comp p.link f _

/-- Both operands must be emitted through a common local judgment and link. -/
def image (S : Sig) : Set (Code S) := Set.range (spell P (S := S))

/-- Match the universe of linked sentences. The lift adds no data. -/
abbrev Target (S : Sig) := ULift.{1} (image P S)

def compile (p : Sentence P.language S) : Target P S := ⟨⟨spell P p, p, rfl⟩⟩

theorem onto (S : Sig) : Function.Surjective (compile P (S := S)) := by
  rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩

def map (f : SigMap S T) (y : Target P S) : Target P T :=
  ⟨⟨relabel f y.down.val, by
    obtain ⟨p, hp⟩ := y.down.property
    exact ⟨p.map f, (spell_map P f p).trans (congrArg (relabel f) hp)⟩⟩⟩

theorem natural (f : SigMap S T) (p : Sentence P.language S) :
    compile P (p.map f) = map P f (compile P p) :=
  congrArg ULift.up (Subtype.ext (spell_map P f p))

def sentences : Sig ⥤ Type 1 where
  obj := Target P
  map f := ↾(map P f)
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro e
    exact congrArg ULift.up (Subtype.ext (relabel_id e.down.val))
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro e
    exact congrArg ULift.up (Subtype.ext (relabel_comp f g e.down.val))

/-- View the existing linked source as a classic institution. -/
def linked : ClassicInstitution Sig where
  Sen := { obj := Sentence P.language
           map f := ↾(Sentence.map f)
           map_id _ := ConcreteCategory.hom_ext _ _ Sentence.map_id
           map_comp f g := ConcreteCategory.hom_ext _ _ (Sentence.map_comp f g) }
  Mod := models.{u}
  Sat S := (P.source.room S).Sat
  satisfaction := P.source.satisfaction

def compilation : (linked.{0} P).Sen ⟶ sentences P where
  app _ := ↾(compile P)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (natural P f)

def test (M : Model.{u} S) (e : Target P S) : Prop :=
  let y := e.down.val
  returns M y.judgment.1 y.lhs = returns M y.judgment.1 y.rhs

theorem test_compile (M : Model.{u} S) (p : Sentence P.language S) :
    test P M (compile P p) ↔ (P.source.room S).Sat M p :=
  adequate p.link M (P.nest p.equation.lhs).tr (P.nest p.equation.rhs).tr

def quotient : ClassicInstitution Sig :=
  Image.quotient (linked.{u} P) (compilation P) (fun _ => test P) (fun _ => test_compile P)

def target : ClassicInstitution Sig :=
  Image.target (linked.{u} P) (compilation P) (fun _ => test P) (fun _ => test_compile P) (onto P)

theorem satisfaction (f : SigMap S T) (M : Model.{u} T) (e : Target P S) :
    test P M (map P f e) ↔ test P (M.restrict f) e :=
  (target P).satisfaction f M e

def raw : Inst.CoHom P.source.{u}.inst ⟨_, (target.{u} P).toRoomFunctor⟩ :=
  ⟨𝟭 Sig, { app := fun _ => ⟨compile P, 𝟭 _, test_compile P⟩
            naturality := fun _ _ f => Room.hom_ext (funext (natural P f)) rfl }⟩

noncomputable def iso : (quotient.{u} P).toRoomFunctor ≅ (target.{u} P).toRoomFunctor :=
  Image.iso (linked.{u} P) (compilation P) (fun _ => test P) (fun _ => test_compile P) (onto P)

noncomputable def institutions :
    (show CoIns from ⟨_, (quotient.{u} P).toRoomFunctor⟩) ≅
    (show CoIns from ⟨_, (target.{u} P).toRoomFunctor⟩) :=
  IndexedProducts.coInsIso (iso P)

end Silmaril.SSA.CompiledInstitution.Exits.Inlined
