module

public import Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Thms

/-! Eliminate the local link from the first numbered-exit comparison. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined

open CategoryTheory Logic.Institution CalculusInstitution
open _root_.SSA (Sig)
open Calculi.SSABridge (context)

universe u
variable (P : Presentation) {S T : Sig}

theorem typed (e : Target P S) :
    let y := e.down.val
    let ok := fun r : Region S =>
      r.HasType (context y.judgment.1).toList (context y.judgment.2).toList ∧
        r.Scoped y.judgment.2.length y.judgment.1.length
    ok y.lhs ∧ ok y.rhs := by
  obtain ⟨p, rfl⟩ := onto P S e
  exact ⟨mapped_typed p.link (P.nest p.equation.lhs).tr, mapped_typed p.link (P.nest p.equation.rhs).tr⟩

def inline (p : Sentence P.native S) : Target P S :=
  ⟨⟨relabel p.link ⟨p.equation.judgment, p.equation.lhs.val, p.equation.rhs.val⟩, by
    obtain ⟨X, f, j, ⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩ := p
    exact ⟨⟨X, f, ⟨j, a, b⟩⟩, rfl⟩⟩⟩

theorem inline_map (f : SigMap S T) (p : Sentence P.native S) :
    inline P (p.map f) = map P f (inline P p) :=
  congrArg ULift.up (Subtype.ext (relabel_comp p.link f _))

theorem inline_iff (M : Model.{u} S) (p : Sentence P.native S) :
    test P M (inline P p) ↔ (P.target.room S).Sat M p := by
  obtain ⟨X, f, j, ⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩ := p
  exact (adequate f M (P.nest a).tr (P.nest b).tr).trans (P.adequate _ a b).symm

def inlining : Inst.CoHom P.target.{u}.inst ⟨_, (target.{u} P).toRoomFunctor⟩ :=
  ⟨𝟭 Sig, { app := fun _ => ⟨inline P, 𝟭 _, inline_iff P⟩
            naturality := fun _ _ f => Room.hom_ext (funext (inline_map P f)) rfl }⟩

theorem chain : (P.raw.{u}).comp (inlining P) = raw P := rfl

theorem modelIso {M N : Model.{u} S} (h : Freyd.ModelIso M N) (e : Target P S) :
    test P N e ↔ test P M e := by
  obtain ⟨p, rfl⟩ := onto P S e
  rw [test_compile, test_compile]
  exact (h.restrict p.link).label_iff (P.nest p.equation.lhs).tr (P.nest p.equation.rhs).tr

theorem entails_iff (premises : Set (Sentence P.language S)) (p : Sentence P.language S) :
    (P.source.{u}.room S).Entails premises p ↔
      ((target.{u} P).room S).Entails (compile P '' premises) (compile P p) :=
  Corridor.entails_map_iff ((raw P).ρ.app S) (fun M => ⟨M, rfl⟩) premises p

/-- Forget the local link as well as intermediate annotations. -/
theorem class_eq (p q : Sentence P.language S) :
    Image.classOf (compilation P) p = Image.classOf (compilation P) q ↔ spell P p = spell P q :=
  (Image.class_eq (compilation P) p q).trans
    ⟨fun h => congrArg (fun e => e.down.val) h, fun h => congrArg ULift.up (Subtype.ext h)⟩

end Silmaril.SSA.CompiledInstitution.Exits.Inlined
