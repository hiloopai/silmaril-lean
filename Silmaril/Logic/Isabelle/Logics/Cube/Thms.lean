module

public import Silmaril.Logic.Isabelle.Logics.Cube.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.Cube.Separation

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Cube

open Silmaril.Calculi.LambdaCube CategoryTheory Institution

universe u

theorem presentation_ne_bot (c : Corner) (p : Profile) : presentation c p ≠ ⊥ :=
  Ground.rules_ne_bot sentence (Step.start (c := c) (p := p))

theorem derives_iff (c : Corner) (p : Profile) (H : List Judgment) (j : Judgment) :
    (system c p).derives H j ↔ proves c p H j :=
  Ground.derives_iff _ _ _ _

noncomputable def fragmentIso (c : Corner) (p : Profile) :
    Ground.native.{u} (system c p) ≅ Ground.fragment.{u} (system c p) code :=
  Ground.fragmentIso _ _

theorem locallySound (c : Corner) (p : Profile) : (system c p).LocallySound (sat c p) :=
  Proofs.Logic.Isabelle.Logics.Cube.locallySound c p

/-- Exact β-convertibility, including under binders and in annotations. -/
theorem beta_iff (c : Corner) (p : Profile) (t u : Term) :
    proves c p [] (.beta t u) ↔ Pseudo.Conv t u :=
  (derives_iff c p _ _).symm.trans
    ⟨Proofs.Logic.Isabelle.Logics.Cube.sound, Proofs.Logic.Isabelle.Logics.Cube.conversion⟩

/-- All open native typing and typed equations at all eight corners. -/
theorem pts_iff (c : Corner) (j : PTSJudgment) :
    j.Derivable c ↔ proves c .typed [] (ofPTS j) :=
  (Proofs.Logic.Isabelle.Logics.Cube.pts_iff c j).trans (derives_iff c .typed [] _)

theorem pts_derives {c : Corner} (p : Profile) {j : PTSJudgment} (h : j.Derivable c) :
    (system c p).derives [] (ofPTS j) :=
  (inclusion (le_refl c) (p := .typed) (q := p) (by simp)).derives
    ((Proofs.Logic.Isabelle.Logics.Cube.pts_iff c j).1 h)

theorem pts_source {c : Corner} {j : PTSJudgment} (h : j.Derivable c) :
    proves c .source [] (ofPTS j) :=
  (derives_iff c .source [] _).1 (pts_derives .source h)

/-- A concrete Pure model, including a countermodel to every non-derivable
native PTS judgment in the guarded profile. -/
noncomputable def witness (c : Corner) (p : Profile) :=
  Ground.expand.{u} (system c p) code (Ground.theoryOf (locallySound c p) ())

theorem witness_iff (c : Corner) (p : Profile) (j : Judgment) :
    ((rooms.{u} (presentation c p)).obj Ground.signature).Sat (witness c p) (sentence j) ↔
      sat c p () j :=
  Ground.concrete_iff code (locallySound c p) () j

theorem witness_pts_iff (c : Corner) (j : PTSJudgment) :
    ((rooms.{u} (presentation c .typed)).obj Ground.signature).Sat
      (witness c .typed) (sentence (ofPTS j)) ↔ j.Derivable c := by
  rw [witness_iff]
  cases j <;> simp [ofPTS, sat, PTSJudgment.Derivable, and_assoc]

/-- Use the existing cube institution with rule-closed theories as models. -/
def semantics (c : Corner) (p : Profile) : Semantics c where
  Model := Discrete (ULift.{1} (Syntactic.Theory (Ground.nativeER (system c p))))
  sat M j := ofPTS j ∈ M.as.down.sentences
  sound h M := M.as.down.closed _ ⟨[], by simp, pts_derives p h⟩

/-- The extra judgment is forgotten on the model side. -/
def toGround (c : Corner) (p : Profile) :
    Inst.CoHom (semantics c p).inst (Ground.native.{0} (system c p)) where
  Φ := 𝟭 _
  ρ := Discrete.natTrans fun _ => ⟨ofPTS, 𝟭 _, fun _ _ => Iff.rfl⟩

def fromPTS (c : Corner) (p : Profile) :
    Inst.CoHom (semantics c p).inst (institution.{0} c p) :=
  (toGround c p).comp (Ground.fromNative (system c p) code)

theorem fromPTS_expansive (c : Corner) (p : Profile) : (fromPTS c p).ModelExpansive :=
  fun S M => Ground.modelExpansive (system c p) code S M

/-- Rewriting the subject, as permitted by Isabelle's meta-equality, is
strictly stronger than PTS conversion, even in the empty context. -/
theorem expansion_source (c : Corner) : proves c .source [] (.typing [] expansion (.sort .box)) :=
  (derives_iff c .source [] _).1 (Proofs.Logic.Isabelle.Logics.Cube.expansion_source c)

theorem expansion_not_typed (c : Corner) (A : Term) : ¬ proves c .typed [] (.typing [] expansion A) :=
  fun h => Proofs.Logic.Isabelle.Logics.Cube.expansion_not_typed c A
    ((pts_iff c (.typing [] expansion A)).2 h)

theorem identity_L2 : proves .systemF .source []
    (.typing [] Corner.polymorphicIdentity Corner.polymorphicIdentityType) :=
  pts_source (j := .typing [] _ _) Corner.systemF_identity

theorem identity_type_not_base :
    ¬ proves .stlc .typed [] (.typing [] Corner.polymorphicIdentityType (.sort .star)) :=
  fun h => Proofs.Logic.Isabelle.Logics.Cube.stlc_no_identity_type
    ((pts_iff .stlc (.typing [] _ _)).2 h)

end Silmaril.Logic.Isabelle.Logics.Cube
