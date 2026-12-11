module

public import Silmaril.Logic.Lem.Development.Targets.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.History

/-! # Compiling the ordinary definitions and claims of a linked development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Development.Target
open Core
open Elaboration (Build Extension Key World)
open Standard.VerifiedTargets (Imports restore)
open Silmaril.Inst (Comorphism)

universe u v u' v'
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Comorphism Core.institution B}

/-- Defining equations constrain models. Selected source claims remain proof obligations. -/
structure Compilation (α : Type) where
  equations : List (Key × α)
  goals : List (Elaboration.Job × α)

namespace Compilation

/-- Emit each original definition once. Relink both sides into the
final fragment before allocating any component-local slots. -/
def equationsInto {w z : World} {G : Fragment} {α : Type}
    (emit : ∀ {n d} {Γ : Ctx n d} {a}, Term G Γ a → Term G Γ a → α)
    (e : Extension w z) (f : Hom z.frag G) : List (Key × α) :=
  match e with
  | .id .. | .note .. | .replace .. | .install .. => []
  | .add _ k s t .. =>
    let lhs := Indreln.Binders.global (F := w.frag.sum (Elaboration.single s)) (Sum.inr Elaboration.Single.fresh)
    [(k, emit (lhs.map f) ((t.map Hom.left).map f))]
  | .comp a b => equationsInto emit a (b.hom.comp f) ++ equationsInto emit b f

/-- Syntax only. No model or decision procedure for truth is needed. -/
def compile {t reg w fs} (b : Build t reg w fs) {α : Type}
    (emit : ∀ {n d} {Γ : Ctx n d} {a}, Term b.world.frag Γ a → Term b.world.frag Γ a → α)
    (translate : Sentence b.world.frag → α) : Compilation α :=
  ⟨equationsInto emit b.files.extension (.id _), b.obligations.map fun q => (q.job, translate q.sentence)⟩

end Compilation

/-- Extend a sentence compiler with equality at arbitrary result types.
No equality symbol in the source vocabulary is required. -/
structure EquationCompiler (c : Comorphism Core.institution B) where
  emit : ∀ {F n d} {Γ : Ctx n d} {a}, Term F Γ a → Term F Γ a → B.Sen (c.sig F)
  sat : ∀ {F n d} {Γ : Ctx n d} {a} (N : B.Mod (c.sig F)) (x y : Term F Γ a),
    (B.I.obj (c.sig F)).Sat N (emit x y) ↔
      Lem.ToHOL.family.holds (c.mod F N) (Lem.ToHOL.equation x y)

def hol : EquationCompiler Lem.ToHOL.lower where
  emit := Lem.ToHOL.equation
  sat _ _ _ := Iff.rfl

namespace EquationCompiler
variable (E : EquationCompiler c) {w z : World}

/-- A validated comorphism out of the target transports equality as well. -/
def post {D : Silmaril.Inst.Institution.{u', v', 0, 0, 1}} (g : Comorphism B D) :
    EquationCompiler (c.comp g) where
  emit x y := g.sen _ (E.emit x y)
  sat N x y := ((g.ρ.app _).sat N _).trans (E.sat _ x y)

abbrev equationsInto {G : Fragment} (e : Extension w z) (f : Hom z.frag G) :=
  Compilation.equationsInto E.emit e f

def equations (e : Extension w z) := E.equationsInto e (.id z.frag)

def Solves (e : Extension w z) (N : B.Mod (c.sig z.frag)) : Prop :=
  ∀ row ∈ E.equations e, (B.I.obj (c.sig z.frag)).Sat N row.2

end EquationCompiler

/-- Emit the selected checked claims separately from defining equations.
Labels and truth values introduce no axioms. -/
def goals {t reg w fs} (c : Comorphism Core.institution B) (b : Build t reg w fs) :=
  b.obligations.map fun q => (q.job, c.sen b.world.frag q.sentence)

/-- Check each primitive policy on its own intermediate vocabulary.
Ordinary definitions incur no test here. -/
def installations (P : InstallPolicy) {w z : World} (e : Extension w z) (M : Interpretation z.frag) : Prop :=
  match e with
  | .id .. | .note .. | .replace .. | .add .. => True
  | .install _ p _ => M ∈ (P p).admitted
  | .comp a b => installations P a (M.reduct b.hom) ∧ installations P b M

/-- The only input is the starting and installed primitive table. Reconstruct
the old definitions for policies that depend on their meanings. -/
def permitted {w z : World} (P : InstallPolicy) (e : Extension w z) (C : Contract w.frag)
    (I : Interpretation (Imports e)) : Prop :=
  (restore e I).reduct e.hom ∈ C.admitted ∧ installations P e (restore e I)

end Silmaril.Logic.Lem.Development.Target
