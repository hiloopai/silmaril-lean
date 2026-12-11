module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Inline.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Basic.Inline

/-! # Semantic preservation and reflection for native equality -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Inline

open Core
open Library.Basic (Op)

variable {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Repeated matches disappear. Other instances and symbols keep their
original order and multiplicities. No completeness assumption on symbol comparison. -/
theorem residual {F : Fragment} (eq : F.SymbolEq) (c : F.Const Op.structural.scheme) (A : Ty n)
    (t : Term F Γ a) :
    (binding eq c A t).refs =
      (Lem.ToHOL.refs t).filter (fun s => (Directives.Linker.sameRef eq (ref c A) s).isNone) :=
  Proofs.residual eq c A t

universe u
variable {v : Elaboration.Frame} {c : v.frag.Const Op.structural.scheme}
  (law : Op.structural.Realized v) (found : v.lookup Op.structural.key = some ⟨_, c⟩)
  (cmp : v.frag.SymbolEq) (A : Ty n) {δ : TyEnv n}

section
include law found

/-- For open terms, partial applications and function values. The
primitive checks of the representation concern only the residual binding. -/
theorem denote (t : Term v.frag Γ a) {N : HOLLight.Model.{u} (layout cmp c A t).sig}
    (R : Lem.ToHOL.Representation (binding cmp c A t) v.runtime δ N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) :
    letI := v.types
    (checked cmp c A t).denote N ρ ν .empty =
      R.encode ρ (covers cmp c A t) (t.eval v.runtime δ (R.pull ρ (Lem.ToHOL.fits (template cmp c A t)) ν .empty)) :=
  Proofs.denote law found cmp A t R ρ ν

variable (p : Term v.frag Γ .bool)

/-- Universal closure in any representing Isabelle/HOL model. -/
theorem valid_iff (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (layout cmp c A p).sign).Mod)
    (R : Lem.ToHOL.Representation (binding cmp c A p) v.runtime δ N.obj.as.object) :
    letI := v.types
    Isabelle.Pure.Valid N.obj.as (sentence cmp c A p) ↔ ∀ xs, p.eval v.runtime δ xs = true :=
  Proofs.valid_iff law found cmp A p N.obj.as
    ((Isabelle.HOL.models_iff _).mp (Institution.AxiomFamily.models_axioms Isabelle.Pure.inst _ N)) R

/-- Compare the inlined family judgment with the original occurrence
compiler in the same source interpretation, at every assignment. -/
theorem compare :
    family.holds ⟨v.types, v.runtime⟩ (family.atBinding (binding cmp c A p) (sentence cmp c A p)) ↔
      (translate p.close).holds (expand ⟨v.types, v.runtime⟩) := by
  rw [satisfaction, restrict_expand]
  exact forall_congr' fun δ => valid_iff law found cmp A p (Isabelle.HOL.model _)
    ((binding cmp c A p).representation v.runtime δ)

end

open Standard.VerifiedTargets

/-- Borrow a proof or refutation of a named assertion after unfolding up
to the selected sites and inlining the indicated equality instance. -/
theorem named {r T fs k} {d : Elaboration.DevelopmentWith r T fs} (q : Shallow.NamedClaim d k)
    {c : d.world.frag.Const Op.structural.scheme} (law : Op.structural.Realized d.world.frame)
    (found : d.world.lookup Op.structural.key = some ⟨_, c⟩) (retain : Selection) (A : Ty 0) :
    let t := unfoldTerm d.files.extension retain q.claim.term
    ∀ (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (layout d.world.symbolEq c A t).sign).Mod),
      Lem.ToHOL.Representation (binding d.world.symbolEq c A t) d.world.runtime Fin.elim0 N.obj.as.object →
      (Isabelle.Pure.Valid N.obj.as (sentence d.world.symbolEq c A t) ↔ q.Holds) :=
  fun N R => (valid_iff law found _ _ _ N R).trans ((forall_congr' fun xs => iff_of_eq (congrArg (· = true)
    (unfold_eval _ (Development.adaptedModel d).property retain q.claim.term Fin.elim0 xs))).trans
    ⟨fun h => h _, fun h xs => (show (fun i => i.elim0) = xs from funext fun i => i.elim0) ▸ h⟩)

/-- The canonical representation witnesses all the residual slot checks
simultaneously. Any extra premises must hold in this same expansion. -/
theorem of_proof {r T fs k} {d : Elaboration.DevelopmentWith r T fs} (q : Shallow.NamedClaim d k)
    {c : d.world.frag.Const Op.structural.scheme} (law : Op.structural.Realized d.world.frame)
    (found : d.world.lookup Op.structural.key = some ⟨_, c⟩) (retain : Selection) (A : Ty 0) :
    let t := unfoldTerm d.files.extension retain q.claim.term
    let b := binding d.world.symbolEq c A t
    ∀ (E : Set (Isabelle.Pure.Sentence (layout d.world.symbolEq c A t).sign)),
      (∀ h ∈ E, Isabelle.Pure.Valid (Isabelle.HOL.expand (b.model d.world.runtime Fin.elim0)) h) →
      (Isabelle.logic.{0} Isabelle.HOL.Native.theory).Derives _ E (sentence d.world.symbolEq c A t) → q.Holds :=
  fun E facts proof => (named q law found retain A (Isabelle.HOL.model _) ((binding _ _ _ _).representation _ _)).mp
    ((Isabelle.HOL.Native.entails_iff E _).mp (Isabelle.logic_sound _ _ _ _ proof) (Isabelle.HOL.model _) facts)

end Silmaril.Logic.Lem.ToIsabelle.Basic.Inline
