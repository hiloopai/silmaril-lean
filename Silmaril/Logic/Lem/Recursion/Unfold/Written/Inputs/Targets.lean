module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Thms
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Targets
public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Inputs.Targets

/-! # Realize the guarded library function even when old symbols vary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs
open Core Development Development.Target Library.Lists
open Lem.Standard.VerifiedTargets Lem.Standard.Denotation.Whole
attribute [local irreducible] Unfoldr.project Unfoldr.value Unfold.imports
universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c) (isa : Bool) {other : Unfoldr.Outside} (v : Unfoldr.Supply other)
abbrev start := Elaboration.World.start (Unfoldr.policy isa) (types isa)
variable (C : Development.Contract (start isa).frag)

/-- The supply at this key determines the off-domain choice.
The equation alone leaves it open. -/
theorem target_value (P : InstallPolicy) (ref : ReferenceAt P Unfoldr.key)
    (X : B.Mod (c.sig (Unfoldr.project isa v).development.world.frag))
    (solved : E.Solves (Unfoldr.project isa v).development.files.extension X)
    (allowed : permitted P (Unfoldr.project isa v).development.files.extension C
      ((c.mod _ X).reduct (includeImports (Unfoldr.project isa v).development.files.extension))) :
    HEq ((c.mod _ X).terms Unfoldr.scheme (Unfoldr.value isa v).symbol)
      (fun δ => solution isa δ (other (types isa) δ)) :=
  (Proofs.final_value isa v P ref C _ ((E.admitted_iff _ _ _ X).mpr ⟨solved, allowed⟩)).trans
    (heq_of_eq (Unfoldr.solution isa v))

/-- All admitted old terms may vary on the prepared carriers. -/
def Expands (M : Interpretation (start isa).frag) : Prop :=
  let e := (Unfoldr.project isa v).development.files.extension
  ∃! I : Interpretation (Imports e), permitted freshReference e C I ∧ (restore e I).reduct e.hom = M ∧
    ∃ X : B.Mod (c.sig (Unfoldr.project isa v).development.world.frag), E.Solves e X ∧
      (c.mod _ X).reduct (includeImports e) = I ∧
      HEq ((c.mod _ X).terms Unfoldr.scheme (Unfoldr.value isa v).symbol)
        (fun δ => solution isa δ (other (types isa) δ))

theorem expands (cover : c.ModelExpansive) (same : ∀ M ∈ C.admitted, types isa = M.types)
    (M : (Development.Signature.mk (start isa) C).Model) : Expands E isa v C M.val :=
  Proofs.assigned E cover (Unfoldr.project isa v).development.files.extension C same M _
    (target_value E isa v C freshReference (fresh_at _))

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs
