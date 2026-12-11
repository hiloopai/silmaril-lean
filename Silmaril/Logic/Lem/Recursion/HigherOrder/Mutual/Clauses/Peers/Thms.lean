module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers

/-! # The open clauses and their structurally recursive solution -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers
open Core
open Probe (start)
variable {D : TypeModel} {F : Fragment} (isa : Bool) (δ : TyEnv 1)

/-- The compiled decisions return the same function of the second
argument as the demand group, for arbitrary candidate peers. -/
theorem agreement :
    step (origin isa).matrix.bodies (start isa).model δ =
      (demand _).step (m := Id) (@Elaboration.World.model (start isa) D) :=
  Proofs.agreement isa δ

theorem unfolds (f : @Table (start isa).types _ _ sig δ Id) :
    letI := (start isa).types
    (origin isa).matrix.Unfolds δ f ((demand _).step (start isa).runtime f) :=
  ((origin isa).matrix.agreement_iff (demand _) δ).mpr (agreement isa δ) f

theorem decreases (M : Model F) :
    (demand F).Decreases M (fun x y : Key sig δ => List.length x.2 < List.length y.2) :=
  (demand F).structural_decreases (checked F) M δ

/-- The four equations characterize the entire table at any assignment. -/
theorem rows_iff (M : Model F) (f : Table sig δ Id) :
    Rows (env f 0) (env f 1) ↔ f = (demand F).evalStructural (checked F) M δ :=
  Proofs.rows_iff δ M f

theorem equations_iff (f : @Table (start isa).types _ _ sig δ Id) :
    letI := (start isa).types
    (origin isa).matrix.Equations δ f ↔ Rows (env f 0) (env f 1) :=
  letI := (start isa).types
  ((origin isa).matrix.equations_structural (demand _) δ (checked _) (unfolds isa δ) f).trans
    (rows_iff δ (start isa).runtime f).symm

def solution : Family.Solution exports.instances (origin isa).matrix.bodies (@Elaboration.World.model (start isa) D) :=
  ofStructural (ps := ps) (demand _) (checked _) (agreement isa)

def implementation : Implementation (origin isa) :=
  ⟨@solution .unit isa, fun [_] => solution isa⟩

/-- Recover the ordered equations at the two actual public symbols
of any target interpretation with the given predecessor. -/
theorem portable (ι : Hom ((start isa).frag.sum exports.fragment) F) (N : @Model (start isa).types F)
    (old : letI := (start isa).types; (N.reduct ι).reduct Hom.left = (start isa).runtime) :
    letI := (start isa).types
    ClosedTargets ((origin isa).matrix.sides ι) N ↔
      ∀ η, Rows (N _ (ι _ (.inr (exports.symbol 0))) η) (N _ (ι _ (.inr (exports.symbol 1))) η) :=
  letI := (start isa).types
  ((origin isa).matrix.portable_structural (demand _) (checked _) (unfolds isa) ι N old).trans
    (Proofs.public_rows _ _)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Peers
