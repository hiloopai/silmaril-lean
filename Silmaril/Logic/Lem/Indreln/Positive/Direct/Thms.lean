module

public import Silmaril.Logic.Lem.Indreln.Positive.Direct.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Positive.Direct

/-! # A sufficient, executable check for monotone consequence operators -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive
open Core
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m} {I : Telescope n}
  (M : Model F) (δ : TyEnv n) (ds : Env δ I.types)

theorem Clause.direct_spec (r : Clause F σ I) (ok : r.direct)
    {X Y : Relations T σ δ} (le : X ≤ Y) (ρ : Env δ r.locals.types) :
    (r.enabledAt M δ ds X ρ → r.enabledAt M δ ds Y ρ) ∧
      r.resultAt M δ ds X ρ = r.resultAt M δ ds Y ρ :=
  Proofs.direct M δ ds r ok le ρ

theorem monotone_of_direct (rs : List (Clause F σ I)) (h : rs.all Clause.direct) :
    Monotone (consequencesAt M δ ds rs) :=
  monotoneAt_of M δ ds rs
    (fun r hr ρ _ _ le => (r.direct_spec M δ ds (List.all_eq_true.mp h r hr) le ρ).1)
    (fun r hr ρ _ _ le _ => (r.direct_spec M δ ds (List.all_eq_true.mp h r hr) le ρ).2)

end Silmaril.Logic.Lem.Indreln.Positive
