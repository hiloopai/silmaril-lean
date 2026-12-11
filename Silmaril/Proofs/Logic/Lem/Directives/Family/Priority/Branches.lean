module

public import Silmaril.Logic.Lem.Directives.Family.Priority.Branches
public import Silmaril.Logic.Lem.Directives.Family.Semantics
public import Silmaril.Logic.Lem.Pattern.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority.Proofs
open Core Elaboration Pattern

theorem rows_iff {n k F} {D : TypeModel} {O : @Observations D} {M : Model F} {l : Locals n} {r : Ty n}
    (L : Layout n k) {δ : TyEnv n} {ρ : Env δ l.ctx}
    {make : L.Payload (D := D) δ → Val δ L.carrier} {B : L.Branches (D := D) δ r}
    {A : Layout.Default L.exhaustive (Val δ r)} {cs : List (Clause M l L.carrier r)}
    (rows : L.RowsAt δ ρ make B A cs) (sep : L.Separates δ make) (x : Val δ L.carrier) (y : Val δ r) :
    L.Result δ make x B A y ↔ ∃ i, First δ ρ x cs i y := by
  have forward : ∀ y, L.Result δ make x B A y → ∃ i, First δ ρ x cs i y := by
    rintro _ (⟨p, rfl, rfl⟩ | ⟨h, miss, rfl⟩)
    · exact rows.1 p
    · exact rows.2 h _ miss
  refine ⟨forward y, ?_⟩
  rintro ⟨i, hi⟩
  obtain ⟨v, hv, _⟩ := L.unique_result δ make sep x B A
  obtain ⟨j, hj⟩ := forward v hv
  exact (First.unique δ hj hi).2 ▸ hv

end Silmaril.Logic.Lem.Directives.Family.Priority.Proofs
