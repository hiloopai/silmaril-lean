module

public import Silmaril.SSA.CASMany.Run.Defs

public section
namespace SSA.CASMany.Proofs

theorem append_path {A C M : Type} [DecidableEq A] {step : C → M → Finset A → C → M → Prop}
    {i j : ℕ} {d e f : C} {m n o : M} {B D : Finset A}
    (u : Steps step i d m B e n) (v : Steps step j e n D f o) :
    Steps step (i + j) d m (B ∪ D) f o := by
  induction u with
  | nil => simpa using v
  | cons s _ ih =>
    rw [Nat.add_right_comm, Finset.union_assoc]
    exact .cons s (ih v)

end SSA.CASMany.Proofs
