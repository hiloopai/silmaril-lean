module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Mutual.Descent

/-! # Existence and uniqueness for simultaneous curried list clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual
open Core
open HigherOrder.Mutual (ctx)
variable {n k d : Nat} {F : Fragment} {a b t : Ty n} {Γ : Ctx n d}

namespace Guard
variable (g : Guard F a Γ)

structure Checked (u : Term F Γ b) where
  mode : Option (Focus a b)
  stable : g.Stable u mode

def application {y : Ty n} : {x : Ty n} → {f : Term F Γ (.arr x y)} → (m : Option (Focus a (.arr x y))) →
    g.Stable f m → (v : Term F Γ x) → g.Stable v none → Option (g.Checked (.app f v))
  | _, _, none, hf, _, hv => some ⟨none, fun T M δ ρ η xs e h =>
      (congr (hf T M δ ρ η xs e h) (hv T M δ ρ η xs e h) : _ = _)⟩
  | _, f, some (.next _ r), hf, v, hv => some ⟨some r, fun T M δ ρ η xs e h =>
      letI := T
      Eq.mp (congrArg (fun z => r.At xs (f.eval M δ ρ (v.eval M δ ρ)) (f.eval M δ η z))
        (hv T M δ ρ η xs e h)) (hf T M δ ρ η xs e h (v.eval M δ ρ))⟩
  | _, _, some (.here _), hf, v, hv => do
      let ⟨same⟩ ← sameVar v g.tail
      return ⟨none, by cases same; exact Proofs.smaller hf hv⟩

/-- A partial application may only occur in function position.
Under a lambda the original tail and all peer slots shift together. -/
def check {d} {Γ : Ctx n d} (c : Guard F a Γ) {b : Ty n} (u : Term F Γ b) : Option (c.Checked u) :=
  match u with
  | .var i => some ⟨c.slots i, fun _ _ _ _ _ _ _ h => h i⟩
  | .bool _ => some ⟨none, fun _ _ _ _ _ _ _ _ => rfl⟩
  | .global _ => some ⟨none, fun _ _ _ _ _ _ _ _ => rfl⟩
  | .lam v => do
    let ⟨none, h⟩ ← check (c.push _) v | none
    return ⟨none, by exact Proofs.lam h⟩
  | .app f v => do
    let q ← check c f
    let ⟨none, h⟩ ← check c v | none
    c.application q.mode q.stable v h

end Guard

namespace Branches
variable {T : TypeModel} {M : Model F} {δ : TyEnv n} {S : Signature n k} {p : Positions S a}
    (u : Branches F p) (ok : u.Decreases)
include ok

/-- Answers at other lists can vary arbitrarily. -/
theorem smaller_eq {f g : Env δ (ctx S)} (x : Val δ a) (xs : List (Val δ a))
    (h : ∀ i, (p i).At xs (f i) (g i)) (i) : u.row M δ f i (x :: xs) = u.row M δ g i (x :: xs) :=
  Proofs.smaller_eq u ok x xs h i

theorem equations_iff (f : Env δ (ctx S)) : u.Equations M δ f ↔ f = u.eval M δ :=
  Proofs.equations_iff u ok f

theorem valid_iff (Y : Model S.fragment) : u.Valid M Y ↔ Y = u.model M :=
  Proofs.valid_iff u ok Y

end Branches
end Silmaril.Logic.Lem.Recursion.Spine.Mutual
