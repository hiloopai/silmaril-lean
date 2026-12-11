module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Read

/-! # Reading under the dictionary prefix of a saved body -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction
open Core Indreln.Binders

variable {F : Fragment} {n k : Nat} {Γ : Ctx n k} {a : Ty n}

/-- Strip exactly the prescribed binders. No beta expansion, reordering
or omission of unused parameters is permitted. -/
def openArgs? {j : Nat} {Γ : Ctx n j} : {d : Nat} → (ts : Ctx n d) → (v : Term F Γ (Ty.arrows ts a)) →
    Option {u : Term F (under Γ ts) a // abstractArgs ts u = v}
  | 0, _, v => some ⟨v, rfl⟩
  | _ + 1, ts, .lam v => do
    let ⟨u, h⟩ ← openArgs? (Fin.tail ts) v
    return ⟨u, congrArg Term.lam h⟩
  | _ + 1, _, _ => none

theorem openArgs?_abstract {d} (ts : Ctx n d) (u : Term F (under Γ ts) a) :
    openArgs? ts (abstractArgs ts u) = some ⟨u, rfl⟩ := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => exact Option.bind_eq_some_iff.mpr ⟨_, ih (Γ := Γ.push (ts 0)) (Fin.tail ts) u, rfl⟩

/-- Reinsert the arguments in declaration order. The result is valid
also for models other than the linker's runtime. -/
theorem eval_open {T : TypeModel} {d} (ts : Ctx n d) (v : Term F Γ (Ty.arrows ts a))
    (u : {u : Term F (under Γ ts) a // abstractArgs ts u = v})
    (M : @Model T F) (δ : TyEnv n) (ρ : Env δ Γ) (xs : Env δ ts) :
    Curried.uncurry δ ts a (v.eval M δ ρ) xs = u.val.eval M δ (extend ρ xs) := by
  obtain ⟨t, rfl⟩ := u
  exact eval_abstractArgs M δ t ρ xs

end Silmaril.Logic.Lem.Classes.Reconstruction
