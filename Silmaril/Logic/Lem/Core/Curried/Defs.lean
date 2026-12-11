module

public import Silmaril.Logic.Lem.Core.Defs

/-! # Finite curried parameter lists for generated Lem declarations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core

universe u

variable {n d : Nat} {F : Fragment} {Γ : Ctx n d}

/-- Prepend one dependent argument. A lookup calls the tail at most once.
Nested `Fin.cases` evaluate unused induction steps in compiled code. -/
def consArg {k : Nat} {A : Fin (k + 1) → Type u} (x : A 0) (xs : (j : Fin k) → A j.succ) :
    (i : Fin (k + 1)) → A i
  | ⟨0, _⟩ => x
  | ⟨j + 1, h⟩ => xs ⟨j, Nat.lt_of_succ_lt_succ h⟩

theorem consArg_eq_cases {k : Nat} {A : Fin (k + 1) → Type u} (x : A 0) (xs : (j : Fin k) → A j.succ) :
    consArg x xs = Fin.cases x xs :=
  funext (Fin.cases rfl fun _ => rfl)

def Ty.arrows : {k : Nat} → (Fin k → Ty n) → Ty n → Ty n
  | 0, _, b => b
  | _ + 1, as, b => .arr (as 0) (Ty.arrows (fun i => as i.succ) b)

def Term.apps {b : Ty n} : {k : Nat} → {as : Fin k → Ty n} →
    Term F Γ (Ty.arrows as b) → ((i : Fin k) → Term F Γ (as i)) → Term F Γ b
  | 0, _, f, _ => f
  | _ + 1, _, f, xs => Term.apps (Term.app f (xs 0)) (fun i => xs i.succ)

namespace Curried

variable [TypeModel]

abbrev Args {k : Nat} (δ : TyEnv n) (as : Fin k → Ty n) := (i : Fin k) → Val δ (as i)

def curry (δ : TyEnv n) : {k : Nat} → (as : Fin k → Ty n) → (b : Ty n) →
    (Args δ as → Val δ b) → Val δ (Ty.arrows as b)
  | 0, _, _, f => f (fun i => i.elim0)
  | _ + 1, as, b, f => fun x => curry δ (fun i => as i.succ) b (fun xs => f (consArg x xs))

def uncurry (δ : TyEnv n) : {k : Nat} → (as : Fin k → Ty n) → (b : Ty n) →
    Val δ (Ty.arrows as b) → Args δ as → Val δ b
  | 0, _, _, f, _ => f
  | _ + 1, as, b, f, xs => uncurry δ (fun i => as i.succ) b (f (xs 0)) (fun i => xs i.succ)

end Curried

end Silmaril.Logic.Lem.Core
