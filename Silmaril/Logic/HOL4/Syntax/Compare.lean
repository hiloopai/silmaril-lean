module

public import Silmaril.Logic.HOL4.Syntax.Thms

@[expose] public section

/-! # Decidable equality of resolved HOL4 syntax -/

namespace Silmaril.Logic.HOL4

variable {O : TypeOps} {n : Nat} {S : Signature O}

deriving instance DecidableEq for Var

/-- Compare under a shared signature and binder context. At a constant,
coverage of every parameter means the full result type and qualified
name determine even the substitution. No comparison of values is used. -/
def Term.same? {Γ : List (Ty O n)} {A B : Ty O n} (t : Term S Γ A) (u : Term S Γ B) :
    Option (PLift (A = B ∧ HEq t u)) :=
  match t with
  | .var i => match u with
    | .var j =>
      if h : A = B then
        if k : h ▸ i = j then some ⟨by cases h; cases k; exact ⟨rfl, HEq.rfl⟩⟩ else none
      else none
    | _ => none
  | .const c hc => match u with
    | .const d hd =>
      if h : c.key = d.key ∧ c.type = d.type then
        some ⟨by cases Instance.eq_of_key_type hc hd h.1 h.2; exact ⟨rfl, HEq.rfl⟩⟩
      else none
    | _ => none
  | .bool v => match u with
    | .bool w => if h : v = w then some ⟨by cases h; exact ⟨rfl, HEq.rfl⟩⟩ else none
    | _ => none
  | .app f x => match u with
    | .app g y => do
      let ⟨hf⟩ ← f.same? g
      let ⟨hx⟩ ← x.same? y
      return ⟨by cases hx.1; cases (Fam.arr.inj hf.1).2; cases hx.2; cases hf.2; exact ⟨rfl, HEq.rfl⟩⟩
    | _ => none
  | .lam X f => match u with
    | .lam Y g =>
      if h : Y = X then do
        let ⟨hf⟩ ← f.same? (h ▸ g)
        return ⟨by cases h; cases hf.1; cases hf.2; exact ⟨rfl, HEq.rfl⟩⟩
      else none
    | _ => none
  | .eq f x => match u with
    | .eq g y => do
      let ⟨hf⟩ ← f.same? g
      let ⟨hx⟩ ← x.same? y
      return ⟨by cases hx.1; cases hx.2; cases hf.2; exact ⟨rfl, HEq.rfl⟩⟩
    | _ => none
  | .choice f => match u with
    | .choice g => do
      let ⟨hf⟩ ← f.same? g
      return ⟨by cases (Fam.arr.inj hf.1).1; cases hf.2; exact ⟨rfl, HEq.rfl⟩⟩
    | _ => none
termination_by structural t

theorem Term.same_self {Γ : List (Ty O n)} {A : Ty O n} (t : Term S Γ A) : (t.same? t).isSome := by
  induction t <;> simp [same?, Option.isSome_bind, *]

theorem Term.same_iff {Γ : List (Ty O n)} {A B : Ty O n} (t : Term S Γ A) (u : Term S Γ B) :
    (t.same? u).isSome ↔ A = B ∧ HEq t u :=
  ⟨fun h => ((t.same? u).get h).down, by rintro ⟨rfl, eq⟩; cases eq; exact t.same_self⟩

instance {Γ : List (Ty O n)} {A : Ty O n} : DecidableEq (Term S Γ A) := fun t u =>
  decidable_of_iff (t.same? u).isSome ((t.same_iff u).trans ⟨fun h => eq_of_heq h.2, fun h => ⟨rfl, heq_of_eq h⟩⟩)

end Silmaril.Logic.HOL4
