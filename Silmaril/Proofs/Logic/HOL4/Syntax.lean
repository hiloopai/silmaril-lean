module

public import Silmaril.Logic.HOL4.Syntax.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4

open Silmaril.Logic Silmaril.Logic.HOL4

variable {O : TypeOps} {n m l k : Nat}

theorem subst_comp (A : Fam O n k) (σ : Fin n → Ty O m) (τ : Fin m → Ty O l) :
    (A.subst σ).subst τ = A.subst (fun i => (σ i).subst τ) := by
  induction A <;> simp_all [Fam.subst]

private theorem agree (A : Fam O n k) {σ τ : Fin n → Ty O m}
    (eq : A.subst σ = A.subst τ) (i : Fin n) (occurs : i ∈ A.vars) : σ i = τ i := by
  induction A with
  | var j =>
      have : i = j := List.mem_singleton.mp occurs
      subst i
      exact eq
  | bool | ind | op => cases occurs
  | arr A B ih₁ ih₂ =>
      obtain ⟨e₁, e₂⟩ := Fam.arr.inj eq
      exact (List.mem_append.mp occurs).elim (ih₁ e₁) (ih₂ e₂)
  | arg f a ih₁ ih₂ =>
      obtain ⟨e₁, e₂⟩ := Fam.arg.inj eq
      exact (List.mem_append.mp occurs).elim (ih₁ e₁) (ih₂ e₂)

theorem instance_ext {S : Signature O} {c d : Instance O n}
    (hc : c.visible S) (hd : d.visible S) (name : c.key = d.key) (ty : c.type = d.type) :
    c = d := by
  rcases c with ⟨q, s, σ⟩
  rcases d with ⟨r, t, τ⟩
  cases name
  have : s = t := Option.some.inj (hc.symm.trans hd)
  subst t
  have same : σ = τ := funext fun i => agree s.type ty i (s.covers i)
  cases same
  rfl

theorem kinded (A : Fam O 0 k) : HOL.Kinded A.lower := by
  induction A with
  | var i => exact Fin.elim0 i
  | bool => exact .boolTy
  | ind | op => exact .primFam _
  | arr _ _ h₁ h₂ => exact .arr h₁ h₂
  | arg _ _ h₁ h₂ => exact .tyApp h₁ h₂

theorem lookup {Γ : List (Ty O 0)} {A : Ty O 0} (v : Var Γ A) :
    context Γ v.index = A.lower := by
  induction v with
  | here => rfl
  | there _ ih => exact ih

end Silmaril.Proofs.Logic.HOL4
