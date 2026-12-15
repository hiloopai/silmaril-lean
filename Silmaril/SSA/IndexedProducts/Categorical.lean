module

public import Silmaril.SSA.IndexedProducts.Defs
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Chosen categorical products and coproducts

Use the constructor and maps of a chosen binary (co)fan, with no
associativity assumptions on objects and no padding of nonempty families.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical

open CategoryTheory Limits

universe u v
variable {C : Type u} [Category.{v} C] {n : Nat}

section Products

variable (Z : C) (P : ∀ X Y : C, BinaryFan X Y)

abbrev prodObj (A : Fin n → C) := fold Z (fun X Y => (P X Y).pt) A

def proj : ∀ {k} (A : Fin k → C) (i : Fin k), prodObj Z P A ⟶ A i
  | 0, _, i => i.elim0
  | 1, A, i => eqToHom (congrArg A (Fin.eq_zero i).symm)
  | _ + 2, A, i =>
    let c := P (A 0) (prodObj Z P (fun j => A j.succ))
    Fin.cases c.fst (fun j => c.snd ≫ proj (fun a => A a.succ) j) i

def fan (A : Fin n → C) : Fan A := Fan.mk _ (proj Z P A)

variable {Z P}

/-- A terminal object and limiting binary fans suffice at all arities. -/
def fanLimit (z : IsTerminal Z) (h : ∀ X Y, IsLimit (P X Y)) :
    ∀ {k} (A : Fin k → C), IsLimit (fan Z P A)
  | 0, A => Fan.IsLimit.mk (fan Z P A) (fun s => z.from s.pt)
      (fun _ j => j.elim0) (fun _ _ _ => z.hom_ext _ _)
  | 1, A => (limitConeOfUnique A).isLimit
  | _ + 2, A => extendFanIsLimit A (fanLimit z h (fun i => A i.succ)) (h _ _)

end Products

section Coproducts

variable (Z : C) (P : ∀ X Y : C, BinaryCofan X Y)

abbrev sumObj (A : Fin n → C) := fold Z (fun X Y => (P X Y).pt) A

def inj : ∀ {k} (A : Fin k → C) (i : Fin k), A i ⟶ sumObj Z P A
  | 0, _, i => i.elim0
  | 1, A, i => eqToHom (congrArg A (Fin.eq_zero i))
  | _ + 2, A, i =>
    let c := P (A 0) (sumObj Z P (fun j => A j.succ))
    Fin.cases c.inl (fun j => inj (fun a => A a.succ) j ≫ c.inr) i

def cofan (A : Fin n → C) : Cofan A := Cofan.mk _ (inj Z P A)

variable {Z P}

/-- An initial object and colimiting binary cofans suffice at all arities. -/
def cofanColimit (z : IsInitial Z) (h : ∀ X Y, IsColimit (P X Y)) :
    ∀ {k} (A : Fin k → C), IsColimit (cofan Z P A)
  | 0, A => Cofan.IsColimit.mk (cofan Z P A) (fun s => z.to s.pt)
      (fun _ j => j.elim0) (fun _ _ _ => z.hom_ext _ _)
  | 1, A => (colimitCoconeOfUnique A).isColimit
  | _ + 2, A => extendCofanIsColimit A (cofanColimit z h (fun i => A i.succ)) (h _ _)

end Coproducts
end Silmaril.SSA.IndexedProducts.Categorical
