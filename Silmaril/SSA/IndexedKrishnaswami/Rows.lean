module

public import Silmaril.SSA.IndexedKrishnaswami.Structure
public import Silmaril.SSA.IndexedKrishnaswami.Elimination
public import Silmaril.SSA.IndexedKrishnaswami.SubstOps
public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Derived.Thms

/-! # Regrouping pure data by a bijection of ordered positions -/

@[expose] public section

namespace SSA.Indexed

variable {n m : Nat} {w : Fin m → Nat}

/-- Treat a bijection as a regrouping with one alternative per row. For two
enumerations of the same names, use their composite through the name type. -/
def singletonRows (e : Fin m ≃ Fin n) : (Σ _ : Fin m, Fin 1) ≃ Fin n :=
  (Equiv.sigmaUnique (Fin m) (fun _ => Fin 1)).trans e

namespace Connective

variable {α : Type} {P : α → Type} (c : Connective α)

/-- The type of each row, with the empty row interpreted by the chosen connective. -/
abbrev rows (A : Fin n → α) (e : (Σ i, Fin (w i)) ≃ Fin n) (i : Fin m) :=
  c.fold (fun j => A (e ⟨i, j⟩))

theorem rows_singleton (A : Fin n → α) (e : Fin m ≃ Fin n) :
    c.rows (w := fun _ => 1) A (singletonRows e) = A ∘ e := rfl

variable (make : ∀ {l} (B : Fin l → α), (∀ j, P (B j)) → P (c.fold B))
  (take : ∀ {l} (B : Fin l → α) (i : Fin l), P (c.fold B) → P (B i))
  (A : Fin n → α) (e : (Σ i, Fin (w i)) ≃ Fin n)

def nest (v : P (c.fold A)) : P (c.fold (c.rows A e)) :=
  make (c.rows A e) (fun i => make (fun j => A (e ⟨i, j⟩)) (fun j => take A (e ⟨i, j⟩) v))

def flatten (v : P (c.fold (c.rows A e))) : P (c.fold A) :=
  make A (Equiv.piCongrLeft (fun a => P (A a)) e (fun p =>
    take (fun j => A (e ⟨p.1, j⟩)) p.2 (take (c.rows A e) p.1 v)))

end Connective
end SSA.Indexed

namespace SSA.Indexed.Iter

variable {S : Sig} {Γ : Ctx S} {n m : Nat} (A : Fin n → S.Ty)
  {w : Fin m → Nat} (e : (Σ i, Fin (w i)) ≃ Fin n)

/-- A row may be empty. The standard row-major bijection is
`finSigmaFinEquiv`. Choosing a different bijection also permutes the leaves. -/
abbrev row (i : Fin m) (j : Fin (w i)) : S.Ty := A (e ⟨i, j⟩)

abbrev productRows (i : Fin m) : S.Ty := product.fold (row A e i)
abbrev sumRows (i : Fin m) : S.Ty := sum.fold (row A e i)

def nestProd (v : Tm S .pure Γ (product.fold A)) : Tm S .pure Γ (product.fold (productRows A e)) :=
  group A w (fun i j => e ⟨i, j⟩) v

def flattenProd (v : Tm S .pure Γ (product.fold (productRows A e))) : Tm S .pure Γ (product.fold A) :=
  product.flatten (P := Tm S .pure Γ) tuple get A e v

def nestArm : (a : Fin n) → Tm S .pure (A a :: Γ) (sum.fold (sumRows A e)) :=
  Equiv.piCongrLeft (fun a => Tm S .pure (A a :: Γ) (sum.fold (sumRows A e))) e
    (fun p => inj (sumRows A e) p.1 (inj (row A e p.1) p.2 (.var .z)))

def nestSum (v : Tm S .pure Γ (sum.fold A)) : Tm S .pure Γ (sum.fold (sumRows A e)) :=
  cases A v (nestArm A e)

def flattenSum (v : Tm S .pure Γ (sum.fold (sumRows A e))) : Tm S .pure Γ (sum.fold A) :=
  cases (sumRows A e) v (fun i => cases (row A e i) (.var .z) (fun j => inj A (e ⟨i, j⟩) (.var .z)))

end SSA.Indexed.Iter
