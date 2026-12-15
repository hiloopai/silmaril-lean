module

public import Silmaril.SSA.Krishnaswami.Ord.RegRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Names of scopes and of label contexts (for ssa.md §4.3)

A derivation `Σ | Γ; K ⊢ D` is over contexts with a name for each entry.  A renaming between two
such contexts *preserves names* (`NP`) when it sends each entry to an entry with the same name.
Into a context whose names are distinct (`Inj`) there is at most one such renaming
(`NP.unique`), and there is one as soon as the names of the source are names of the target
(`exists_NP`).

`Enum C ch X` says that the context `C` lists the blocks of the set `X`, each once.  `Good` is what
a scope and a label context must satisfy for a derivation at `n` to be read in them: their names
are distinct, the variables bound at or below `n` are not in scope, and the blocks strictly below
`n` are not labels.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## Name-preserving renamings -/

section Names

variable {T : S.Ty → Type} {Γ₁ Γ₂ Γ₃ : Ctx S} {ν₁ : ∀ ⦃A : S.Ty⦄, Var Γ₁ A → T A}
  {ν₂ : ∀ ⦃A : S.Ty⦄, Var Γ₂ A → T A} {ν₃ : ∀ ⦃A : S.Ty⦄, Var Γ₃ A → T A}

/-- The renaming `σ` preserves names. -/
def NP (ν₁ : ∀ ⦃A : S.Ty⦄, Var Γ₁ A → T A) (ν₂ : ∀ ⦃A : S.Ty⦄, Var Γ₂ A → T A)
    (σ : Ren Γ₁ Γ₂) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ₁ A), ν₂ (σ x) = ν₁ x

/-- The names of a context are distinct. -/
def Inj (ν : ∀ ⦃A : S.Ty⦄, Var Γ₁ A → T A) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x y : Var Γ₁ A), ν x = ν y → x = y

theorem NP.id (ν : ∀ ⦃A : S.Ty⦄, Var Γ₁ A → T A) : NP ν ν (Ren.id Γ₁) := fun _ _ => rfl

theorem NP.comp {σ : Ren Γ₁ Γ₂} {σ' : Ren Γ₂ Γ₃} (h : NP ν₁ ν₂ σ) (h' : NP ν₂ ν₃ σ') :
    NP ν₁ ν₃ (σ.comp σ') :=
  fun _ x => (h' (σ x)).trans (h x)

/-- Into a context with distinct names there is at most one name-preserving renaming. -/
theorem NP.unique {σ σ' : Ren Γ₁ Γ₂} (h : NP ν₁ ν₂ σ) (h' : NP ν₁ ν₂ σ') (hinj : Inj ν₂) :
    σ = σ' := by
  funext A x
  exact hinj _ _ ((h x).trans (h' x).symm)

theorem NP.names_subset {σ : Ren Γ₁ Γ₂} (h : NP ν₁ ν₂ σ) : names ν₁ ⊆ names ν₂ := by
  rintro ⟨A, t⟩ ⟨x, hx⟩
  exact ⟨σ x, (h x).trans hx⟩

end Names

/-! ## Lists of labels -/

section Ch

variable {N₀ N₁ N₂ R : Ctx S}

/-- The blocks listed by `N₂ ++ N₁`, given those listed by `N₂` and by `N₁`. -/
def catCh (ch₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Var N₀ A) (ch₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Var N₀ A)
    ⦃A : S.Ty⦄ : Var (N₂ ++ N₁) A → Var N₀ A :=
  Var.appCases N₂ (motive := fun _ => Var N₀ A) (fun y => ch₂ y) (fun x => ch₁ x)

/-- The blocks listed by `B :: R`. -/
def consCh {B : S.Ty} (ℓ : Var N₀ B) (ch : ∀ ⦃A : S.Ty⦄, Var R A → Var N₀ A) :
    ∀ ⦃A : S.Ty⦄, Var (B :: R) A → Var N₀ A
  | _, .z => ℓ
  | _, .s x => ch x

end Ch

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L}

/-! ## Lists of blocks -/

variable {keep : Lab P.N → Prop}

/-- The context `C` lists the blocks of `X`, each once. -/
structure Enum (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A) (X : Set (P.KLab keep)) :
    Prop where
  inj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c'
  mem : ∀ ⦃A : S.Ty⦄ (c : Var C A), ∃ hk : keep ⟨A, ch c⟩, (⟨⟨A, ch c⟩, hk⟩ : P.KLab keep) ∈ X
  surj : ∀ x ∈ X, ∃ c : Var C x.1.1, ch c = x.1.2

/-! ## Scopes and labels in which a derivation at `n` can be read -/

section Good

variable {Γ₀ K₀ K₁ C : Ctx S} {par : P.KLab keep → Option (P.KLab keep)}

/-- The scope `Γ₀` and the labels `K₀` are good for a derivation at `n`: their names are distinct,
the variables bound at or below `n` are not in `Γ₀`, and the blocks strictly below `n` are not in
`K₀`. -/
def Good (par : P.KLab keep → Option (P.KLab keep)) (n : Option (P.KLab keep))
    (ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A) (νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A) :
    Prop :=
  Inj ν₀ ∧ Inj νK₀ ∧ (∀ m, Anc par n m → Disjoint (names ν₀) ((P.flowOn keep).bound m)) ∧
    ∀ c, SAnc par n (some c) → (P.flowOn keep).lab c ∉ names νK₀

end Good

end Iface

end SSA.Ord
