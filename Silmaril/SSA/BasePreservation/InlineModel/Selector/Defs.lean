module

public import Silmaril.SSA.BasePreservation.JointExits.Inline.Thms
public import Silmaril.SSA.BasePreservation.Escape.Defs

/-! # Selecting an allocation by its response to two classes of replies

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

/-- The predicate holds outside a finite exception set. -/
def Cof (P : N → Prop) : Prop := ∃ K : Finset N, ∀ b ∉ K, P b

/-- Two environments evaluate the same tail. A fresh allocation reply sees
exchangeable footprints and an inline free. Reply d sees no offered footprint. -/
inductive Test (q z : N) : {Γ : Ctx sig} → {l : sig.LTy} →
    RTm (model N) Γ l .reg → (model N).env Γ → (model N).env Γ → Prop
  | obs {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty} {U : Assn (model N) (A :: Γ)}
      {t : RTm (model N) (A :: Γ) l .reg} {γ δ : (model N).env Γ} :
      (∀ x, ((U.fam γ).sat x).Nonempty → StartsFree t (γ, x) q ∧ Offers z ((U.fam γ).sat x)) →
      (∀ x, (U.fam δ).sat x = ∅) → Test q z (.observe A U t) γ δ
  | new {Γ : Ctx sig} {l : sig.LTy} {t : RTm (model N) (Addr :: Γ) l .reg}
      {γ δ : (model N).env Γ} (K : Finset N) :
      (∀ b ∉ K, Test q z t (γ, b) (δ, b)) → Test q z (.new t) γ δ

/-- Test the same allocation tail at almost every reply and at the old name `d`. -/
def Mark (q z d : N) (t : RTm Md (Addr :: Γ) l .reg) (γ : (Md).env Γ) : Prop :=
  Cof (fun b => Test q z t (γ, b) (γ, d))

/-- Pure expressions for the old key, the competing key and the disabled reply. -/
structure Keys (Γ : Ctx sig) where
  q : Tm sig .pure Γ Addr
  z : Tm sig .pure Γ Addr
  d : Tm sig .pure Γ Addr

namespace Keys

/-- Keep the same test under a binder. -/
def wk (a : Keys Γ) : Keys (A :: Γ) := ⟨a.q.wk, a.z.wk, a.d.wk⟩

/-- The three names in the current environment, in order `q, z, d`. -/
def read (a : Keys Γ) (γ : (Md).env Γ) : N × N × N :=
  ((Md).val a.q γ, (Md).val a.z γ, (Md).val a.d γ)

/-- A substitution preserves the three test values. -/
def Rel (a : Keys Γ) (σ : Subst Γ Δ) (b : Keys Δ) : Prop :=
  ∀ δ : (model N).env Δ, b.read δ = a.read ((Md).substEnv σ δ)

/-- Select this allocation in this environment. -/
def Hit (a : Keys Γ) (t : RTm Md (Addr :: Γ) l .reg) (γ : (Md).env Γ) : Prop :=
  Mark (a.read γ).1 (a.read γ).2.1 (a.read γ).2.2 t γ

open Classical in
/-- Select the record cell on a hit and the auxiliary cell otherwise. -/
def destination (a : Keys Γ) (t : RTm Md (Addr :: Γ) l .reg) (γ : (Md).env Γ) : N :=
  if a.Hit t γ then (a.read γ).2.2 else (a.read γ).2.1

end Keys

end SSA.BasePreservation.InlineModel
