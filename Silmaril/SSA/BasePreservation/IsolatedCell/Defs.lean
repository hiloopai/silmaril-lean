module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Thms

/-! # Detecting an escaping address in a one-name contract

New base S2 results for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.IsolatedCell
open Nom Ref SSA.Std BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

/-- All occurrences of the private address disappear on removing its cell.
The cell may point to itself or to an old address. -/
def Isolated {X : Type} [Nominal N X] (y : N) (a : X) (w : Heap N) : Prop :=
  y ∈ w.dom ∧ y ∉ supp (a, w.erase y)

/-- At these parameters the contract admits an isolated fresh cell. -/
def Hidden (Q : Assn (model N) (A :: Addr :: Γ)) (γ : (model N).env Γ) : Prop :=
  ∃ (y : N) (a : (model N).ty A) (w : Heap N),
    y ∉ supp γ ∧ w ∈ Q.sat ((γ, y), a) ∧ Isolated y a w

/-- The exit test of `ExitGuard` at one environment. Only the return
witness of the first exit must avoid the extra parameter names. -/
def Detects (Q : Assn (model N) (A :: Addr :: Γ)) (σ : Subst Γ Δ) (δ : (model N).env Δ) : Prop :=
  ∀ a x y u v w, x ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, a) →
    y ∈ ((freshExit Q).substS σ.lift).sat (δ, a) → Join u x w → Join v y w →
    y ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, a)

/-- The two possible uniform cases for a remaining comparison. Neither
admits an edit passing the nonblocking test. When there is no isolated
return, the code must also resist the weaker confinement test. -/
def Remaining (p : Parameters.Code N Γ) : Prop :=
  (∀ v, ChangeExits.Edit p.c v → ¬ ProtectedNames.Check true v) ∧
  ((∀ γ, (p.P.sat γ).Nonempty → Hidden p.Q γ) ∨
    (∀ γ, (p.P.sat γ).Nonempty → ¬ Hidden p.Q γ) ∧
      ∀ v, ChangeExits.Edit p.c v → ¬ ProtectedNames.Check false v)

/-- Allocate a numbered cell but return unit. The owned key is the only
occurrence of the fresh address. -/
noncomputable def allocateOnly (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) : Parameters.Code N [] where
  A := .unit
  P := .emp
  Q := (((specs N).sp SEOp.alloc).postAt (numT k) .unit).wk
  c := .op .alloc (numT k) (.app .stoup .unit)
  ε := .nbOnly
  nb := trivial
  exactPre := fun _ _ h _ u => h.trans u.symm
  uniquePost := ⟨fun _ _ _ _ _ h u => h.trans u.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

end SSA.BasePreservation.IsolatedCell
