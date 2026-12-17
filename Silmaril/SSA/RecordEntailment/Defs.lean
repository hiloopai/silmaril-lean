module

public import Silmaril.SSA.BasePreservation.Escape.Defs

/-!
# Entry maps that may forget part of an SSA argument

New definitions for Neel Krishnaswami's *ssa-v2*, base §4.11 and
theory §1.9. See `NOTICES/KrishnaswamiSSA` and the [guide](README.md).
-/

@[expose] public noncomputable section

namespace SSA.RecordEntailment

open Ref SSA.Std Nom BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k j : sig.LTy}

/-- `f` takes inputs at `M` to a handler at `K`. A probe `g` must
reproduce the input at **K** when followed by `f`. There is no round
trip at `M`. Each premise can use a different probe. -/
def HasSection (f : RTm (model N) Γ j (.lab k)) (M : LTyR (model N) Γ k) (K : LTyR (model N) Γ j) : Prop :=
  Proven (.lab .part (K.set .none) f (M.set .none)) ∧
    ∃ g : RTm (model N) Γ k (.lab j), Proven (.lab .part (M.set .none) g (K.set .none)) ∧
      Proven (.eqLab (K.set .none) (.slet f g) .stoup (K.set .none))

/-- The data passed to a handler. This need neither be injective nor
be expressible by a pure term of the standard signature. -/
structure View (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A B : sig.Ty) where
  get : (model N).env Γ → (model N).ty A → (model N).ty B
  map : ∀ (π : FinPerm N) γ x, get (π • γ) (π • x) = π • get γ x

namespace View

variable {A B : sig.Ty} (v : View N Γ A B)

/-- Ignore an extra logical witness. -/
def lift (Y : sig.Ty) : View N (Y :: Γ) A B :=
  ⟨fun δ => v.get δ.1, fun π δ x => v.map π δ.1 x⟩

/-- The exact handler domain, keeping the owned heap unchanged. -/
def image (P : Assn (model N) (A :: Γ)) : Assn (model N) (B :: Γ) where
  sat δ := {w | ∃ x, w ∈ P.sat (δ.1, x) ∧ v.get δ.1 x = δ.2}
  smul_mem π δ w h := let ⟨x, p, e⟩ := h
    ⟨π • x, P.smul_mem π (δ.1, x) w p, (v.map π δ.1 x).trans (congrArg (π • ·) e)⟩

/-- At fixed parameters and handler argument, one input works on every
admitted heap. The representative need not be chosen equivariantly. -/
def Representatives (P : Assn (model N) (A :: Γ)) : Prop :=
  ∀ γ b, ∃ x, ∀ w ∈ (v.image P).sat (γ, b), w ∈ P.sat (γ, x) ∧ v.get γ x = b

/-- A functional observation on the empty footprint. -/
def graph : Assn (model N) (B :: A :: Γ) where
  sat δ := {w | w = SepAlg.emp ∧ v.get δ.1.1 δ.1.2 = δ.2}
  smul_mem π δ _ h :=
    ⟨(congrArg (π • ·) h.1).trans (NomSepAlg.smul_emp π), (v.map π δ.1.1 δ.1.2).trans (congrArg (π • ·) h.2)⟩

/-- Compute the view and call the installed handler. -/
def run : RTm (model N) Γ (.arr B) (.lab (.arr A)) :=
  .lam (.observe B v.graph (.app .stoup (.var .z)))

/-- Drop the entire argument. -/
def forget (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A : sig.Ty) : View N Γ A .unit :=
  ⟨fun _ _ => (), fun _ _ _ => rfl⟩

/-- Retain the second field, even if the first carries private names. -/
def second (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A B : sig.Ty) :
    View N Γ (.prod A B) B :=
  ⟨fun _ x => x.2, fun _ _ _ => rfl⟩

end View
end SSA.RecordEntailment
