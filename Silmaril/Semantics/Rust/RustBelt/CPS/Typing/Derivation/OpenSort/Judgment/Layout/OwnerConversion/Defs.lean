module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Conversion.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

variable {Γ Δ : List VarSort}

mutual
  /-- Expose the structural layout of an ordinary type when needed for
  a conversion. Opaque leaves stay opaque under substitution. -/
  inductive LayoutPointee : Ty Γ → LayoutType Γ → Prop where
    | plain (ty : Ty Γ) : LayoutPointee ty (.plain ty)
    | owned (allocation : Nat) {ty view} : LayoutPointee ty view →
        LayoutPointee (.owned allocation ty) (.owned (.cells allocation) view)
    | shared (κ : LftTerm Γ) {ty view} : LayoutPointee ty view →
        LayoutPointee (.shared κ ty) (.shared κ view)
    | unique (κ : LftTerm Γ) {ty view} : LayoutPointee ty view →
        LayoutPointee (.unique κ ty) (.unique κ view)
    | product {n : Nat} {tys : Types Γ n} {views} : LayoutPointees tys views →
        LayoutPointee (.product tys) (.product views)

  inductive LayoutPointees : {n : Nat} → Types Γ n → LayoutTypes Γ → Prop where
    | nil : LayoutPointees .nil .nil
    | cons {n : Nat} {ty view} {tys : Types Γ n} {views} :
        LayoutPointee ty view → LayoutPointees tys views → LayoutPointees (.cons ty tys) (.cons view views)
end

inductive LayoutPointeeSubtype (E : Edges Γ) (L : LocalLifetimes Γ) : Ty Γ → Ty Γ → Prop where
  | via {a b source target} : LayoutPointee a source → LayoutPointee b target →
      LayoutSubtype E L source target → LayoutPointeeSubtype E L a b

/-- A fixed allocation uses its caller-supplied denominator. A full
owner uses the interpreted pointee size as its denominator. -/
inductive LayoutOwnerMode (Γ : List VarSort) where
  | fixed : LayoutWidth Γ → LayoutOwnerMode Γ
  | full : LayoutOwnerMode Γ

def LayoutOwnerMode.denominator (mode : LayoutOwnerMode Γ) (ty : Ty Γ) : LayoutWidth Γ :=
  match mode with
  | .fixed width => width
  | .full => .sizeOf ty

def LayoutOwnerMode.subst (mode : LayoutOwnerMode Γ) (σ : Substitution Γ Δ) : LayoutOwnerMode Δ :=
  match mode with
  | .fixed width => .fixed (width.subst σ)
  | .full => .full

noncomputable def LayoutOwnerMode.interp {GF : BundledGFunctors} [TypeG GF]
    (mode : LayoutOwnerMode Γ) (ty : Ty Γ) (env : Env GF Γ) : PackedType GF :=
  Shared.OwnedPointer.packedOwnPtr ((mode.denominator ty).interp env) (ty.interp env).ty

/-- An owning hasty entry at the same path, with the allocation mode
encoded even when the syntax spells ownership as a boxed value. -/
inductive LayoutOwnedAt : LayoutPath Γ → LayoutOwnerMode Γ → Ty Γ → LayoutResource Γ → Prop where
  | slice (path : LayoutPath Γ) (mode : LayoutOwnerMode Γ) (ty : Ty Γ) :
      LayoutOwnedAt path mode ty (.owned path (mode.denominator ty) (.typed ty))
  | box (path : LayoutPath Γ) (ty : Ty Γ) :
      LayoutOwnedAt path .full ty (path.hasty (.box ty))
  | own (path : LayoutPath Γ) (allocation : Nat) (ty : Ty Γ) :
      LayoutOwnedAt path (.fixed (.cells allocation)) ty (path.hasty (.owned allocation ty))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
