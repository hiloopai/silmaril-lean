module

public import Silmaril.SSA.CalculusInstitution.Signature
public import Silmaril.SSA.ImplementationMaps.Syntax.Thms

/-!
# Images of data and witness types in Neel Krishnaswami's assertion calculus

New constructions for *ssa-v2*, notes/lab-assertions.md §7.
See NOTICES/KrishnaswamiSSA. A logical sort in the port is a signature type.
-/

@[expose] public section

namespace SSA.Ref.DataImplementation

open Silmaril.SSA.CalculusInstitution (substTy)
open ImplementationMaps (argument)

/-- Pure instructions can be implemented by open values. Each base sort
has an arbitrary target data type as image. -/
structure Image (S T : Sig) where
  base : S.Base → T.Ty
  pop : ∀ p, Tm T .pure [substTy base (S.psrc p)] (substTy base (S.ptrg p))

namespace Image

variable {S T : Sig} (F : Image S T) {Γ Δ : Ctx S}

abbrev ty : S.Ty → T.Ty := substTy F.base
abbrev ctx (Γ : Ctx S) : Ctx T := Γ.map F.ty

@[reducible] def lab : S.LTy → T.LTy
  | .arr A => .arr (F.ty A)
  | .prod L M => .prod (lab L) (lab M)
  | .top => .top

@[reducible] def sort : S.CTy → T.CTy
  | .lab L => .lab (F.lab L)
  | .reg => .reg

def var : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → Var (F.ctx Γ) (F.ty A)
  | _, _, .z => .z
  | _, _, .s x => .s (var x)

/-- Tabulate by position. Distinct source types may have identical images. -/
def table {P : T.Ty → Type} : (Γ : Ctx S) → (∀ ⦃A⦄, Var Γ A → P (F.ty A)) →
    ∀ ⦃B⦄, Var (F.ctx Γ) B → P B
  | [], _, _, x => nomatch x
  | _ :: _, f, _, .z => f .z
  | _ :: Γ, f, _, .s x => table Γ (fun _ y => f (.s y)) x

def ren (ρ : Ren Γ Δ) : Ren (F.ctx Γ) (F.ctx Δ) :=
  F.table Γ (fun _ x => F.var (ρ x))

def value : {Γ : Ctx S} → {A : S.Ty} → Tm S .pure Γ A → Tm T .pure (F.ctx Γ) (F.ty A)
  | _, _, .var x => .var (F.var x)
  | _, _, .pop p v => (F.pop p).subst (argument (value v))
  | _, _, .unit => .unit
  | _, _, .let_ v w => .let_ (value v) (value w)
  | _, _, .pair v w => .pair (value v) (value w)
  | _, _, .letpair v w => .letpair (value v) (value w)
  | _, _, .inl v => .inl (value v)
  | _, _, .inr v => .inr (value v)
  | _, _, .case v r s => .case (value v) (value r) (value s)
  | _, _, .abort v => .abort (value v)

def sub (σ : Subst Γ Δ) : Subst (F.ctx Γ) (F.ctx Δ) :=
  F.table Γ (fun _ x => F.value (σ x))

end Image
end SSA.Ref.DataImplementation
