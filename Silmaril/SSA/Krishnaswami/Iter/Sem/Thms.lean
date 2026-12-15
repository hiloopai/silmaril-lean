module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/Sem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_iter: interpretation in an indexed Elgot Freyd category (proofs.md §3.1)

Types denote objects of `V`, a context denotes the product of its types, a pure term denotes a
map of `V`, and a term denotes a computation of the indexed Elgot Freyd category.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- The object denoted by a type, given the objects denoted by the base types. -/
@[reducible]
def Ty.interp {B : Type} (base : B → V) : Ty B → V
  | .base X => base X
  | .unit => 𝟙_ V
  | .prod A B => A.interp base ⊗ B.interp base
  | .zero => 𝟘_ V
  | .sum A B => A.interp base ⊕ₒ B.interp base

/-- An interpretation of a signature in an indexed Elgot Freyd category (proofs.md §1.1). -/
structure Interp (S : Sig) (K : IndexedElgotFreyd.{w} V) where
  base : S.Base → V
  pop (p : S.POp) : (S.psrc p).interp base ⟶ (S.ptrg p).interp base
  eop (f : S.EOp) : K.Hom ((S.esrc f).interp base) ((S.etrg f).interp base)

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-- The object denoted by a type. -/
abbrev ty (A : S.Ty) : V := A.interp I.base

/-- The object denoted by a context: the product of its types, newest variable last. -/
@[reducible]
def ctx : Ctx S → V
  | [] => 𝟙_ V
  | A :: Γ => ctx Γ ⊗ I.ty A

@[simp] theorem ctx_nil : I.ctx [] = 𝟙_ V := rfl

@[simp] theorem ctx_cons (A : S.Ty) (Γ : Ctx S) : I.ctx (A :: Γ) = I.ctx Γ ⊗ I.ty A := rfl

/-- A variable denotes a projection. -/
def var : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → (I.ctx Γ ⟶ I.ty A)
  | _ :: Γ, _, .z => snd (I.ctx Γ) _
  | B :: Γ, _, .s x => fst (I.ctx Γ) (I.ty B) ≫ var x

@[simp] theorem var_z {Γ : Ctx S} {A : S.Ty} : I.var (Var.z : Var (A :: Γ) A) = snd _ _ := rfl

@[simp] theorem var_s {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) :
    I.var (Var.s (B := B) x) = fst _ _ ≫ I.var x := rfl

/-- The map `Γ × (A × B) → (Γ × A) × B` that turns a context extended by a pair into a context
extended by two variables.  It is given by the universal property of the product. -/
abbrev unpair (Γ A B : V) : Γ ⊗ (A ⊗ B) ⟶ (Γ ⊗ A) ⊗ B :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)

/-- `⟦v⟧ₚ`: a pure term denotes a map of `V`. -/
def interpP : {Γ : Ctx S} → {A : S.Ty} → Tm S .pure Γ A → (I.ctx Γ ⟶ I.ty A)
  | _, _, .var x => I.var x
  | _, _, .pop p v => interpP v ≫ I.pop p
  | _, _, .let_ v w => lift (𝟙 _) (interpP v) ≫ interpP w
  | _, _, .unit => toUnit _
  | _, _, .pair v w => lift (interpP v) (interpP w)
  | _, _, .letpair v w => lift (𝟙 _) (interpP v) ≫ unpair _ _ _ ≫ interpP w
  | _, _, .inl v => interpP v ≫ Distributive.inl _ _
  | _, _, .inr v => interpP v ≫ Distributive.inr _ _
  | _, _, .case v w₁ w₂ => lift (𝟙 _) (interpP v) ≫ Distributive.case (interpP w₁) (interpP w₂)
  | _, _, .abort v => lift (𝟙 _) (interpP v) ≫ Distributive.abort

/-- `⟦a⟧`: a term denotes a computation. -/
def interp : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → K.Hom (I.ctx Γ) (I.ty A)
  | _, _, _, .var x => K.pure (I.var x)
  | _, _, _, .pop p a => K.bind (interp a) (K.pure (snd _ _ ≫ I.pop p))
  | _, _, _, .eop f a => K.bind (interp a) (K.reidx (snd _ _) (I.eop f))
  | _, _, _, .let_ a b => K.bind (interp a) (interp b)
  | _, _, _, .unit => K.pure (toUnit _)
  | _, _, _, .pair a b =>
      K.bind (interp a) (K.bind (K.reidx (fst _ _) (interp b))
        (K.pure (lift (fst _ _ ≫ snd _ _) (snd _ _))))
  | _, _, _, .letpair a c => K.bind (interp a) (K.reidx (unpair _ _ _) (interp c))
  | _, _, _, .inl a => K.bind (interp a) (K.pure (snd _ _ ≫ Distributive.inl _ _))
  | _, _, _, .inr a => K.bind (interp a) (K.pure (snd _ _ ≫ Distributive.inr _ _))
  | _, _, _, .case a b c => K.bind (interp a) (K.case (interp b) (interp c))
  | _, _, _, .abort a => K.bind (interp a) K.abort
  | _, _, _, .iter a b => K.bind (interp a) (K.iter (interp b))

/-! ## Renamings and substitutions denote maps of contexts -/

/-- The map of contexts denoted by a renaming. -/
def ren {Δ : Ctx S} : {Γ : Ctx S} → Ren Γ Δ → (I.ctx Δ ⟶ I.ctx Γ)
  | [], _ => toUnit _
  | _ :: _, ρ => lift (ren fun _ x => ρ (.s x)) (I.var (ρ .z))

/-- The map of contexts denoted by a pure substitution, `⟦σ⟧ₚ`. -/
def subst {Δ : Ctx S} : {Γ : Ctx S} → Subst Γ Δ → (I.ctx Δ ⟶ I.ctx Γ)
  | [], _ => toUnit _
  | _ :: _, σ => lift (subst fun _ x => σ (.s x)) (I.interpP (σ .z))

end Interp

end SSA
