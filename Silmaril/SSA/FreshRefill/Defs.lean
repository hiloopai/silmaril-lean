module

public import Silmaril.SSA.ResourceLaws.Refill.Thms

/-! # Fresh vectors in Neel Krishnaswami's sequential λ_lab
New constructions for M7 in theory §§5.1–3. See NOTICES/KrishnaswamiSSA. -/

@[expose] public noncomputable section

namespace SSA.FreshRefill

open Nom SepAlg Ref

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}

/-- The last generated location is at index zero. -/
@[reducible] def context (I : Model N S W) : ℕ → Ctx S → Ctx S
  | 0, Γ => Γ
  | n+1, Γ => context I n (.base I.loc :: Γ)

/-- Extend the environment by distinct names outside D. The order is
remembered in the environment. B collects the names to restrict. -/
def Choices (I : Model N S W) : (n : ℕ) → {Γ : Ctx S} →
    I.env Γ → Finset N → I.env (context I n Γ) → Finset N → Prop
  | 0, _, γ, _, δ, B => δ = γ ∧ B = ∅
  | n+1, Γ, γ, D, δ, B => ∃ x ∉ D, ∃ C,
      Choices I n (Γ := .base I.loc :: Γ) (γ, I.ofName x) (insert x D) δ C ∧ B = insert x C

/-- Availability after n fresh locations, relative to the whole framed state. -/
def Available (n : ℕ) (P : Assn I (A :: context I n Γ)) : Prop :=
  ∀ γ w δ B, Choices I n γ (supp γ ∪ supp w) δ B →
    ∃ a p, p ∈ P.sat (δ, a) ∧ ∃ t, Join w p t

/-- Expand a finite sequence of new using the unmodified region syntax. -/
def generate : (n : ℕ) → {Γ : Ctx S} →
    RTm I (context I n Γ) k .reg → RTm I Γ k .reg
  | 0, _, r => r
  | n+1, _, r => .new (generate n r)

/-- Inhale after generating the vector and return the witness. -/
def introNames (n : ℕ) (P : Assn I (A :: context I n Γ)) : RTm I Γ (.arr A) .reg :=
  generate n (.inhale A P (RTm.exit (.var .z)))

/-- A name- and witness-independent tail. -/
def liftTail : (n : ℕ) → {Γ : Ctx S} →
    RTm I Γ k .reg → RTm I (context I n Γ) k .reg
  | 0, _, r => r
  | n+1, _, r => liftTail n r.wk

/-- Entry condition for the region under n new binders. -/
def freshPre : (n : ℕ) → {Γ : Ctx S} → Assn I Γ → Assn I (context I n Γ)
  | 0, _, F => F
  | n+1, _, F => freshPre n (F.wk.and Assn.fresh)

def liftExit : (n : ℕ) → {Γ : Ctx S} → LTyR I Γ k → LTyR I (context I n Γ) k
  | 0, _, L => L
  | n+1, _, L => liftExit n L.wk

def grade : ℕ → Fx → Fx
  | 0, ε => ε
  | n+1, ε => Fx.detNb.both (grade n ε)

end SSA.FreshRefill
