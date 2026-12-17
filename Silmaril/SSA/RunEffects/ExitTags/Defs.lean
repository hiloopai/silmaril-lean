module

public import Silmaril.SSA.RunEffects.Reservation.Defs
public import Silmaril.SSA.RunEffects.Typing.Defs

/-!
# The two clauses of an effect

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.1 at `0af874d6671c7b922dcf4a89ff9b70799fc559a2`.
Silmaril implements the exit tag separately from both the tree predicate
and the safety triple. Neither half of the effect inspects the token.
-/

@[expose] public section

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- All run results have the requested destination tag. -/
def Exits (π : Pred) (L : LTyR T.parts Γ l) (D : Finset A)
    (c : T.Tr (I.lab l)) (p : Part A W T.Fml) : Prop :=
  Pool.ValidRuns I.Mt T.sem (fun _ => {y | (L.fx y.1).has π}) (fun _ => ∅) D c p

/-- The token in the logical part is deliberately unused. -/
def EffAtR (π : Pred) (L : LTyR T.parts Γ l) (D : Finset A)
    (c : T.Tr (I.lab l)) (q : LPart A W T.Fml) : Prop :=
  Exits π L D c q.1 ∧ UnitR I.Mt T.sem D c q.1 π

/-- Test all claimed predicates at every admitted part and name reservation. -/
def CEffReg (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) (δ : Fx) : Prop :=
  ∀ π, δ.has π → ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
    EffAtR π L D (r.den γ) q

/-- The incoming label selects the claimed predicates. -/
def CEffLab (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k)) (N : LTyR T.parts Γ k) : Prop :=
  ∀ π γ e, (N.fx e).has π → ∀ q ∈ N.at γ e, ∀ D : Finset A, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → EffAtR π L D (t.den γ e) q

def Reg (μ : Mode) (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) (δ : Fx) : Prop :=
  (safety T μ).ValidReg L r P ∧ CEffReg L r P δ

def Lab (μ : Mode) (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (N : LTyR T.parts Γ k) : Prop :=
  (safety T μ).ValidLab L t N ∧ CEffLab L t N

/-- Interpret exactly the typing forms of the existing judgement syntax. -/
def Typed {𝓔 : CEffAlg T} : CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Reg μ L r P (𝓔.fx ε)
  | .lab μ L t N => Lab μ L t N
  | .eqReg .. | .eqLab .. => False

end SSA.RunEffects.Reserved
