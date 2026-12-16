module

public import Silmaril.SSA.BaseRuleRepair.Records.Thms

/-!
# Necessary conditions for separating record equations

New results for Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §1.9.
See NOTICES/KrishnaswamiSSA for the attribution and pinned revision.
-/

@[expose] public section
namespace SSA.RecordObstruction
open SepAlg
section Parts
variable {W : Type} [SepAlg W]

/-- Parts in the given domain that can be framed to the same whole.
The two frames need not be equal. -/
def Edge (D : Set W) (p q : W) : Prop :=
  p ∈ D ∧ q ∈ D ∧ ∃ w f g, Join f p w ∧ Join g q w

/-- Some connected component of the union reaches both exclusive domains. -/
def Crosses (X Y : Set W) : Prop :=
  ∃ p ∈ X \ Y, ∃ q ∈ Y \ X, Relation.ReflTransGen (Edge (X ∪ Y)) p q

end Parts

open Nom Ref
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy}

/-- A two-valued witness with empty support. Entry arguments may still carry names. -/
abbrev Bit : S.Ty := .sum .unit .unit

/-- The witness selects which record supplies the precondition at each entry. -/
def tagged (M N : LTyR I Γ k) : LTyR I (Bit :: Γ) k :=
  (M.wk.and (Assn.eqTop (.inl .unit))).meet (N.wk.and (Assn.eqTop (.inr .unit)))

/-- An underivable final label equation with both of the §4.1 partial typings. -/
structure Separation (Sg : Specs I) (E : EffAlg I) (L : LTyR I Γ l)
    (t u : RTm I Γ l (.lab k)) (M : LTyR I Γ k) : Prop where
  left : Der Sg E (.lab .part L t (M.set .none))
  right : Der Sg E (.lab .part L u (M.set .none))
  fails : ¬ Der Sg E (.eqLab L t u M)

end SSA.RecordObstruction
