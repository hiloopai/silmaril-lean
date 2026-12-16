module

public import Silmaril.SSA.ImplementationMaps.Rules.Thms

/-! Syntactic recovery at a reset axiom of Krishnaswami's assertion theory. -/

@[expose] public section

namespace SSA.Ref.ImplementationReset.Recovery

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy}

/-- Keep the contracts, including their freshness designations. -/
def withoutAxioms (U : Specs I) : Specs I := { U with ax := fun _ _ _ _ => False }

/-- The common reset has a typed left inverse on the exit postcondition.
The decoder and its output label may depend on the axiom instance.
The four region typings are the side conditions of stoup-β. -/
inductive Recoverable (V : Specs I) (D : EffAlg I) (L : LTyR I Γ l)
    (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop where
  | mk {k} {K : LTyR I Γ k} {z : RTm I Γ k (.lab l)} {c : RTm I Γ l (.lab k)}
      {a b a' b' : D.E Γ}
      (reset : Der V D (.lab .part K z L)) (decode : Der V D (.lab .part L c K))
      (composite : Der V D (.lab .part L (z.ssubst c) L))
      (inverse : Der V D (.eqLab L (z.ssubst c) .stoup L))
      (left : Der V D (.reg .part L r P a)) (right : Der V D (.reg .part L s P b))
      (leftReset : Der V D (.reg .part K (r.ssubst z) P a'))
      (rightReset : Der V D (.reg .part K (s.ssubst z) P b'))
      (eq : Der V D (.eqReg K (r.ssubst z) (s.ssubst z) P))

/-- Test only the source generators. Frame is handled by derivation
transport. The pinned sequential effect algebra only has weakening,
so check the decoder at every value substitution. -/
def Images (F : Syntax I) (D : EffAlg I) (U V : Specs I) : Prop :=
  ∀ {Γ Δ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → ∀ σ : Subst Γ Δ,
    V.ax (F.label L) (F.term r) (F.term s) (F.assn P) ∨
      Recoverable V D ((F.label L).substS (F.sub σ)) ((F.term r).subst (F.sub σ))
        ((F.term s).subst (F.sub σ)) ((F.assn P).substS (F.sub σ))

end SSA.Ref.ImplementationReset.Recovery
