module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.ValidTot.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

/-- `Γ | k : L ⊨↓ r : P`, with the effect left out.  The names known have those of the environment
and of the part; the level and the lockset are any that the token of the part allows. -/
def CValidRegT9BA {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → SafeAtTD16 L γ D (r.den γ) q m O

/-- `Γ | k : L ⊨↓ t : M`, with the effects left out. -/
def CValidLabT9BA {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t : CTm9BA T Γ ξ l (.lab k))
    (M : LTyRD16 T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtTD16 L γ D (t.den γ e) q m O

/-! ## SC safety in the total mode, as a safety relation (notes/concurrent/safety.md 4.2) -/

section Rel

variable {l k k' : S.LTy}

/-- The postcondition of a tree whose part has the obligation token `o`, entered with the lockset
`O`, for any family of sets of parts of the calculus.  `postT L γ o O O'` is
`postPT (L.at γ) o O O'`. -/
def postPT (Post : PostL T l) (o : Obs) (O O' : Finset ℕ) : Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ Post y.1 ∧ (o = Obs.none → O' = O)}

/-- SC safety in the total mode, for any postcondition, at a level and a lockset:
`SafeAtT L γ D c q m O` is `SafePT (L.at γ) D c q m O`. -/
def SafePT (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml)
    (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  I.Mt.SafeDTotRev True T.sem T.lvl (fun O' _ => postPT Post q.2 O O') (fun _ _ => ∅) D c q.1 m O

variable (T) in
/-- **The safety relation of SC in the total mode**: a holding is a part of the calculus; the
level and the lockset are any that its obligation token allows. -/
def scTot : SafeRel T where
  Rs := LPart 𝔸 W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe Post D c q := ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → SafePT Post D c q m O

end Rel

end Ref

end SSA
