module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ValidTot.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

/-- The postcondition of a region whose part has the obligation token `o`, entered with the
lockset `O`: at an exit with the lockset `O'` the part, with the token at `O'`, is in the assertion
of the exit; a thread with no token has not changed its lockset. -/
def postT {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ)
    (O' : Finset ℕ) : Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 ∧ (o = Obs.none → O' = O)}

/-- The tree `c` is safe with no infinite run with the part `q` of the calculus, knowing `D`, at
the level `m` and with the lockset `O`, for the postcondition of `L` and the empty postcondition of
`stop`. -/
def SafeAtT {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  I.Mt.SafeDTotRev True T.sem T.lvl (fun O' _ => postT L γ q.2 O O') (fun _ _ => ∅) D c q.1 m O

/-- `Γ | k : L ⊨↓ r : P`, with the effect left out.  The names known have those of the environment
and of the part; the level and the lockset are any that the token of the part allows. -/
def _root_.SSA.Designated.SC.CValidRegT {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → SafeAtT L γ D (r.den γ) q m O

/-- `Γ | k : L ⊨↓ t : M`, with the effects left out. -/
def _root_.SSA.Designated.SC.CValidLabT {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtT L γ D (t.den γ e) q m O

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
def _root_.SSA.Designated.SC.SafePT (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml)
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

end SSA.Designated
