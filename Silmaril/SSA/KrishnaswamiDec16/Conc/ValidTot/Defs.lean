module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesTotal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

/-- The postcondition of a region whose part has the obligation token `o`, entered with the
lockset `O`: at an exit with the lockset `O'` the part, with the token at `O'`, is in the assertion
of the exit; a thread with no token has not changed its lockset. -/
def postTD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ)
    (O' : Finset ℕ) : Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 ∧ (o = Obs.none → O' = O)}

/-- The tree `c` is safe with no infinite run with the part `q` of the calculus, knowing `D`, at
the level `m` and with the lockset `O`, for the postcondition of `L` and the empty postcondition of
`stop`. -/
def SafeAtTD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  I.Mt.SafeDTotRev True T.sem T.lvl (fun O' _ => postTD16 L γ q.2 O O') (fun _ _ => ∅) D c q.1 m O

/-- `Γ | k : L ⊨↓ r : P`, with the effect left out.  The names known have those of the environment
and of the part; the level and the lockset are any that the token of the part allows. -/
def CValidRegTD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → SafeAtTD16 L γ D (r.den γ) q m O

/-- `Γ | k : L ⊨↓ t : M`, with the effects left out. -/
def CValidLabTD16 {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t : CTmD16 T Γ l (.lab k))
    (M : LTyRD16 T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtTD16 L γ D (t.den γ e) q m O

end Ref

end SSA
