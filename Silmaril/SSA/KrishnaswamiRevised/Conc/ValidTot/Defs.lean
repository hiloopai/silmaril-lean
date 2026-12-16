module

public import Silmaril.SSA.Krishnaswami.Conc.ValidTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- The tree `c` is safe with no infinite run with the part `q` of the calculus, knowing `D`, at
the level `m` and with the lockset `O`, for the postcondition of `L` and the empty postcondition of
`stop`. -/
def SafeAtTRev {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) (m : WithTop ℕ) (O : Finset ℕ) : Prop :=
  I.Mt.SafeDTotRev True T.sem T.lvl (fun O' _ => postT L γ q.2 O O') (fun _ _ => ∅) D c q.1 m O

/-- `Γ | k : L ⊨↓ r : P`, with the effect left out.  The names known have those of the environment
and of the part; the level and the lockset are any that the token of the part allows. -/
def CValidRegTRev {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O → SafeAtTRev L γ D (r.den γ) q m O

/-- `Γ | k : L ⊨↓ t : M`, with the effects left out. -/
def CValidLabTRev {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ), q.2.Allows m O →
      SafeAtTRev L γ D (t.den γ e) q m O

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

/-- Safety in the total mode is safety in the partial mode. -/
theorem SafeAtTRev.safeAt {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (h : SafeAtTRev L γ D c q m O) : SafeAtRev L γ D c q :=
  Machine.SafeDRev.conseq (Machine.SafeDTotRev.safeD h) (fun _ _ ⟨O', hy, _⟩ => ⟨O', hy⟩)
    fun _ _ ⟨_, hy⟩ => hy.elim

/-- forget-↓, for a region. -/
theorem CValidRegTRev.forget {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : CValidRegTRev L r P) :
    CValidRegRev L r P := fun γ q hq D hD hqD => by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h γ q hq D hD hqD m O ha).safeAt

/-- forget-↓, for a label term. -/
theorem CValidLabTRev.forget {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CValidLabTRev L t M) : CValidLabRev L t M := fun γ e q hq D hD hqD => by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h γ e q hq D hD hqD m O ha).safeAt

end Laws

end Ref

end SSA
