module

public import Silmaril.SSA.Krishnaswami.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- The tree `c` is safe with the part `q` of the calculus, knowing `D`, for the postcondition of
`L` and the empty postcondition of `stop`. -/
def SafeAtRev {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D c q.1

/-- `Γ | k : L ⊨ r : P`, in the partial mode and with the effect left out.  The names known have
those of the environment and of the part. -/
def CValidRegRev {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    SafeAtRev L γ D (r.den γ) q

/-- `Γ | k : L ⊨ t : M`, in the partial mode and with the effects left out.  The names known have
those of the environment, of the exit and of the part. -/
def CValidLabRev {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → SafeAtRev L γ D (t.den γ e) q

end Ref

end SSA
