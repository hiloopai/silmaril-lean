module

public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRSeg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V4b3f8f5b.SC

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

/-- Every admitted return respects the exit effect. The principal tree satisfies the selected run predicate. -/
def EffAtR (π : Pred) {l : S.LTy} (L : LTyR T.parts Γ l) (D : Finset 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  ExitsAt π L D c q ∧ Pool.UnitR I.Mt T.sem π D c q.1

/-- Run effects for a region at every supported environment and part in its precondition. -/
def CEffRegR {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) (δ : Fx) : Prop :=
  ∀ π : Pred, δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    supp q.1 ⊆ D → EffAtR π L D (r.den γ) q

/-- Run effects for a label at every admitted entry, including its entry-specific effect. -/
def CEffLabR {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (π : Pred) (γ : I.env Γ) (e : I.lab k), (M.fx e).has π → ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D → EffAtR π L D (t.den γ e) q

section Laws

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {π : Pred} {D D' : Finset 𝔸}
  {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

theorem EffAtR.of_le (hW1 : NomSepAlg.W1 𝔸 W)
    (hle : _root_.SSA.Pool.LeRet I.Mt T.sem D c' c q.1) (h : EffAtR π L D c q) : EffAtR π L D c' q :=
  ⟨h.1.of_le hW1 hle, Pool.UnitR.of_le hle h.2⟩

theorem EffAtR.iff_of_equiv (hW1 : NomSepAlg.W1 𝔸 W)
    (h : _root_.SSA.Pool.EquivRet I.Mt T.sem D c c' q.1) : EffAtR π L D c q ↔ EffAtR π L D c' q :=
  ⟨EffAtR.of_le hW1 h.2, EffAtR.of_le hW1 h.1⟩

theorem EffAtR.mono (h : EffAtR π L D c q) (hD : D ⊆ D') : EffAtR π L D' c q :=
  ⟨_root_.SSA.Pool.ValidRuns.mono h.1 hD, Pool.UnitR.mono h.2 hD⟩

theorem EffAtR.of_ro (hx : ExitsAt π L D c q)
    (h : _root_.SSA.Pool.RoR I.Mt T.sem D c q.1) : EffAtR π L D c q :=
  ⟨hx, Pool.UnitR.of_ro h π⟩

end Laws

end SSA.V4b3f8f5b.SC
