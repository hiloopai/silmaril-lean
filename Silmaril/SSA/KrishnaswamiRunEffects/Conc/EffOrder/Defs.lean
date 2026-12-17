module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeg.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.StepRuns.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolValidRo.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrder.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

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

def _root_.SSA.Designated.SC.postX {l : S.LTy} (L : LTyR T.parts Γ l) (π : Pred) :
    Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | (L.fx y.1).has π}

def _root_.SSA.Designated.SC.ExitsAt (π : Pred) {l : S.LTy} (L : LTyR T.parts Γ l) (D : Finset 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => postX L π) (fun _ => ∅) D c q.1

def _root_.SSA.Designated.SC.EffAtR (π : Pred) {l : S.LTy} (L : LTyR T.parts Γ l) (D : Finset 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  ExitsAt π L D c q ∧ _root_.SSA.Pool.UnitR I.Mt T.sem π D c q.1

def _root_.SSA.Designated.SC.CEffRegR {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) (δ : Fx) : Prop :=
  ∀ π : Pred, δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    supp q.1 ⊆ D → EffAtR π L D (r.den γ) q

def _root_.SSA.Designated.SC.CEffLabR {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (π : Pred) (γ : I.env Γ) (e : I.lab k), (M.fx e).has π → ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D → EffAtR π L D (t.den γ e) q

section Laws

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {π : Pred} {D D' : Finset 𝔸}
  {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

theorem _root_.SSA.Designated.SC.ExitsAt.univ (h : ExitsAt π L D c q) :
    _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D c q.1 :=
  _root_.SSA.Pool.ValidRuns.conseq h (fun _ => Set.subset_univ _) fun _ => subset_rfl

theorem _root_.SSA.Designated.SC.ExitsAt.of_le (hW1 : NomSepAlg.W1 𝔸 W)
    (hle : _root_.SSA.Pool.LeRet I.Mt T.sem D c' c q.1) (h : ExitsAt π L D c q) : ExitsAt π L D c' q :=
  _root_.SSA.Pool.LeR.validRuns hW1 (fun _ _ _ _ _ _ he => he) hle h

theorem _root_.SSA.Designated.SC.EffAtR.of_le (hW1 : NomSepAlg.W1 𝔸 W)
    (hle : _root_.SSA.Pool.LeRet I.Mt T.sem D c' c q.1) (h : EffAtR π L D c q) : EffAtR π L D c' q :=
  ⟨h.1.of_le hW1 hle, _root_.SSA.Pool.UnitR.of_le hle h.2⟩

theorem _root_.SSA.Designated.SC.EffAtR.iff_of_equiv (hW1 : NomSepAlg.W1 𝔸 W)
    (h : _root_.SSA.Pool.EquivRet I.Mt T.sem D c c' q.1) : EffAtR π L D c q ↔ EffAtR π L D c' q :=
  ⟨EffAtR.of_le hW1 h.2, EffAtR.of_le hW1 h.1⟩

theorem _root_.SSA.Designated.SC.EffAtR.mono (h : EffAtR π L D c q) (hD : D ⊆ D') : EffAtR π L D' c q :=
  ⟨_root_.SSA.Pool.ValidRuns.mono h.1 hD, _root_.SSA.Pool.UnitR.mono h.2 hD⟩

theorem _root_.SSA.Designated.SC.EffAtR.of_ro (hx : ExitsAt π L D c q)
    (h : _root_.SSA.Pool.RoR I.Mt T.sem D c q.1) : EffAtR π L D c q :=
  ⟨hx, _root_.SSA.Pool.UnitR.of_ro h π⟩

end Laws

end Ref

end SSA.Designated
