module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrder.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Conc.EffOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

section Laws

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {π : Pred} {D D' : Finset 𝔸}
  {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

theorem EffAtR.ret {e : I.lab l} (he : supp e ⊆ D) (hπ : (L.fx e).has π) :
    EffAtR π L D (Tree.ret e) q :=
  EffAtR.proof_ret he hπ

theorem EffAtR.bot : EffAtR π L D (⊥ : T.Tr (I.lab l)) q :=
  EffAtR.proof_bot

theorem EffAtR.exits {L' : LTyR T.parts Γ l}
    {Post : Set (I.lab l × Part 𝔸 W T.Fml)} (h : EffAtR π L D c q)
    (hv : _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => Post) (fun _ => ∅) D c q.1)
    (hfx : ∀ y ∈ Post, (L.fx y.1).has π → (L'.fx y.1).has π) : EffAtR π L' D c q :=
  ⟨_root_.SSA.Pool.ValidRuns.conseq (_root_.SSA.Pool.ValidRuns.inter h.1 hv)
    (fun _ y hy => hfx y hy.2 hy.1) fun _ => subset_rfl, h.2⟩

theorem EffAtR.ro_of (hW1 : NomSepAlg.W1 𝔸 W)
    (h : (∃ e : I.lab l, (L.fx e).has .ro ∧ _root_.SSA.Pool.LeRet I.Mt T.sem D c (Tree.ret e) q.1) ∨
      _root_.SSA.Pool.LeRet I.Mt T.sem D c ⊥ q.1) : EffAtR .ro L D c q :=
  EffAtR.proof_ro_of hW1 h

/-- With a start, read-only refinement bounds the thread by an admitted return or by bottom. -/
theorem EffAtR.ro_cases
    (hs : _root_.SSA.Pool.HasStart I.sig (I.lab l) T.sem D q.1) (h : EffAtR .ro L D c q) :
    (∃ e : I.lab l, (L.fx e).has .ro ∧ _root_.SSA.Pool.LeRet I.Mt T.sem D c (Tree.ret e) q.1) ∨
      _root_.SSA.Pool.LeRet I.Mt T.sem D c ⊥ q.1 :=
  EffAtR.proof_ro_cases hs h

end Laws

section Order

variable {l k : S.LTy} {L : LTyR T.parts Γ l}

theorem CEffRegR.of_le (hW1 : NomSepAlg.W1 𝔸 W) {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {δ : Fx}
    (hle : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      _root_.SSA.Pool.LeRet I.Mt T.sem D (r'.den γ) (r.den γ) q.1)
    (h : CEffRegR L r P δ) : CEffRegR L r' P δ :=
  fun π hπ γ q hq D hD hqD => (h π hπ γ q hq D hD hqD).of_le hW1 (hle γ q hq D hD hqD)

theorem CEffLabR.of_le (hW1 : NomSepAlg.W1 𝔸 W) {t t' : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k}
    (hle : ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
      supp q.1 ⊆ D → _root_.SSA.Pool.LeRet I.Mt T.sem D (t'.den γ e) (t.den γ e) q.1)
    (h : CEffLabR L t M) : CEffLabR L t' M :=
  fun π γ e hπ q hq D hD hqD => (h π γ e hπ q hq D hD hqD).of_le hW1 (hle γ e q hq D hD hqD)

end Order

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {l k : S.LTy} {L : LTyR T.parts Γ l} {γ : I.env Γ}
  {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

/-- Transport segment effects and safety to the order on runs when no machine action blocks. -/
theorem EffAt.toRuns (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {π : Pred}
    (h : EffAt (EffSem.std hE hI hW1 hL) π L γ D c q) (hs : SafeAt L γ D c q)
    (hqD : supp q.1 ⊆ D) : EffAtR π L D c q :=
  EffAt.proof_toRuns hnb h hs hqD

theorem CEffReg.toRuns (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx} (hv : CValidReg L r P)
    (he : CEffReg (EffSem.std hE hI hW1 hL) L r P δ) : CEffRegR L r P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAt.toRuns hnb (he π hπ γ q hq D hD hqD) (hv γ q hq D hD hqD) hqD

theorem CEffLab.toRuns (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (hv : CValidLab L t M)
    (he : CEffLab (EffSem.std hE hI hW1 hL) L t M) : CEffLabR L t M :=
  fun π γ e hπ q hq D hD hqD =>
    EffAt.toRuns hnb (he π γ e hπ q hq D hD hqD) (hv γ e q hq D hD hqD) hqD

theorem _root_.SSA.V4b3f8f5b.Ref.CJudg.effR_of_valid (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {𝓔 : CEffAlg T}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : (CJudg.reg .part L r P ε).Valid (EffSem.std hE hI hW1 hL)) :
    CEffRegR L r P (𝓔.fx ε) :=
  CEffReg.toRuns hnb h.1 h.2

theorem _root_.SSA.V4b3f8f5b.Ref.CJudg.effLabR_of_valid (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {𝓔 : CEffAlg T}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (CJudg.lab (𝓔 := 𝓔) .part L t M).Valid (EffSem.std hE hI hW1 hL)) :
    CEffLabR L t M :=
  CEffLab.toRuns hnb h.1 h.2

end FromEff

end SSA.V4b3f8f5b.SC
