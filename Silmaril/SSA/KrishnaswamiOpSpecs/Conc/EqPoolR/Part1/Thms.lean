module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Defs
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)

include hW1 hM hEt hIt

/-- (D9), sequencing: `Pool.LeR.bind_right`, then `Pool.LeRet.bind_left`. -/
theorem _root_.SSA.Designated.SC.PoolRelR.bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ : Monotone Q) (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : PoolRelR T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      PoolRelR T Q' Sp D' (d x) (d' x) p') :
    PoolRelR T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  _root_.SSA.Designated.SC.PoolRelR.proof_bind hW1 hM hEt hIt hQ hSp hd hd' hsd hc hk

/-- (D9), loops: `Pool.LeRet.dagger`. -/
theorem _root_.SSA.Designated.SC.PoolRelR.dagger
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      PoolRelR T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    PoolRelR T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p :=
  _root_.SSA.Designated.SC.PoolRelR.proof_dagger hW1 hM hEt hIt hJ hc hc' h hsc hx hm

/-- (D9), the node `fork`: `Pool.LeR.fork`. -/
theorem _root_.SSA.Designated.SC.PoolRelR.fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X} (hSp : Monotone Sp)
    (hs : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      PoolRelR T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      PoolRelR T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    PoolRelR T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  _root_.SSA.Designated.SC.PoolRelR.proof_fork hW1 hM hEt hIt hSp hs hs' hchild hparent

omit hM hEt hIt in
/-- (D10), the frame: `Pool.EquivRet.frame`. -/
theorem _root_.SSA.Designated.SC.PoolRelR.frame {f pf : Part 𝔸 W T.Fml}
    (h : PoolRelR T Q (fun _ => ∅) D c c' p) (hj : Join p f pf) :
    PoolRelR T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  _root_.SSA.Designated.SC.PoolRelR.proof_frame hW1 h hj

omit hM hIt in
/-- Names that the trees, the part and the postcondition do not have are forgotten:
`Machine.SafeDRev.forget_names` and `Pool.EquivR.forget`. -/
theorem _root_.SSA.Designated.SC.PoolRelR.forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : PoolRelR T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    PoolRelR T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  _root_.SSA.Designated.SC.PoolRelR.proof_forget hW1 hEt hQ hc hc' hp h

end Fields

/-- **The equality of pools on runs**, as an equality of thread trees at a part. -/
def _root_.SSA.Designated.SC.EqSem.poolR (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : EqSem T where
  Rel := PoolRelR T
  safe := PoolRelR.safe
  refl _ hSp _ h := PoolRelR.refl hSp h
  symm := PoolRelR.symm
  trans := PoolRelR.trans
  bind hQ _ hSp hd hd' hsd _ hc hk :=
    PoolRelR.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hQ hSp hd hd' hsd hc hk
  dagger _ hJ hc hc' h _ _ _ hsc hx _ hm :=
    PoolRelR.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hJ hc hc' h hsc hx hm
  fork _ hSp _ hs hs' hchild hparent :=
    PoolRelR.fork hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hSp hs hs' hchild hparent
  frame _ _ h hj := PoolRelR.frame hW1 h hj
  forget hQ hc hc' hp h := PoolRelR.forget hW1 (Model.mt_equivariant hE) hQ hc hc' hp h

/-- Pools that show the same and are stuck at the same states show the same. -/
theorem _root_.SSA.Designated.SC.PoolEqAtR.poolEqAt {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : PoolEqAtR r r' P) : PoolEqAt r r' P :=
  fun γ q hq D hD hqD => ⟨(h γ q hq D hD hqD).1.1, (h γ q hq D hD hqD).2.1⟩

end Ref

end SSA.Designated
