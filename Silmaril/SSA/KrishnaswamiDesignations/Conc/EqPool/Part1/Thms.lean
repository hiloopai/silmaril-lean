module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPool.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqPool.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPool.lean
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
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)

include hW1 hM hEt hIt

/-- (D9), sequencing: `Pool.LeS.bind_right`, then `Pool.Le.bind_left`. -/
theorem _root_.SSA.Designated.SC.PoolRel.bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ : Monotone Q) (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : PoolRel T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      PoolRel T Q' Sp D' (d x) (d' x) p') :
    PoolRel T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  _root_.SSA.Designated.SC.PoolRel.proof_bind hW1 hM hEt hIt hQ hSp hd hd' hsd hc hk

/-- (D9), the node `fork`: `Pool.LeS.fork`. -/
theorem _root_.SSA.Designated.SC.PoolRel.fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X}
    (hs : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      PoolRel T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      PoolRel T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    PoolRel T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  _root_.SSA.Designated.SC.PoolRel.proof_fork hW1 hM hEt hIt hs hs' hchild hparent

omit hM hEt hIt in
/-- (D10), the frame: `Pool.Equiv.frame`. -/
theorem _root_.SSA.Designated.SC.PoolRel.frame {f pf : Part 𝔸 W T.Fml} (h : PoolRel T Q (fun _ => ∅) D c c' p)
    (hj : Join p f pf) : PoolRel T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  _root_.SSA.Designated.SC.PoolRel.proof_frame hW1 h hj

omit hM hIt in
/-- Names that the trees, the part and the postcondition do not have are forgotten:
`Machine.SafeD.forget_names` and `Pool.EquivS.forget`. -/
theorem _root_.SSA.Designated.SC.PoolRel.forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : PoolRel T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    PoolRel T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  _root_.SSA.Designated.SC.PoolRel.proof_forget hW1 hEt hQ hc hc' hp h

end Fields

/-- (D9), loops, from the congruence of `≤` for loops. -/
theorem _root_.SSA.Designated.SC.PoolRel.dagger (hdag : PoolDaggerLe T) {X Y : Type} [Nominal 𝔸 X]
    [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      PoolRel T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    PoolRel T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p :=
  _root_.SSA.Designated.SC.PoolRel.proof_dagger hdag hJ hc hc' h hsc hx hm

/-- **The equality of pools**, as an equality of thread trees at a part, given the congruence of `≤`
for loops. -/
def _root_.SSA.Designated.SC.EqSem.ofPool (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLe T) :
    EqSem T where
  Rel := PoolRel T
  safe := PoolRel.safe
  refl _ _ _ h := PoolRel.refl h
  symm := PoolRel.symm
  trans := PoolRel.trans
  bind hQ _ hSp hd hd' hsd _ hc hk :=
    PoolRel.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hQ hSp hd hd' hsd hc hk
  dagger _ hJ hc hc' h _ _ _ hsc hx _ hm := PoolRel.dagger hdag hJ hc hc' h hsc hx hm
  fork _ _ _ hs hs' hchild hparent :=
    PoolRel.fork hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hs hs' hchild hparent
  frame _ _ h hj := PoolRel.frame hW1 h hj
  forget hQ hc hc' hp h := PoolRel.forget hW1 (Model.mt_equivariant hE) hQ hc hc' hp h

end Ref

end SSA.Designated
