module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPool.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqPool.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)

include hW1 hM hEt hIt

/-- (D9), sequencing: `Pool.LeS.bind_right`, then `Pool.Le.bind_left`. -/
theorem PoolRelRev.bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ : Monotone Q) (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : PoolRelRev T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      PoolRelRev T Q' Sp D' (d x) (d' x) p') :
    PoolRelRev T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  PoolRelRev.proof_bind hW1 hM hEt hIt hQ hSp hd hd' hsd hc hk

/-- (D9), the node `fork`: `Pool.LeS.fork`. -/
theorem PoolRelRev.fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X}
    (hs : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      PoolRelRev T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      PoolRelRev T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    PoolRelRev T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  PoolRelRev.proof_fork hW1 hM hEt hIt hs hs' hchild hparent

omit hM hEt hIt in
/-- (D10), the frame: `Pool.Equiv.frame`. -/
theorem PoolRelRev.frame {f pf : Part 𝔸 W T.Fml} (h : PoolRelRev T Q (fun _ => ∅) D c c' p)
    (hj : Join p f pf) : PoolRelRev T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  PoolRelRev.proof_frame hW1 h hj

omit hM hIt in
/-- Names that the trees, the part and the postcondition do not have are forgotten:
`Machine.SafeD.forget_names` and `Pool.EquivS.forget`. -/
theorem PoolRelRev.forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : PoolRelRev T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    PoolRelRev T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  PoolRelRev.proof_forget hW1 hEt hQ hc hc' hp h

end Fields

/-- (D9), loops, from the congruence of `≤` for loops. -/
theorem PoolRelRev.dagger (hdag : PoolDaggerLeRev T) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      PoolRelRev T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    PoolRelRev T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p :=
  PoolRelRev.proof_dagger hdag hJ hc hc' h hsc hx hm

/-- **The equality of pools**, as an equality of thread trees at a part, given the congruence of `≤`
for loops. -/
def EqSemRev.ofPool (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerLeRev T) :
    EqSemRev T where
  Rel := PoolRelRev T
  safe := PoolRelRev.safe
  refl _ _ _ h := PoolRelRev.refl h
  symm := PoolRelRev.symm
  trans := PoolRelRev.trans
  bind hQ _ hSp hd hd' hsd _ hc hk :=
    PoolRelRev.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hQ hSp hd hd' hsd hc hk
  dagger _ hJ hc hc' h _ _ _ hsc hx _ hm := PoolRelRev.dagger hdag hJ hc hc' h hsc hx hm
  fork _ _ _ hs hs' hchild hparent :=
    PoolRelRev.fork hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hs hs' hchild hparent
  frame _ _ h hj := PoolRelRev.frame hW1 h hj
  forget hQ hc hc' hp h := PoolRelRev.forget hW1 (Model.mt_equivariant hE) hQ hc hc' hp h

end Ref

end SSA
