module

public import Silmaril.SSA.RunCong.Interface.EqPoolRuns.Defs
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms
public import Silmaril.SSA.RunCong.Frame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
import Silmaril.Proofs.SSA.RunCong.Interface.EqPoolRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

@[expose] public section
-- Register the source namespaces for exports across historical releases.
namespace SSA.SC.PoolRel
end SSA.SC.PoolRel

namespace SSA.SC.PoolRelRuns
end SSA.SC.PoolRelRuns

namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- A tree that is valid on runs is so for any result. -/
theorem _root_.SSA.Ref.validRuns_any (h : Pool.ValidRuns I.Mt T.sem Q Sp D c p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) Sp D c p :=
  RunCong.Proofs.validRuns_any h

theorem _root_.SSA.SC.PoolRelRuns.safe (h : PoolRelRuns T Q Sp D c c' p) :
    Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
  h.1

/-- The relation with (S) is inside the relation with (R). -/
theorem _root_.SSA.SC.PoolRel.poolRelRuns (hQ : Monotone Q) (hSp : Monotone Sp)
    (h : PoolRelR T Q Sp D c c' p) : PoolRelRuns T Q Sp D c c' p :=
  ⟨h.1.validRuns (fun _ _ hD => hQ hD) fun _ _ hD => hSp hD,
    h.2.1.validRuns (fun _ _ hD => hQ hD) fun _ _ hD => hSp hD, h.2.2⟩

/-- (D8), `Pool.LeR.refl` -/
theorem _root_.SSA.SC.PoolRelRuns.refl (h : Pool.ValidRuns I.Mt T.sem Q Sp D c p) :
    PoolRelRuns T Q Sp D c c p :=
  ⟨h, h, Pool.EquivR.refl (_root_.SSA.Ref.validRuns_any h)⟩

/-- (D8) -/
theorem _root_.SSA.SC.PoolRelRuns.symm (h : PoolRelRuns T Q Sp D c c' p) :
    PoolRelRuns T Q Sp D c' c p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- (D8) -/
theorem _root_.SSA.SC.PoolRelRuns.trans (h : PoolRelRuns T Q Sp D c c' p)
    (h' : PoolRelRuns T Q Sp D c' c'' p) : PoolRelRuns T Q Sp D c c'' p :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)
include hW1 hM hEt hIt

/-- (D9), sequencing: `Pool.LeR.bind_right_runs`, then `Pool.LeRet.bind_left`. -/
theorem _root_.SSA.SC.PoolRelRuns.bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {sd : Finset 𝔸} {d d' : X → T.Tr Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : PoolRelRuns T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      PoolRelRuns T Q' Sp D' (d x) (d' x) p') :
    PoolRelRuns T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  RunCong.Proofs.bind hW1 hM hEt hIt hd hd' hsd hc hk

/-- (D9), loops: `Pool.LeRet.dagger_runs_of`, from the two infinite clauses. -/
theorem _root_.SSA.SC.PoolRelRuns.dagger (hdag : PoolDaggerInf T)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hQ : Monotone Q) (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      PoolRelRuns T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    PoolRelRuns T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p :=
  RunCong.Proofs.dagger hW1 hM hEt hIt hdag hQ hJ hc hc' h hsc hx hm

/-- (D9), the node `fork`: `Pool.LeR.fork`. -/
theorem _root_.SSA.SC.PoolRelRuns.fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X}
    (hs : Pool.ValidRuns I.Mt T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : Pool.ValidRuns I.Mt T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      PoolRelRuns T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      PoolRelRuns T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    PoolRelRuns T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  RunCong.Proofs.fork hW1 hM hEt hIt hs hs' hchild hparent

omit hM hEt hIt in
/-- (D10), the frame: `Pool.ValidRuns.frame` and `Pool.EquivRet.frame_runs`. -/
theorem _root_.SSA.SC.PoolRelRuns.frame {f pf : Part 𝔸 W T.Fml}
    (h : PoolRelRuns T Q (fun _ => ∅) D c c' p) (hj : Join p f pf) :
    PoolRelRuns T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  ⟨h.1.frame hW1 T.sem_smul hj, h.2.1.frame hW1 T.sem_smul hj,
    Pool.EquivRet.frame_runs hW1 T.sem_smul h.2.2 hj⟩

omit hM hIt in
/-- Names that the trees, the part and the postcondition do not have are forgotten:
`Pool.ValidRuns.forget_const`, `Pool.ValidRuns.names` and `Pool.EquivR.forget`. -/
theorem _root_.SSA.SC.PoolRelRuns.forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (h : PoolRelRuns T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    PoolRelRuns T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  RunCong.Proofs.forget hW1 hEt hQ hc hc' h

end Fields

/-- **The equality of pools on runs, for trees valid on runs**, as an equality of thread trees at a
part, from the two infinite clauses of the congruence for loops. -/
def _root_.SSA.SC.EqSemRuns.ofPool (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (hdag : PoolDaggerInf T) :
    EqSemRuns T where
  Rel := PoolRelRuns T
  safe := _root_.SSA.SC.PoolRelRuns.safe
  refl _ _ _ h := _root_.SSA.SC.PoolRelRuns.refl h
  symm := _root_.SSA.SC.PoolRelRuns.symm
  trans := _root_.SSA.SC.PoolRelRuns.trans
  bind _ _ _ hd hd' hsd _ hc hk :=
    _root_.SSA.SC.PoolRelRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hd hd' hsd hc hk
  dagger hQ hJ hc hc' h _ _ _ hsc hx _ hm :=
    _root_.SSA.SC.PoolRelRuns.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hdag hQ hJ hc hc' h hsc hx hm
  fork _ _ _ hs hs' hchild hparent :=
    _root_.SSA.SC.PoolRelRuns.fork hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) hs hs' hchild hparent
  frame _ _ h hj := _root_.SSA.SC.PoolRelRuns.frame hW1 h hj
  forget hQ hc hc' _ h := _root_.SSA.SC.PoolRelRuns.forget hW1 (Model.mt_equivariant hE) hQ hc hc' h

namespace EqSemRuns
export _root_.SSA.SC.EqSemRuns (ofPool)
end EqSemRuns

namespace PoolRelRuns
export _root_.SSA.SC.PoolRelRuns (safe refl symm trans bind dagger)
end PoolRelRuns

end SSA.Designated.SC

namespace SSA.Designated.SC.PoolRelR
export _root_.SSA.SC.PoolRel (poolRelRuns)
end SSA.Designated.SC.PoolRelR
