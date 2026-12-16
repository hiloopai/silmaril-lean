module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEq.lean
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

variable (hEt : I.Mt.Equivariant) (hIt : I.Mt.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

/-- (D9), the node `fork`: `TEq.thr'`. -/
theorem _root_.SSA.Designated.SC.TEqMono.fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X}
    (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D)
    (hs : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      TEqMono T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      TEqMono T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    TEqMono T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  _root_.SSA.Designated.SC.TEqMono.proof_fork hQ hSp hp hs hs' hchild hparent

include hIt hW1 in
/-- (D10), the frame: `TEq.frame`. -/
theorem _root_.SSA.Designated.SC.TEqMono.frame {f pf : Part 𝔸 W T.Fml} (hpf : supp pf ⊆ D)
    (h : TEqMono T Q (fun _ => ∅) D c c' p) (hj : Join p f pf) :
    TEqMono T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  _root_.SSA.Designated.SC.TEqMono.proof_frame hIt hW1 hpf h hj

include hEt hIt hW1 in
/-- Names that the trees, the part and the postcondition do not have are forgotten:
`TEq.forget_names`. -/
theorem _root_.SSA.Designated.SC.TEqMono.forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : TEqMono T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    TEqMono T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  _root_.SSA.Designated.SC.TEqMono.proof_forget hEt hIt hW1 hQ hc hc' hp h

end Fields

/-- (D9), loops, from the congruence of `≈_T` for loops (`TEq.dagger`). -/
theorem _root_.SSA.Designated.SC.TEqMono.dagger (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hQ : Monotone Q) (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      TEqMono T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    TEqMono T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p :=
  ⟨hQ, monotone_const, Machine.TEqRev.dagger (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    hQ hJ monotone_const hc hc' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2) hsc hx hm⟩

/-- **Equality at a type**, as an equality of thread trees at a part, at postconditions that are
monotone in the names known. -/
def _root_.SSA.Designated.SC.EqSem.ofTEq (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : EqSem T where
  Rel := TEqMono T
  safe := TEqMono.safe
  refl hQ hSp hp h := TEqMono.refl (Model.mt_noInvent hI hW1) hW1 hQ hSp hp h
  symm := TEqMono.symm
  trans h h' :=
    TEqMono.trans (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 h h'
  bind _ hQ' hSp hd hd' hsd _ hc hk :=
    TEqMono.bind (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 hQ' hSp hd hd' hsd hc hk
  dagger hQ hJ hc hc' h _ _ _ hsc hx _ hm := TEqMono.dagger hE hI hW1 hQ hJ hc hc' h hsc hx hm
  fork hQ hSp hp hs hs' hchild hparent := TEqMono.fork hQ hSp hp hs hs' hchild hparent
  frame _ hpf h hj := TEqMono.frame (Model.mt_noInvent hI hW1) hW1 hpf h hj
  forget hQ hc hc' hp h :=
    TEqMono.forget (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 hQ hc hc' hp h

/-! ## What an equation says of the instance -/

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

/-- An equation holds of the instance if and only if, at each part of the precondition, knowing
the names of the environment and of the part, or more, the denotations of its two sides are equal
at the type, for the postcondition of the stoup with the names of the part known. -/
theorem ceqReg_ofTEq_iff {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} :
    CEqReg (EqSem.ofTEq T hE hI hW1) L r r' P ↔
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        I.Mt.TEqRev T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D (r.den γ) (r'.den γ)
          q.1 :=
  ⟨fun h γ q hq D hD hqD => (h γ q hq D hD hqD).2.2,
    fun h γ q hq D hD hqD => ⟨monotone_namesPost _, monotone_const, h γ q hq D hD hqD⟩⟩

end Laws

end Ref

end SSA.Designated
