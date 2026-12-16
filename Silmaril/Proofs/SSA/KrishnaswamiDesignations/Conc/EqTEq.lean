module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEq.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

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

theorem _root_.SSA.Designated.SC.TEqMono.proof_fork {P Qf : T.Fml}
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
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p := by
  refine ⟨hQ, hSp, Machine.TEqRev.thr' (k := .fork) (v := (P, Qf)) hQ hSp hp hs hs' ?_⟩
  rintro r m G' p' ⟨pc, pp, hpc, hj, a, ha, rfl, h⟩
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hj'⟩
  · exact (hchild a ha _ pp hpc hj).2.2
  · exact (hparent a ha pc pp p' hpc hj hj').2.2

include hIt hW1 in
theorem _root_.SSA.Designated.SC.TEqMono.proof_frame {f pf : Part 𝔸 W T.Fml} (hpf : supp pf ⊆ D)
    (h : TEqMono T Q (fun _ => ∅) D c c' p) (hj : Join p f pf) :
    TEqMono T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf := by
  have hfD : supp f ⊆ D := by
    refine Finset.Subset.trans ?_ hpf
    rw [part_W1 hW1 _ _ _ hj]
    exact Finset.subset_union_right
  refine ⟨monotone_framePostD h.1 f, monotone_const, ?_⟩
  exact (Machine.TEqRev.frame hIt hW1 h.2.2 hj hfD).weaken subset_rfl
    (fun _ _ hD => monotone_framePostD h.1 f hD) fun _ _ _ _ hy => by
      obtain ⟨_, _, hp⟩ := hy
      exact hp.elim

include hEt hIt hW1 in
theorem _root_.SSA.Designated.SC.TEqMono.proof_forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : TEqMono T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    TEqMono T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  ⟨monotone_namesPost Q₀, monotone_const,
    (Machine.TEqRev.forget_names hEt hIt hW1 T.sem_smul hQ
      (supports_emptyParts _) hc hc' hp h.2.2).weaken subset_rfl
      (fun _ _ hD => monotone_namesPost Q₀ hD) fun _ _ _ _ hy => hy.1⟩

end Fields

end Ref

end SSA.Designated
