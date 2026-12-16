module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffSafe.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

public section

universe u

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

theorem PiSafeRev.proof_safeD (hΨ : M.SegLaws Ψ) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) : M.SafeDRev sem Q Sp D c p := by
  have key : ∀ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      M.PiSafeRev sem Ψ gen Q Sp D c p →
      Supports (↑D : Set 𝔸) c ∧ ¬ M.Faults (Tree.cut c) p.1 ∧
      (∀ D' x h', M.SegEnd D (Tree.cut c) p.1 D' (Sum.inl x) h' →
        (x, ((h', p.2) : Part 𝔸 W Fml)) ∈ Q D') ∧
      ∀ D' (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) h', M.SegEnd D (Tree.cut c) p.1 D' (Sum.inr t) h' →
        M.SafeDFRev sem (M.PiSafeRev sem Ψ gen) Q Sp D' t.1 (h', p.2) :=
    fun Q Sp D c p hs =>
      ⟨hs.unfold.sup, hΨ.safe hs.unfold.seg, hs.unfold.exit,
        fun D' t h' hx => (hs.unfold.node D' t h' hx).2⟩
  refine ⟨fun Q Sp D c p => Supports (↑D : Set 𝔸) c ∧ ¬ M.Faults (Tree.cut c) p.1 ∧
      (∀ D' x h', M.SegEnd D (Tree.cut c) p.1 D' (Sum.inl x) h' →
        (x, ((h', p.2) : Part 𝔸 W Fml)) ∈ Q D') ∧
      ∀ D' (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) h', M.SegEnd D (Tree.cut c) p.1 D' (Sum.inr t) h' →
        M.SafeDFRev sem (M.PiSafeRev sem Ψ gen) Q Sp D' t.1 (h', p.2), key Q Sp D c p hs, ?_⟩
  rintro Q Sp D c p ⟨hsup, hnf, hexit, hnode⟩
  rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · exact safeDF_botRev
  · exact safeDF_retRev hsup (hexit D x p.1 (by rw [Tree.cut_ret]; exact SegEnd.ret _ _ _))
  · -- an action of the model: it does not fault from the part, and it keeps the frame
    have hcut : Supports (↑D : Set 𝔸)
        (Tree.node (R := S.R) ⟨k, v⟩ fun r => Tree.cut (κ r)) := by
      rw [← Tree.cut_node]
      exact Tree.supports_cut hsup
    rw [Tree.cut_node] at hnf
    refine safeDF_baseRev hsup fun g w hj => ?_
    have h0 : M.step ⟨k, v⟩ p.1 ≠ none :=
      fun e => hnf ⟨_, _, ⟨k, v⟩, _, Reaches.refl _ _, rfl, e⟩
    refine ⟨(hP _).safe h0 hj, fun B b w' hstep hd => ?_⟩
    obtain ⟨O, hO, hmem, hsub, hdw⟩ := hstep
    have hst : M.Step (Tree.node (R := S.R) ⟨k, v⟩ fun r => Tree.cut (κ r)) w B
        (Tree.cut (κ b)) w' :=
      ⟨⟨k, v⟩, _, O, b, rfl, hO, hmem, hsub, ⟨D, hcut, hd⟩, hdw, rfl⟩
    obtain ⟨h', hj', -, hnf'⟩ :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := Tree.End 𝔸 Fml S X)
        fun a _ => hP a).frame ⟨acts_true _, hnf⟩ hj hst
    have hb : Supports (↑(D ∪ supp w ∪ supp ((b, w') : S.Ret k × W)) : Set 𝔸) b :=
      supports_mono (fun a ha => Finset.mem_union_right _ (by
        rw [supp_prod]
        exact Finset.mem_union_left _ ha)) (supp_supports b)
    have hsup' : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) (κ b) :=
      Tree.supports_sub_of_supports hsup
        (Finset.subset_union_left.trans Finset.subset_union_left) hb
    refine ⟨h', hj', hsup', hnf', fun D' x h'' hx => ?_, fun D' t h'' hx => ?_⟩
    · exact hexit D' x h'' (by
        rw [Tree.cut_node]; exact SegEnd.step hj ⟨O, hO, hmem, hsub, hdw⟩ hd hj' hx)
    · exact hnode D' t h'' (by
        rw [Tree.cut_node]; exact SegEnd.step hj ⟨O, hO, hmem, hsub, hdw⟩ hd hj' hx)
  · -- a thread node: it is the one end of its segment, and has its clause
    have hn := hnode D (Tree.fs 𝔸 _) p.1 (by rw [Tree.cut_thr]; exact SegEnd.ret _ _ _)
    rw [Tree.fs_val hsup] at hn
    exact hn.mono key

end SSA.Machine
