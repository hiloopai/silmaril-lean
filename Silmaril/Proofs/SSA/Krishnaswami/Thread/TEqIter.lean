module

public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.RelNomIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {c c' : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}

/-- What a result of a round asks, for the postconditions `Q'` and `Sp'` of what follows it: a
result that leaves the loop is in `Q'`; a result that goes round again is in `J`, and the
postconditions are those of the loop. -/
private def DagCont (Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)) (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (z : Y ⊕ X) (p : Part 𝔸 W Fml) : Prop :=
  match z with
  | .inl y => (y, p) ∈ Q' D
  | .inr x => Q' = Q ∧ Sp' = Sp ∧ (x, p) ∈ J D

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- A result of a round of the loop, in the postcondition of a round. -/
private theorem dagCont_sumPost {D : Finset 𝔸} {z : Y ⊕ X} {p : Part 𝔸 W Fml}
    (h : (z, p) ∈ sumPost (Q D) (J D)) : DagCont Q J Sp Q Sp D z p := by
  cases z with
  | inl y => exact h
  | inr x => exact ⟨rfl, rfl, h⟩

/-- The rest of a round and then the loop, on the two sides, for two rests that are equal at the
type: the relation of the coinduction. -/
private def DagRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)) (J : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (sc : Finset 𝔸)
    (c c' : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) : TEqRel 𝔸 S W Fml Y :=
  fun Q' Sp' D t t' p =>
    ∃ (Q₀ : Finset 𝔸 → Set ((Y ⊕ X) × Part 𝔸 W Fml))
      (e e' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)),
      t = Tree.bind e (Sum.elim Tree.ret (Tree.dagger c)) ∧
      t' = Tree.bind e' (Sum.elim Tree.ret (Tree.dagger c')) ∧ sc ⊆ D ∧ Monotone Q₀ ∧
      Monotone Sp' ∧ M.TEq sem Q₀ Sp' D e e' p ∧
      ∀ D' z p', (z, p') ∈ Q₀ D' → DagCont Q J Sp Q' Sp' D' z p'

/-- The continuations of a thread node of a round, each with the rest of the loop after it, are in
the relation of the coinduction. -/
private theorem DagRel.node {Q₀ : Finset 𝔸 → Set ((Y ⊕ X) × Part 𝔸 W Fml)}
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {G G₂ : Finset 𝔸} {k₀ : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k₀}
    {κ κ' : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {p₁ : Part 𝔸 W Fml}
    (hQ₀ : Monotone Q₀) (hSp' : Monotone Sp')
    (hcont : ∀ D' z p', (z, p') ∈ Q₀ D' → DagCont Q J Sp Q' Sp' D' z p')
    (hn : NodeRel sem (M.TEq sem) Q₀ Sp' G k₀ v κ κ' p₁) (hG₂ : G ⊆ G₂) (hsc : sc ⊆ G) :
    NodeRel sem (fun Q₁ Sp₁ D t t' p =>
        DagRel M sem Q J Sp sc c c' Q₁ Sp₁ D t t' p ∨ M.TEq sem Q₁ Sp₁ D t t' p) Q' Sp' G₂ k₀ v
      (fun r => Tree.bind (κ r) (Sum.elim Tree.ret (Tree.dagger c)))
      (fun r => Tree.bind (κ' r) (Sum.elim Tree.ret (Tree.dagger c'))) p₁ := by
  intro r m G₂' p' hg
  obtain ⟨G', hG', hg'⟩ := hg.anti hG₂
  have hrel := (hn r m G' p' hg').weaken hG' (m.post_sub fun _ _ h => hQ₀ h)
    (m.stop_sub sem fun _ _ h => hSp' h)
  have hsc' : sc ⊆ G₂' := (hsc.trans hG₂).trans hg.subset
  cases m with
  | main => exact Or.inl ⟨Q₀, κ r, κ' r, rfl, rfl, hsc', hQ₀, hSp', hrel, hcont⟩
  | child Qf =>
    exact Or.inl ⟨fun _ => ∅, κ r, κ' r, rfl, rfl, hsc', monotone_const, monotone_const, hrel,
      fun _ _ _ hm => hm.elim⟩

/-- What follows a result of a round is safe: `ret`, or the loop. -/
private theorem DagCont.safe (hc : FunSupports (↑sc : Set 𝔸) c)
    (hbody : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {z : Y ⊕ X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hz : Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)))
    (h : DagCont Q J Sp Q' Sp' D z p) :
    M.SafeD sem Q' Sp' D (Sum.elim Tree.ret (Tree.dagger c) z) p := by
  cases z with
  | inl y => exact safeD_ret (supports_ret_inl.1 hz) h
  | inr x =>
    obtain ⟨rfl, rfl, hm⟩ := h
    exact SafeD.dagger hc hbody hsc (supports_ret_inr.1 hz) hm

theorem TEq.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hJ : Monotone J) (hSp : Monotone Sp)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.TEq sem (fun D => sumPost (Q D) (J D)) Sp D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.TEq sem Q Sp D (Tree.dagger c x) (Tree.dagger c' x) p := by
  have hQ₀ : Monotone fun D => sumPost (Q D) (J D) := by
    rintro D₁ D₂ hD ⟨z, p⟩ hz
    cases z with
    | inl y => exact hQ hD hz
    | inr x => exact hJ hD hz
  have hres := hc.resume
  have hres' := hc'.resume
  have hfs : ∀ x, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (c x) := fun x => ⟨_, hc.apply x⟩
  have hfs' : ∀ x, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (c' x) := fun x => ⟨_, hc'.apply x⟩
  refine TEq.coind (DagRel M sem Q J Sp sc c c') ?_
    ⟨fun D => sumPost (Q D) (J D), c x, c' x, Tree.dagger_fix c x, Tree.dagger_fix c' x, hsc,
      hQ₀, hSp, h D x p hsc hx hm, fun _ _ _ hz => dagCont_sumPost hz⟩
  clear hm hx hsc
  rintro Q' Sp' D' t t' k ⟨Q₀, e, e', rfl, rfl, hscD, hQ₀', hSp', hee, hcont⟩
  have hF := hee.unfold
  have hp1 : supp k.1 ⊆ D' := supp_fst_sub hF.part
  refine ⟨hF.part, ?_, ?_, ?_⟩
  · exact SafeD.bind hres hscD hF.safe fun D'' z p' hD hz hz' =>
      DagCont.safe hc (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).unfold.safe) (hscD.trans hD) hz
        (hcont D'' z p' hz')
  · exact SafeD.bind hres' hscD hF.safe' fun D'' z p' hD hz hz' =>
      DagCont.safe hc' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).unfold.safe') (hscD.trans hD) hz
        (hcont D'' z p' hz')
  rw [Tree.cut_bind hF.safe.supports, Tree.cut_bind hF.safe'.supports]
  refine RelNom.bind hE hI hW (Tree.supports_cut hF.safe.supports)
    (Tree.supports_cut hF.safe'.supports) hp1
    ((Tree.funSupports_cutThen hres).mono (Finset.coe_subset.2 hscD))
    ((Tree.funSupports_cutThen hres').mono (Finset.coe_subset.2 hscD)) hF.seg ?_
  intro E _ D₂ q hD₂ hN hq hfit B N e₀ h₁ q₁ B' e₀' ex ex' hee'
  have kn : AKnown E D₂ (Tree.cut e) k.1 q :=
    ⟨hN, (Tree.supports_cut hF.safe.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn' := ex.known hI hW kn
  have hG : D₂ ∪ B ∪ N ⊆ D₂ ∪ N ∪ (B ∪ B') := ends_sub_left
  have hDG : D₂ ⊆ D₂ ∪ N ∪ (B ∪ B') := Finset.subset_union_left.trans Finset.subset_union_left
  rcases hee' with ⟨z, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, ht, ht', hn⟩
  · -- an exit of the rest of the round
    obtain ⟨D'', hD'', hxz, -⟩ := SafeD.aexits (τ := k.2) hI hW ex rfl kn hD₂ hF.safe
    have hmz : (z, ((h₁, k.2) : Part 𝔸 W Fml)) ∈ Q₀ (D₂ ∪ N ∪ (B ∪ B')) :=
      hQ₀' (hD''.trans hG) (hxz z rfl)
    have hcz := hcont _ z _ hmz
    cases z with
    | inl y =>
      -- it leaves the loop
      show M.RelNom _ _ (Tree.cut (Tree.ret y)) (Tree.cut (Tree.ret y)) h₁
      rw [Tree.cut_ret]
      exact RelNom.ret fun G₂ _ => Or.inl ⟨y, rfl, rfl⟩
    | inr x₁ =>
      -- it goes round: the first segment of the loop, a loop of segments
      obtain ⟨rfl, rfl, hmJ⟩ := hcz
      show M.RelNom _ _ (Tree.cut (Tree.dagger c x₁)) (Tree.cut (Tree.dagger c' x₁)) h₁
      rw [Tree.cut_dagger c hfs x₁, Tree.cut_dagger c' hfs' x₁]
      have hsG : sc ⊆ D₂ ∪ N ∪ (B ∪ B') := hscD.trans (hD₂.trans hDG)
      have hp2 : supp k.2 ⊆ D₂ ∪ N ∪ (B ∪ B') := (supp_snd_sub hF.part).trans (hD₂.trans hDG)
      refine RelNom.dagger hE hI hW (Tree.funSupports_cutRound hc) (Tree.funSupports_cutRound hc')
        (ι := fun G x x' h => x = x' ∧ sc ⊆ G ∧
          Supports (↑G : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) ∧
          supp ((h, k.2) : Part 𝔸 W Fml) ⊆ G ∧ (x, ((h, k.2) : Part 𝔸 W Fml)) ∈ J G) ?_ ?_
        ⟨rfl, hsG,
          supports_ret_inr.1 (supports_ret_of_inl (kn'.tree.mono (Finset.coe_subset.2 hG))),
          by rw [supp_prod]; exact Finset.union_subset (kn'.part.trans hG) hp2, hmJ⟩
      · rintro G x _ h₂ ⟨rfl, hscG, hxG, hpG, -⟩
        have hxs : supp x ⊆ G := supp_subset (Tree.supports_ret_iff.1 hxG)
        exact Finset.union_subset (Finset.union_subset (Finset.union_subset hscG hxs) hxs)
          (supp_fst_sub hpG)
      · -- a round of segments: the first segment of a round, and what its end asks
        rintro G x _ h₂ ⟨rfl, hscG, hxG, hpG, hmG⟩
        have hT := (h G x (h₂, k.2) hscG hxG hmG).unfold
        have hh₂ : supp h₂ ⊆ G := supp_fst_sub hpG
        refine RelNom.bind hE hI hW (Tree.supports_cut hT.safe.supports)
          (Tree.supports_cut hT.safe'.supports) hh₂
          ((Tree.funSupports_cutLoop hc).mono (Finset.coe_subset.2 hscG))
          ((Tree.funSupports_cutLoop hc').mono (Finset.coe_subset.2 hscG)) hT.seg ?_
        intro E _ D₃ q hD₃ hN hq hfit B N e₀ h₃ q₃ B' e₀' ex ex' hee'
        have kn : AKnown E D₃ (Tree.cut (c x)) h₂ q :=
          ⟨hN, (Tree.supports_cut hT.safe.supports).mono (Finset.coe_subset.2 hD₃),
            hh₂.trans hD₃, hq⟩
        have kn' := ex.known hI hW kn
        have hG₃ : D₃ ∪ B ∪ N ⊆ D₃ ∪ N ∪ (B ∪ B') := ends_sub_left
        have hDG₃ : D₃ ⊆ D₃ ∪ N ∪ (B ∪ B') :=
          Finset.subset_union_left.trans Finset.subset_union_left
        rcases hee' with ⟨z, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, ht, ht', hn⟩
        · obtain ⟨D'', hD'', hxz, -⟩ := SafeD.aexits (τ := k.2) hI hW ex rfl kn hD₃ hT.safe
          have hmz := hxz z rfl
          cases z with
          | inl y =>
            show M.RelNom _ _ (Tree.ret (Sum.inl (Sum.inl y))) (Tree.ret (Sum.inl (Sum.inl y))) h₃
            exact RelNom.ret fun G₄ _ => Or.inl ⟨y, rfl, rfl⟩
          | inr x₂ =>
            show M.RelNom _ _ (Tree.ret (Sum.inr x₂)) (Tree.ret (Sum.inr x₂)) h₃
            refine RelNom.ret fun G₄ hG₄ => ⟨rfl, hscG.trans (hD₃.trans (hDG₃.trans hG₄)),
              supports_ret_inr.1 (supports_ret_of_inl
                (kn'.tree.mono (Finset.coe_subset.2 (hG₃.trans hG₄)))), ?_,
              hJ (hD''.trans (hG₃.trans hG₄)) hmz⟩
            rw [supp_prod]
            exact Finset.union_subset (kn'.part.trans (hG₃.trans hG₄))
              ((supp_snd_sub hpG).trans (hD₃.trans (hDG₃.trans hG₄)))
        · have e1 := Tree.fs_bind_node hres ht
          have e2 := Tree.fs_bind_node hres' ht'
          show M.RelNom _ _
            (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind t.1
              (Sum.elim Tree.ret (Tree.dagger c)))))))
            (Tree.ret (Sum.inl (Sum.inr (Tree.fs 𝔸 (Tree.bind t'.1
              (Sum.elim Tree.ret (Tree.dagger c'))))))) h₃
          exact RelNom.ret fun G₄ hG₄ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, e1, e2,
            DagRel.node hQ₀ hSp' (fun _ _ _ hz => dagCont_sumPost hz) hn hG₄
              (hscG.trans (hD₃.trans hDG₃))⟩
  · -- a thread node of the rest of the round: the continuations are again such a pair
    have e1 := Tree.fs_bind_node hres ht
    have e2 := Tree.fs_bind_node hres' ht'
    exact RelNom.ret fun G₂ hG₂ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, e1, e2,
      DagRel.node hQ₀' hSp' hcont hn hG₂ (hscD.trans (hD₂.trans hDG))⟩

end Machine

end SSA
