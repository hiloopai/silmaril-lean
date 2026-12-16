module

public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqLaws.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Fin

variable {D D₁ B N N' sw sb : Finset 𝔸}

omit [Infinite 𝔸] in
private theorem fin_step (hD : D ⊆ D₁) (hww : sw ⊆ D₁) (hN : sb ⊆ D₁ ∪ sw ∪ B) :
    D ∪ sw ∪ sb ⊆ D₁ ∪ B := by
  intro a ha
  have h1 := @hD a
  have h2 := @hww a
  have h3 := @hN a
  simp only [Finset.mem_union] at ha h3 ⊢
  tauto

omit [Infinite 𝔸] in
private theorem fin_move : D₁ ∪ N ∪ B ∪ N' = D₁ ∪ B ∪ (N ∪ N') := by
  ext a
  simp only [Finset.mem_union]
  tauto

end Fin

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDRev.proof_namesAt (hW1 : NomSepAlg.W1 𝔸 W) (hp : supp p ⊆ D)
    (hs : M.SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem (fun D => {y | y ∈ Q D ∧ supp y.2 ⊆ D}) (fun D => {y | y ∈ Sp D ∧ supp y ⊆ D})
      D c p := by
  refine ⟨fun Q' Sp' D c p => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D y, y ∈ Q D → supp y.2 ⊆ D → y ∈ Q' D) ∧ (∀ D y, y ∈ Sp D → supp y ⊆ D → y ∈ Sp' D) ∧
      supp p ⊆ D ∧ M.SafeDRev sem Q Sp D c p,
    ⟨Q, Sp, fun _ _ h1 h2 => ⟨h1, h2⟩, fun _ _ h1 h2 => ⟨h1, h2⟩, hp, hs⟩, ?_⟩
  clear hp hs
  rintro Q' Sp' D c p ⟨Q, Sp, hQ, hSp, hp, hs⟩
  have hn := hs.unfold.names_step hW1 hp
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact safeDF_botRev
  · exact safeDF_retRev hs.supports (hQ D _ (hs.unfold.ret x rfl) hp)
  · exact hn.node_map hn.sup (fun h => hSp D _ h hp)
      (fun _ _ _ _ h => ⟨Q, Sp, hQ, hSp, h.2, h.1⟩)
      (fun _ _ _ Qf _ h => ⟨fun _ => ∅, fun _ => sem Qf, fun _ _ h1 _ => h1,
        fun _ _ h1 _ => h1, h.2, h.1⟩)

/-- Safety follows a run of the first segment beside an environment to its end: an exit is in the
postcondition, and the other ends are safe with the part there. -/
private theorem SafeDRev.aexits_safe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {T : Tree S.R (Tree.End 𝔸 Fml S X)}
    {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸} {z : Tree.End 𝔸 Fml S X} {τ : Tok 𝔸 Fml}
    (e : M.AExits E D₁ T h q B N z h₁ q₁) :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}, Tree.cut c = T → AKnown E D₁ T h q →
      D ⊆ D₁ → M.SafeDRev sem Q Sp D c (h, τ) →
      ∃ D', D' ⊆ D₁ ∪ B ∪ N ∧
        (∀ x, z = Sum.inl x → (x, ((h₁, τ) : Part 𝔸 W Fml)) ∈ Q D') ∧
        ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, z = Sum.inr t →
          M.SafeDRev sem Q Sp D' t.1 (h₁, τ) := by
  induction e with
  | ret D₁ z h q =>
    intro D c hT _ hD hs
    refine ⟨D, by rwa [Finset.union_empty, Finset.union_empty], ?_⟩
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_ret _ hT).elim
    · rw [Tree.cut_ret] at hT
      obtain rfl := Tree.ret_inj hT
      exact ⟨fun x' e => (by cases e; exact hs.unfold.ret x rfl), fun t e => (by cases e)⟩
    · rw [Tree.cut_node] at hT
      exact (Tree.ret_ne_node _ _ _ hT.symm).elim
    · rw [Tree.cut_thr] at hT
      obtain rfl := Tree.ret_inj hT
      refine ⟨fun x' e => (by cases e), fun t e => ?_⟩
      obtain rfl := Sum.inr.inj e
      rw [Tree.fs_val hs.supports]
      exact hs
  | @step D₁ T T' h h' w w' h'' q q'' B B' N z hjw hs hjw' hdis _ ih =>
    intro D c hT k hD hsafe
    have k' := k.step hI hW hjw hs hjw'
    have hww : supp w ⊆ D₁ := by
      rw [hW _ _ _ hjw]
      exact Finset.union_subset k.part (k.env.supp_frame k.state)
    have hs₀ := hs
    obtain ⟨a, κ₀, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl⟩ := hs₀
    have hN := StepN.names_subset hI (⟨a, κ₀, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl,
      rfl⟩ : M.StepN _ w B (supp (b, w')) (κ₀ b) w') k.tree
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k₁, v, κ, rfl⟩ | ⟨k₁, v, κ, rfl⟩
    · rw [Tree.cut_bot] at hT
      exact (Tree.bot_ne_node _ _ hT).elim
    · rw [Tree.cut_ret] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
    · rw [Tree.cut_node] at hT
      obtain rfl := Tree.node_act_inj hT
      obtain rfl := Tree.node_inj hT
      obtain ⟨h₂, hj₂, hR⟩ := (hsafe.unfold.base k₁ v κ rfl (E.frame q) w hjw).2 B b w'
        ⟨O, hO, hmem, hsub, hdw⟩ (hdis.mono_right hD)
      obtain rfl : h₂ = h' := join_cancel hj₂ hjw'
      obtain ⟨D', hsub', hx⟩ := ih (c := κ b) rfl k' (fin_step hD hww hN) hR
      exact ⟨D', by rwa [Finset.union_assoc D₁] at hsub', hx⟩
    · rw [Tree.cut_thr] at hT
      exact (Tree.ret_ne_node _ _ _ hT).elim
  | @move D₁ T h w h'' q q' q'' B N N' z acc hm hjw hdis hdh _ ih =>
    intro D c hT k hD hsafe
    obtain ⟨D', hsub', hx⟩ := ih hT (k.move hm) (hD.trans Finset.subset_union_left) hsafe
    exact ⟨D', by rwa [fin_move] at hsub', hx⟩

theorem SafeDRev.proof_aexits (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {T : Tree S.R (Tree.End 𝔸 Fml S X)}
    {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸} {z : Tree.End 𝔸 Fml S X} {τ : Tok 𝔸 Fml}
    (e : M.AExits E D₁ T h q B N z h₁ q₁) :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}, Tree.cut c = T → AKnown E D₁ T h q →
      D ⊆ D₁ → M.SafeDRev sem Q Sp D c (h, τ) →
      ∃ D', D' ⊆ D₁ ∪ B ∪ N ∧
        (∀ x, z = Sum.inl x → (x, ((h₁, τ) : Part 𝔸 W Fml)) ∈ Q D') ∧
        ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, z = Sum.inr t → M.SafeDRev sem Q Sp D' t.1 (h₁, τ) ∧
          ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
            (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
            t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ := by
  intro D c hT k hD hs
  obtain ⟨D', hD', hx, ht⟩ := SafeDRev.aexits_safe hI hW e hT k hD hs
  exact ⟨D', hD', hx, fun t et => ⟨ht t et, AExits.cut_end e hT ⟨D, hs.supports⟩ t et⟩⟩

theorem TEqRev.proof_weaken {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D' : Finset 𝔸} (h : M.TEqRev sem Q Sp D c c' p)
    (hD : D ⊆ D') (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) : M.TEqRev sem Q' Sp' D' c c' p := by
  refine TEqRev.coind (fun Q' Sp' D' c c' p => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸), D ⊆ D' ∧
      (∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) ∧ (∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) ∧
      M.TEqRev sem Q Sp D c c' p) ?_ ⟨Q, Sp, D, hD, hQ, hSp, h⟩
  clear h hD hQ hSp
  rintro Q' Sp' D' c c' p ⟨Q, Sp, D, hD, hQ, hSp, h⟩
  have hF := h.unfold
  exact ⟨hF.part.trans hD, hF.safe.weaken hD hQ hSp, hF.safe'.weaken hD hQ hSp,
    hF.seg.mono hD fun G e e' h' he => he.map fun m G' c c' p' hr =>
      Or.inl ⟨_, _, G', subset_rfl, m.post_sub hQ, m.stop_sub sem hSp, hr⟩⟩

theorem TEqRev.proof_nodeRel_weaken (hQ : Monotone Q) (hSp : Monotone Sp) {G G₂ : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hG : G ⊆ G₂)
    (h : NodeRel sem (M.TEqRev sem) Q Sp G k v κ κ' p) :
    NodeRel sem (M.TEqRev sem) Q Sp G₂ k v κ κ' p := fun r m G₂' p' hg => by
  obtain ⟨G', hG', hg'⟩ := hg.anti hG
  exact (h r m G' p' hg').proof_weaken hG' (m.post_sub fun _ _ h => hQ h)
    (m.stop_sub sem fun _ _ h => hSp h)

theorem TEqRev.proof_thrF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF c) p) (hs' : M.SafeDRev sem Q Sp D (Tree.thrF c') p)
    (hag : M.AgreeNom D c c' p.1) : M.TEqRev sem Q Sp D (Tree.thrF c) (Tree.thrF c') p :=
  TEqRev.fold ⟨hp, hs, hs', by
    rw [Tree.cut_thrF, Tree.cut_thrF]
    refine RelNom.bind hE hI hW hc hc' (supp_fst_sub hp) (Tree.funSupports_ret_inl _)
      (Tree.funSupports_ret_inl _)
      ((agreeNom_iff_relNom hE hI hW hc hc' (supp_fst_sub hp)).1 hag) ?_
    intro E _ D₂ q _ _ _ _ B N x h₁ q₁ B' x' _ _ e
    subst e
    exact RelNom.ret fun G _ => Or.inl ⟨x, rfl, rfl⟩⟩

theorem TEqRev.proof_thrF_refl (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF c) p) : M.TEqRev sem Q Sp D (Tree.thrF c) (Tree.thrF c) p :=
  TEqRev.proof_thrF hE hI hW hp hc hc hs hs (AgreeNom.refl _ _ _)

theorem TEqRev.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {Y : Type u}
    [Nominal 𝔸 Y] {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    (hQ : Monotone Q) (hQ' : Monotone Q') (hSp : Monotone Sp)
    {d d' : X → Tree (thrSigF 𝔸 Fml S).R Y} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.TEqRev sem Q Sp D c c' p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → supp p' ⊆ D' →
      (x, p') ∈ Q D' → M.TEqRev sem Q' Sp D' (d x) (d' x) p') :
    M.TEqRev sem Q' Sp D (Tree.bind c d) (Tree.bind c' d') p := by
  refine TEqRev.coind (fun Q' Sp D' t t' k =>
    ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (c c' : Tree (thrSigF 𝔸 Fml S).R X),
      t = Tree.bind c d ∧ t' = Tree.bind c' d' ∧ D ⊆ D' ∧ Monotone Q ∧ Monotone Q' ∧
      Monotone Sp ∧ M.TEqRev sem Q Sp D' c c' k ∧
      ∀ D'' x p', D ⊆ D'' →
        Supports (↑D'' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → supp p' ⊆ D'' →
        (x, p') ∈ Q D'' → M.TEqRev sem Q' Sp D'' (d x) (d' x) p') ?_
    ⟨Q, c, c', rfl, rfl, subset_rfl, hQ, hQ', hSp, hc, hk⟩
  clear hc hk hQ hQ' hSp
  rintro Q' Sp D' t t' k ⟨Q, c, c', rfl, rfl, hDD, hQ, hQ', hSp, hc, hk⟩
  have hF := hc.unfold
  have hsd' : sd ⊆ D' := hsd.trans hDD
  have hp1 : supp k.1 ⊆ D' := supp_fst_sub hF.part
  have hp2 : supp k.2 ⊆ D' := supp_snd_sub hF.part
  refine ⟨hF.part, ?_, ?_, ?_⟩
  · exact SafeDRev.bind hd hsd' ((hF.safe.proof_namesAt hW hF.part).conseq (fun _ => subset_rfl)
      fun _ _ h => h.1) fun D'' x p' hD hx hm =>
      (hk D'' x p' (hDD.trans hD) hx hm.2 hm.1).unfold.safe
  · exact SafeDRev.bind hd' hsd' ((hF.safe'.proof_namesAt hW hF.part).conseq (fun _ => subset_rfl)
      fun _ _ h => h.1) fun D'' x p' hD hx hm =>
      (hk D'' x p' (hDD.trans hD) hx hm.2 hm.1).unfold.safe'
  rw [Tree.cut_bind hF.safe.supports, Tree.cut_bind hF.safe'.supports]
  refine RelNom.bind hE hI hW (Tree.supports_cut hF.safe.supports)
    (Tree.supports_cut hF.safe'.supports) hp1
    ((Tree.funSupports_cutThen hd).mono (Finset.coe_subset.2 hsd'))
    ((Tree.funSupports_cutThen hd').mono (Finset.coe_subset.2 hsd')) hF.seg ?_
  intro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' hee
  have kn : AKnown E D₂ (Tree.cut c) k.1 q :=
    ⟨hN, (Tree.supports_cut hF.safe.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn' := ex.known hI hW kn
  have hG : D₂ ∪ B ∪ N ⊆ D₂ ∪ N ∪ (B ∪ B') := ends_sub_left
  have hDG : D₂ ⊆ D₂ ∪ N ∪ (B ∪ B') :=
    Finset.subset_union_left.trans Finset.subset_union_left
  rcases hee with ⟨x, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, ht, ht', hn⟩
  · -- an exit: the continuations, at the part there
    obtain ⟨D'', hD'', hx, -⟩ := SafeDRev.proof_aexits (τ := k.2) hI hW ex rfl kn hD₂ hF.safe
    have hm : (x, ((h₁, k.2) : Part 𝔸 W Fml)) ∈ Q (D₂ ∪ N ∪ (B ∪ B')) :=
      hQ (hD''.trans hG) (hx x rfl)
    have hsp : supp ((h₁, k.2) : Part 𝔸 W Fml) ⊆ D₂ ∪ N ∪ (B ∪ B') := by
      rw [supp_prod]
      exact Finset.union_subset (kn'.part.trans hG) (hp2.trans (hD₂.trans hDG))
    have ht := hk _ x (h₁, k.2) (hDD.trans (hD₂.trans hDG))
      (supports_ret_of_inl (kn'.tree.mono (Finset.coe_subset.2 hG))) hsp hm
    exact ht.unfold.seg.mono subset_rfl fun G e e' h' he =>
      he.mono fun _ _ _ _ _ _ h => Or.inr h
  · -- a thread node: the segment ends, and the continuations are again such a pair
    refine RelNom.ret fun G₂ hG₂ => Or.inr ⟨_, _, k₀, v, _, _, rfl, rfl, Tree.fs_bind_node hd ht,
      Tree.fs_bind_node hd' ht', fun r m G₂' p' hg => ?_⟩
    obtain ⟨G', hG', hg'⟩ := hg.anti hG₂
    have hrel := (hn r m G' p' hg').proof_weaken hG' (m.post_sub fun _ _ h => hQ h)
      (m.stop_sub sem fun _ _ h => hSp h)
    have hDG' : D ⊆ G₂' := ((hDD.trans (hD₂.trans hDG)).trans hG₂).trans hg.subset
    cases m with
    | main => exact Or.inl ⟨Q, κ r, κ' r, rfl, rfl, hDG', hQ, hQ', hSp, hrel, hk⟩
    | child Qf =>
      exact Or.inl ⟨fun _ => ∅, κ r, κ' r, rfl, rfl, hDG', monotone_const, monotone_const,
        monotone_const, hrel, fun _ _ _ _ _ _ hm => hm.elim⟩

theorem TEqRev.proof_act (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) {k : S.Kind} {v : S.Arg k}
    {κ κ' : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ))
    (hs' : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ'))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.TEqRev sem Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (κ' b) (h', p.2)) :
    M.TEqRev sem Q Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ)
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ') p := by
  -- the action alone, with the postcondition "the continuations are equal here"
  let Q₀ : Finset 𝔸 → Set (S.Ret k × Part 𝔸 W Fml) := fun D' =>
    {y | ∃ D₁, D₁ ⊆ D' ∧ M.TEqRev sem Q Sp D₁ (κ y.1) (κ' y.1) y.2}
  have hQ₀ : Monotone Q₀ := fun D₁ D₂ hD y ⟨D₀, hD₀, hy⟩ => ⟨D₀, hD₀.trans hD, hy⟩
  have hv : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑D : Set 𝔸), π a = a) → π • v = v := fun π hπ => by
    have h1 := (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inl k) v κ).symm.trans (hs π hπ)
    exact (Tree.node_mk_inj h1).1
  have hc₀ : Supports (↑D : Set 𝔸) (Tree.node (R := S.R) ⟨k, v⟩ Tree.ret) := fun π hπ => by
    rw [Tree.smul_node_mk, hv π hπ]
    congr 1
    funext r
    rw [Tree.smul_ret, smul_inv_smul]
  have e₀ : (Tree.thrF (Tree.node (R := S.R) ⟨k, v⟩ Tree.ret) :
      Tree (thrSigF 𝔸 Fml S).R (S.Ret k)) =
      Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ fun b => Tree.ret b := by
    rw [Tree.thrF_node_mk]
    congr 1
    funext b
    exact Tree.thrF_ret b
  have hsafe : M.SafeDRev sem Q₀ Sp D (Tree.thrF (Tree.node (R := S.R) ⟨k, v⟩ Tree.ret)) p := by
    have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) hc₀
    rw [e₀] at hsup ⊢
    refine safeD_baseRev hsup fun g w hj => ⟨(h g w hj).1, fun B b w' hst hd => ?_⟩
    obtain ⟨h', hj', ht⟩ := (h g w hj).2 B b w' hst hd
    refine ⟨h', hj', safeD_retRev (fun π hπ => ?_) ⟨_, subset_rfl, ht⟩⟩
    rw [Tree.smul_ret]
    congr 1
    refine smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 ?_)
    rw [supp_prod]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
  have hb : ∀ κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X,
      Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ =
        Tree.bind (Tree.thrF (Tree.node (R := S.R) ⟨k, v⟩ Tree.ret)) κ := fun κ => by
    rw [e₀]
    refine ((Tree.bind_node _ _ _).trans ?_).symm
    congr 1
    funext b
    exact Tree.ret_bind _ _
  have hfs : ∀ {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X},
      Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ) →
      FunSupports (↑D : Set 𝔸) κ := fun {κ} hs π hπ r =>
    Tree.smul_sub_of_supports (S := thrSigF 𝔸 Fml S) (k := .inl k) hs hπ r
  rw [hb κ, hb κ']
  exact TEqRev.proof_bind hE hI hW hQ₀ hQ hSp (hfs hs) (hfs hs') subset_rfl
    (TEqRev.proof_thrF_refl hE hI hW hp hc₀ hsafe)
    fun D' b p' _ _ _ ⟨D₁, hD₁, ht⟩ => ht.proof_weaken hD₁ (fun _ _ h => hQ h) (fun _ _ h => hSp h)

end Machine

end SSA
