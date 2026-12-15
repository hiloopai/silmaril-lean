module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongPeak.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem Returns.proof_show {E : Env 𝔸 W} {h : W} {u : X} :
    ∀ (n : ℕ) {D : Finset 𝔸} {c : Tree S.R X} {h_c : W} {q : E.Q} {ob : AOb 𝔸 W E.Q X},
      M.Returns h u n c h_c → supp h ⊆ D → M.AShow E D c h_c q ob →
      (∃ B N q'', ob = .exit B N u h q'' ∧ E.Moves h D q N q'') ∨ E.Idle h D q ob := by
  intro n
  induction n with
  | zero =>
    intro D c h_c q ob r _ hs
    cases r
    rcases AShow.of_ret hs with ⟨N, q'', rfl, m⟩ | hid
    · exact Or.inl ⟨∅, N, q'', rfl, m⟩
    · exact Or.inr hid
  | succ n ih =>
    intro D c h_c q ob r hD hs
    cases r with
    | op hr hk =>
      rcases AShow.of_op_bind hs with
        hid | ⟨N₀, q₀, w, w', B₁, x, h₁, ob', m₀, hj, hst, hj', hB, hs', rfl⟩
      · exact Or.inr (hid.part hr (hD.trans Finset.subset_union_left))
      · have m₀' : E.Moves h D q N₀ q₀ := m₀.part hr (m₀.disjoint.mono_right hD)
        rcases ih (hk _ _ _ _ _ _ hj hst hj')
          (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hs' with
          ⟨B, N, q'', rfl, m⟩ | hid
        · exact Or.inl ⟨B₁ ∪ B, N₀ ∪ N, q'', rfl, m₀'.trans (m.anti Finset.subset_union_left)⟩
        · rw [hid.pre]
          exact Or.inr (m₀'.idle (hid.anti Finset.subset_union_left))

namespace FrameRun

variable {g : W} {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {B : Finset 𝔸} {x : X}

theorem proof_disjoint (r : M.FrameRun g D c h B x h') : Disjoint B D := by
  induction r with
  | ret D x h => exact Finset.disjoint_empty_left _
  | step _ _ _ hB _ ih =>
    exact Finset.disjoint_union_left.2 ⟨hB, ih.mono_right Finset.subset_union_left⟩

theorem proof_anti (r : M.FrameRun g D c h B x h') :
    ∀ {D' : Finset 𝔸}, D' ⊆ D → M.FrameRun g D' c h B x h' := by
  induction r with
  | ret D x h => exact fun _ => .ret _ x h
  | step hj hs hj' hB _ ih =>
    exact fun hD => .step hj hs hj' (hB.mono_right hD) (ih (Finset.union_subset_union_left hD))

theorem proof_op_bind {sd : Finset 𝔸} {a : S.Act} {k : S.R a → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {h₁ h₂ w w' : W} {B₁ B₂ : Finset 𝔸} {y : S.R a} {z : X}
    (hj : Join h g w) (hs : M.Step (Tree.op a) w B₁ (Tree.ret y) w') (hj' : Join h₁ g w')
    (hB : Disjoint B₁ D) (hsd : Disjoint B₁ sd) (r : M.FrameRun g (D ∪ B₁) (k y) h₁ B₂ z h₂) :
    M.FrameRun g D (Tree.bind (Tree.op a) k) h (B₁ ∪ B₂) z h₂ :=
  .step hj (hs.op_bind hk hsd) hj' hB r

end FrameRun

theorem FrameRun.proof_exits {E : Env 𝔸 W} {q : E.Q} {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {B : Finset 𝔸} {x : X} (r : M.FrameRun (E.frame q) D c h B x h') :
    ∀ {N : Finset 𝔸} {q'' : E.Q}, E.Moves h' (D ∪ B) q N q'' →
      M.AExits E D c h q B N x h' q'' := by
  induction r with
  | ret D x h =>
    intro N q'' m
    rw [Finset.union_empty] at m
    exact m.ret x
  | step hj hs hj' hB _ ih =>
    intro N q'' m
    exact AExits.step hj hs hj' hB (ih (by rwa [Finset.union_assoc]))

theorem Returns.proof_refNom {c : Tree S.R X} {u : X} {s : Finset 𝔸} {h : W} {n : ℕ}
    (r : M.Returns h u n c h) (hh : supp h ⊆ s) (hu : supp u ⊆ s) :
    M.RefNom s c (Tree.ret u) h := by
  have hsu : supp (𝔸 := 𝔸) (u, h) ⊆ s := by
    rw [supp_prod]
    exact Finset.union_subset hu hh
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  rcases r.proof_show n (hh.trans hsD) hs with ⟨B, N, q'', rfl, mv⟩ | hid
  · have e : M.AExits E D c h q B N u h q'' := hs
    exact ⟨.exit ∅ N u h q'', mv.ret u, congrArg (AOut.exit N q'') (Nom.Res.mk_eq_empty
      (e.disjoint.mono_right ((hsu.trans hsD).trans Finset.subset_union_left))).symm⟩
  · exact ⟨ob, hid.show _, rfl⟩

theorem proof_refNom_ret_of_frameRun {c : Tree S.R X} {u : X} {s : Finset 𝔸} {h : W}
    (hh : supp h ⊆ s) (hu : supp u ⊆ s)
    (H : ∀ g, (∃ w, Join h g w) → ∀ F : Finset 𝔸, ∃ B, M.FrameRun g F c h B u h) :
    M.RefNom s (Tree.ret u) c h := by
  have hsu : supp (𝔸 := 𝔸) (u, h) ⊆ s := by
    rw [supp_prod]
    exact Finset.union_subset hu hh
  refine refNom_of_show fun E _ D q hsD hN hq hfit ob hs => ?_
  rcases AShow.of_ret hs with ⟨N, q'', rfl, m⟩ | hid
  · obtain ⟨B, r⟩ := H _ hfit (D ∪ N)
    have hBd := r.proof_disjoint
    have hNd := m.disjoint
    have e' := (r.proof_anti Finset.subset_union_left).proof_exits (m.change (D' := D ∪ B) (by fin_names))
    exact ⟨.exit B N u h q'', e',
      congrArg (AOut.exit N q'') (Nom.Res.mk_eq_empty (by fin_names))⟩
  · exact ⟨ob, hid.show _, rfl⟩

theorem proof_refNom_op_returns (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {a a' : S.Act} {k : S.R a → Tree S.R X} {u : X} {s : Finset 𝔸} {h : W} (hsa : supp a ⊆ s)
    (hh : supp h ⊆ s) (hu : supp u ⊆ s)
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      (∃ x', M.Step (Tree.op a') w B (Tree.ret x') w') ∧ ∃ n, M.Returns h' u n (k x) h') :
    M.RefNom s (Tree.bind (Tree.op a) k)
      (Tree.bind (Tree.op a') fun _ => (Tree.ret u : Tree S.R X)) h := by
  have hku : FunSupports (↑s : Set 𝔸) (fun _ : S.R a' => (Tree.ret u : Tree S.R X)) :=
    fun π hπ _ => supports_ret_of_supp hu π hπ
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, ob', m₀, hj₀, hs₀, hj₀', hB₁, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · obtain ⟨⟨x', hs'⟩, n, r⟩ := H _ _ _ _ _ _ hj₀ hs₀ hj₀'
    have kn : AKnown E D (Tree.op a : Tree S.R (S.R a)) h q :=
      ⟨hN, (Tree.supports_op (supp_supports a)).mono (Finset.coe_subset.2 (hsa.trans hsD)),
        hh.trans hsD, hq⟩
    have kx := (m₀.known kn).step hI hW hj₀ hs₀ hj₀'
    have hsd := hB₁.mono_right (hsD.trans Finset.subset_union_left)
    rcases r.proof_show n kx.part hs₁ with ⟨B', N', q'', rfl, mv⟩ | hid
    · have e₁ : M.AExits E (D ∪ N₀ ∪ B₁) (k x) h₁ q₀ B' N' u h₁ q'' := hs₁
      have hB' := e₁.disjoint
      refine ⟨_, AShow.op_bind hku m₀ hj₀ hs' hj₀' hB₁ hsd (ob := .exit ∅ N' u h₁ q'')
        (mv.ret (M := M) u), congrArg (AOut.exit (N₀ ∪ N') q'') (Res.mk_congr fun n hn => ?_)⟩
      have hn' : n ∈ D ∪ N₀ ∪ B₁ := by
        rw [supp_prod, Finset.mem_union] at hn
        rcases hn with hn | hn
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsD (hu hn)))
        · exact kx.part hn
      have hnB : n ∉ B' := fun hb =>
        Finset.disjoint_left.1 hB' hb (Finset.mem_union_left _ hn')
      simp [hnB]
    · exact ⟨_, AShow.op_bind hku m₀ hj₀ hs' hj₀' hB₁ hsd (hid.show _), rfl⟩

theorem proof_refNom_op_frameRun (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {a a' : S.Act}
    {k : S.R a' → Tree S.R X} {u : X} {s : Finset 𝔸} {h : W} (hsa : supp a ⊆ s)
    (hh : supp h ⊆ s) (hu : supp u ⊆ s) (hk : FunSupports (↑s : Set 𝔸) k)
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      ∃ x', M.Step (Tree.op a') w B (Tree.ret x') w' ∧
        ∀ F : Finset 𝔸, ∃ B', M.FrameRun g F (k x') h' B' u h') :
    M.RefNom s (Tree.bind (Tree.op a) fun _ => (Tree.ret u : Tree S.R X))
      (Tree.bind (Tree.op a') k) h := by
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, ob', m₀, hj₀, hs₀, hj₀', hB₁, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · obtain ⟨x', hs', HF⟩ := H _ _ _ _ _ _ hj₀ hs₀ hj₀'
    have hsd := hB₁.mono_right (hsD.trans Finset.subset_union_left)
    rcases AShow.of_ret hs₁ with ⟨N', q'', rfl, m₁⟩ | hid
    · obtain ⟨B₂, r⟩ := HF (D ∪ N₀ ∪ B₁ ∪ N')
      have hBd := r.proof_disjoint
      have hNd := m₁.disjoint
      have kn : AKnown E D (Tree.op a : Tree S.R (S.R a)) h q :=
        ⟨hN, (Tree.supports_op (supp_supports a)).mono (Finset.coe_subset.2 (hsa.trans hsD)),
          hh.trans hsD, hq⟩
      have kx := (m₀.known kn).step hI hW hj₀ hs₀ hj₀'
      have e₂ := (r.proof_anti Finset.subset_union_left).proof_exits
        (m₁.change (D' := D ∪ N₀ ∪ B₁ ∪ B₂) (by fin_names))
      refine ⟨_, AShow.op_bind hk m₀ hj₀ hs' hj₀' hB₁ hsd (ob := .exit B₂ N' u h₁ q'') e₂,
        congrArg (AOut.exit (N₀ ∪ N') q'') (Res.mk_congr fun n hn => ?_)⟩
      have hn' : n ∈ D ∪ N₀ ∪ B₁ := by
        rw [supp_prod, Finset.mem_union] at hn
        rcases hn with hn | hn
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hsD (hu hn)))
        · exact kx.part hn
      have hnB : n ∉ B₂ := fun hb =>
        Finset.disjoint_left.1 hBd hb (Finset.mem_union_left _ hn')
      simp [hnB]
    · exact ⟨_, AShow.op_bind hk m₀ hj₀ hs' hj₀' hB₁ hsd (hid.show _), rfl⟩

end General

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X : Type u} [Nominal 𝔸 X]

omit [Nominal 𝔸 X] in
theorem proof_returns_inhale_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt} {𝓟 : Fam 𝔸 (El s) W}
    {𝓠 : El s → Fam 𝔸 (El t) W} (hcov : ∀ y p, p ∈ 𝓟.sat y → ∃ e, p ∈ (𝓠 y).sat e)
    (hprec : ∀ y, (𝓠 y).Determinate) (h : W) (u : X) :
    (M₀.withGhostT El).Returns h u 2
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ => Tree.ret u)
      h := by
  refine Returns.op (fun _ => id) fun g w B x w' h' hj hs hj' => ?_
  obtain ⟨p, hp, hjp, -⟩ := inhale_step_part hW1 hj hs hj'
  obtain ⟨e, he⟩ := hcov x p hp
  refine Returns.op (room_of_join hjp) fun g₁ w₁ B' y w₁' h'' hj₁ hs₁ hj₁' => ?_
  obtain ⟨p'', hp'', hjp'', -⟩ := exhale_step_part hW1 (hprec x) hj₁ hs₁ hj₁'
  have hh'' : h'' = h := ((hprec x) hjp'' hjp hp'' he).2
  subst h''
  exact Returns.ret

theorem proof_funSupports_exhale_ret {A : Type u} [Nominal 𝔸 A] {t : Srt} {𝓠 : A → Fam 𝔸 (El t) W}
    {n : Finset 𝔸} (hQ : FunSupports (↑n : Set 𝔸) 𝓠) {u : X} (hu : supp u ⊆ n) :
    FunSupports (↑n : Set 𝔸) (fun y : A => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ =>
      (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) := by
  intro π hπ y
  have e1 : π • exhaleT S₀ t (𝓠 y) = exhaleT S₀ t (𝓠 (π • y)) := by
    rw [← hQ π hπ y]
    exact Tree.smul_op π _
  rw [Tree.smul_bind, e1]
  congr 1
  funext _
  exact supports_ret_of_supp hu π hπ

theorem proof_frameRun_inhale_exhale (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {s t : Srt}
    {𝓟 : Fam 𝔸 (El s) W} {𝓠 : El s → Fam 𝔸 (El t) W}
    (hcov : ∀ y p, p ∈ 𝓟.sat y → ∃ e, p ∈ (𝓠 y).sat e) (hprec : ∀ y, (𝓠 y).Determinate)
    {n : Finset 𝔸} (hQ : FunSupports (↑n : Set 𝔸) 𝓠) {u : X} (hu : supp u ⊆ n) {h g w : W}
    (hj : Join h g w) (hav : ∃ a p, p ∈ 𝓟.sat a ∧ ∃ wp, Join w p wp) (F : Finset 𝔸)
    (hF : n ⊆ F) :
    ∃ B, (M₀.withGhostT El).FrameRun g F
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ => Tree.ret u)
      h B u h := by
  obtain ⟨a, p, hp, hc⟩ := hav
  obtain ⟨o, ho⟩ := inhaleSet_nonempty hW2 𝓟 hp hc
  obtain ⟨B₀, ⟨x, w'⟩, rfl, hd₀⟩ := Res.exists_rep_disjoint o (F ∪ supp w ∪ supp 𝓟)
  rw [← Res.mk_inter_supp] at ho
  have hsub : B₀ ∩ supp (𝔸 := 𝔸) (x, w') ⊆ supp (𝔸 := 𝔸) (x, w') := Finset.inter_subset_right
  have hd : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (x, w')) (F ∪ supp w ∪ supp 𝓟) :=
    hd₀.mono_left Finset.inter_subset_left
  generalize B₀ ∩ supp (𝔸 := 𝔸) (x, w') = B at ho hsub hd
  simp only [Finset.disjoint_union_right] at hd
  obtain ⟨p', hp', hjp', -⟩ := inhaleSet_mk (A := El s) hW1 ho hsub
    (Finset.disjoint_union_right.2 ⟨hd.1.2, hd.2⟩)
  obtain ⟨hp₁, -, hjg⟩ := join_assoc (join_comm hj) hjp'
  obtain ⟨e, he⟩ := hcov x p' hp'
  have hs₁ : (M₀.withGhostT El).Step (Tree.op (inhA S₀ s 𝓟)) w B (Tree.ret x) w' :=
    step_op_iff.2 ⟨_, x, withGhostT_step_inhale 𝓟 w, ho, hsub,
      by rw [ActSig.supp_act]; exact hd.2, hd.1.2, rfl⟩
  have hs₂ : (M₀.withGhostT El).Step (Tree.op (exhA S₀ t (𝓠 x))) w' ∅ (Tree.ret e) w :=
    step_op_iff.2 ⟨_, e, withGhostT_step_exhale_of hW1 (hprec x) hjp' he, Set.mem_singleton _,
      Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩
  have hk₂ : FunSupports (↑n : Set 𝔸)
      (fun _ : El t => (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) :=
    fun π hπ _ => supports_ret_of_supp hu π hπ
  have r₂ := FrameRun.proof_op_bind hk₂ (join_comm hjg) hs₂ hj (Finset.disjoint_empty_left (F ∪ B))
    (Finset.disjoint_empty_left _) (FrameRun.ret (F ∪ B ∪ ∅) u h)
  exact ⟨_, FrameRun.proof_op_bind (proof_funSupports_exhale_ret hQ hu) hj hs₁ (join_comm hjg) hd.1.1
    (hd.1.1.mono_right hF) r₂⟩

section Laws

variable (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)

include hW1 hW2

theorem proof_agreeNom_inhale_exhale {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : El s → Fam 𝔸 (El t) W}
    (hcov : ∀ y p, p ∈ 𝓟.sat y → ∃ e, p ∈ (𝓠 y).sat e) (hprec : ∀ y, (𝓠 y).Determinate)
    {n : Finset 𝔸} {h : W} (hQ : FunSupports (↑n : Set 𝔸) 𝓠) (hh : supp h ⊆ n) {u : X}
    (hu : supp u ⊆ n)
    (hav : ∀ g w, Join h g w → ∃ a p, p ∈ 𝓟.sat a ∧ ∃ wp, Join w p wp) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ => Tree.ret u)
      (Tree.ret u) h := by
  refine agreeNom_iff.2 ⟨(proof_returns_inhale_exhale hW1 hcov hprec h u).proof_refNom hh hu,
    proof_refNom_ret_of_frameRun (M := M₀.withGhostT El) hh hu fun g ⟨w, hj⟩ F => ?_⟩
  obtain ⟨B, r⟩ := proof_frameRun_inhale_exhale (M₀ := M₀) hW1 hW2 hcov hprec hQ hu hj (hav g w hj)
    (F ∪ n) Finset.subset_union_right
  exact ⟨B, r.proof_anti Finset.subset_union_left⟩

theorem proof_agreeNom_new_inhale_exhale {s t : Srt} {𝓟 : 𝔸 → Fam 𝔸 (El s) W}
    {𝓠 : 𝔸 → El s → Fam 𝔸 (El t) W}
    (hcov : ∀ l y p, p ∈ (𝓟 l).sat y → ∃ e, p ∈ (𝓠 l y).sat e)
    (hprec : ∀ l y, (𝓠 l y).Determinate) {n : Finset 𝔸} {h : W}
    (hP : FunSupports (↑n : Set 𝔸) 𝓟)
    (hQ : FunSupports (↑n : Set 𝔸) (fun p : 𝔸 × El s => 𝓠 p.1 p.2)) (hh : supp h ⊆ n) {u : X}
    (hu : supp u ⊆ n)
    (hav : ∀ l, l ∉ n → ∀ g w, Join h g w → l ∉ supp w →
      ∃ a p, p ∈ (𝓟 l).sat a ∧ ∃ wp, Join w p wp) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun l => Tree.bind (inhaleT S₀ s (𝓟 l)) fun y =>
        Tree.bind (exhaleT S₀ t (𝓠 l y)) fun _ => Tree.ret u)
      (Tree.ret u) h := by
  have hK : FunSupports (↑n : Set 𝔸) (fun l : 𝔸 => Tree.bind (inhaleT S₀ s (𝓟 l)) fun y =>
      Tree.bind (exhaleT S₀ t (𝓠 l y)) fun _ =>
        (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) := by
    intro π hπ l
    have e1 : π • inhaleT S₀ s (𝓟 l) = inhaleT S₀ s (𝓟 (π • l)) := by
      rw [← hP π hπ l]
      exact Tree.smul_op π _
    rw [Tree.smul_bind, e1]
    congr 1
    funext y
    have e2 : π • exhaleT S₀ t (𝓠 l (π⁻¹ • y)) = exhaleT S₀ t (𝓠 (π • l) y) := by
      have h2 := hQ π hπ (l, π⁻¹ • y)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_inv_smul] at h2
      rw [← h2]
      exact Tree.smul_op π _
    rw [Tree.smul_bind, e2]
    congr 1
    funext _
    exact supports_ret_of_supp hu π hπ
  refine agreeNom_iff.2 ⟨Returns.proof_refNom (n := 3) ?_ hh hu,
    proof_refNom_ret_of_frameRun (M := M₀.withGhostT El) hh hu fun g ⟨w, hj⟩ F => ?_⟩
  · refine Returns.op (fun _ => id) fun g w B l w' h' hj hs hj' => ?_
    rw [new_step_part hj hs hj']
    exact proof_returns_inhale_exhale hW1 (hcov l) (hprec l) h u
  · obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (F ∪ n ∪ supp w)
    simp only [Finset.mem_union, not_or] at hl
    have hsn : (M₀.withGhostT El).Step (Tree.op (newA 𝔸 S₀ El W)) w {l} (Tree.ret l) w :=
      step_op_iff.2 ⟨newSet w, l, withGhostT_step_new w, ⟨l, hl.2, rfl⟩,
        singleton_subset_supp_pair l w, by rw [supp_newA]; exact Finset.disjoint_empty_right _,
        Finset.disjoint_singleton_left.2 hl.2, rfl⟩
    have hQl : FunSupports (↑(n ∪ {l}) : Set 𝔸) (𝓠 l) := fun π hπ y => by
      have h2 := hQ π (fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ ha))) (l, y)
      have hl' : π • l = l := hπ l (by simp)
      simp only [Prod.smul_fst, Prod.smul_snd, hl'] at h2
      exact h2
    obtain ⟨B, r⟩ := proof_frameRun_inhale_exhale (M₀ := M₀) hW1 hW2 (hcov l) (hprec l) hQl
      (hu.trans Finset.subset_union_left) hj (hav l hl.1.2 g w hj hl.2) (F ∪ {l} ∪ n)
      (Finset.union_subset Finset.subset_union_right
        (Finset.subset_union_left.trans' Finset.subset_union_right))
    exact ⟨_, FrameRun.proof_op_bind hK hj hsn hj (Finset.disjoint_singleton_left.2 hl.1.1)
      (Finset.disjoint_singleton_left.2 hl.1.2) (r.proof_anti Finset.subset_union_left)⟩

end Laws

end Ghost

end Machine

end SSA
