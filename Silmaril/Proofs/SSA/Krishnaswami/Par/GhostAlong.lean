module

public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

theorem Nom.Res.proof_mk_eq_empty {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α]
    {B : Finset 𝔸} {x : α} (h : Disjoint B (supp x)) : Res.mk B x = Res.mk ∅ x :=
  Res.mk_congr fun a ha =>
    ⟨fun hb => (Finset.disjoint_left.1 h hb ha).elim, fun hb => (Finset.notMem_empty a hb).elim⟩

theorem proof_join_star {W : Type*} [SepAlg W] {P : Set W} {h g w : W} (hh : h ∈ star P Set.univ)
    (hj : Join h g w) : ∃ p w₀, p ∈ P ∧ Join w₀ p w := by
  obtain ⟨p, f, hp, -, hjpf⟩ := hh
  obtain ⟨fg, -, h2⟩ := join_assoc hjpf hj
  exact ⟨p, fg, hp, join_comm h2⟩

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem proof_agreeNom_op_discard (hW : NomSepAlg.W1 𝔸 W) {a : S.Act} {s : Finset 𝔸} {h : W} {u : X}
    (hu : supp u ⊆ s)
    (H : ∀ g w, Join h g w → ∃ O, M.step a w = some O ∧ O.Nonempty ∧
      ∀ B b w', Res.mk B (b, w') ∈ O → B ⊆ supp (b, w') → Disjoint B (supp w) → w' = w) :
    M.AgreeNom s (Tree.bind (Tree.op a) fun _ => (Tree.ret u : Tree S.R X)) (Tree.ret u) h := by
  have hk : FunSupports (↑s : Set 𝔸) (fun _ : S.R a => (Tree.ret u : Tree S.R X)) :=
    fun π hπ _ => supports_ret_of_supp hu π hπ
  -- a step of `a` in a frame of `h` leaves the part, and makes no name of it
  have hkeep : ∀ {g w w' h' : W} {B : Finset 𝔸} {x : S.R a}, Join h g w →
      M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' → h' = h ∧ Disjoint B (supp h) := by
    intro g w w' h' B x hj hs hj'
    obtain ⟨O, b, hstep, hmem, hsub, -, hdw, -⟩ := step_op_iff.1 hs
    obtain ⟨O', hstep', -, hO⟩ := H g w hj
    obtain rfl : O' = O := Option.some.inj (hstep'.symm.trans hstep)
    obtain rfl := hO _ _ _ hmem hsub hdw
    refine ⟨join_cancel hj' hj, hdw.mono_right ?_⟩
    rw [hW _ _ _ hj]
    exact Finset.subset_union_left
  refine agreeNom_iff.2 ⟨refNom_of_show fun E _ D q hsD hN hq hf ob hs => ?_,
    refNom_of_show fun E _ D q hsD hN hq hf ob hs => ?_⟩
  · rcases hs.of_op_bind with hid | ⟨N₀, q₀, w, w', B₁, x, h₁, ob', m, hj, hst, hj', hB, hs', rfl⟩
    · exact ⟨ob, hid.show _, rfl⟩
    · obtain ⟨hh₁, hBh⟩ := hkeep hj hst hj'
      subst h₁
      rcases hs'.of_ret with ⟨N, q'', rfl, m'⟩ | hid
      · have hdis : Disjoint B₁ (supp (𝔸 := 𝔸) (u, h)) := by
          rw [supp_prod (𝔸 := 𝔸) u h]
          exact Finset.disjoint_union_right.2
            ⟨(hB.mono_right Finset.subset_union_left).mono_right (hu.trans hsD), hBh⟩
        refine ⟨.exit ∅ (N₀ ∪ N) u h q'', (m.trans (m'.anti Finset.subset_union_left)).ret u,
          congrArg (AOut.exit (N₀ ∪ N) q'') ?_⟩
        rw [Finset.union_empty]
        exact (Res.proof_mk_eq_empty hdis).symm
      · refine ⟨ob', (m.idle (hid.anti Finset.subset_union_left)).show _, ?_⟩
        rw [hid.pre]
  · rcases hs.of_ret with ⟨N, q'', rfl, m⟩ | hid
    · obtain ⟨w, hj⟩ := m.fits hf
      obtain ⟨O, hstep, ⟨o, ho⟩, hO⟩ := H _ w hj
      obtain ⟨B₀, ⟨b, w'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp w ∪ (D ∪ N))
      rw [← Res.mk_inter_supp] at ho
      have hdw : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (b, w')) (supp w) :=
        (hd.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).mono_left
          Finset.inter_subset_left
      obtain rfl := hO _ _ _ ho Finset.inter_subset_right hdw
      have hst : M.Step (Tree.op a) w' (B₀ ∩ supp (𝔸 := 𝔸) (b, w')) (Tree.ret b) w' :=
        step_op_iff.2 ⟨O, b, hstep, ho, Finset.inter_subset_right,
          (hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)).mono_left
            Finset.inter_subset_left, hdw, rfl⟩
      have hBD : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (b, w')) (D ∪ N) :=
        (hd.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left
      have e' := AExits.op_bind hk m hj hst hj hBD
        (hBD.mono_right (hsD.trans Finset.subset_union_left)) (AExits.ret _ u h q'')
      rw [Finset.union_empty, Finset.union_empty] at e'
      have hdis : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (b, w')) (supp (𝔸 := 𝔸) (u, h)) := by
        rw [supp_prod (𝔸 := 𝔸) u h]
        exact Finset.disjoint_union_right.2
          ⟨(hBD.mono_right Finset.subset_union_left).mono_right (hu.trans hsD),
            (hkeep hj hst hj).2⟩
      exact ⟨.exit _ N u h q'', e', congrArg (AOut.exit N q'') (Res.proof_mk_eq_empty hdis)⟩
    · exact ⟨ob, hid.show _, rfl⟩

theorem proof_refNom_op_congr {k : S.Kind} {v v' : S.Arg k} {s : Finset 𝔸} {h : W}
    (hv' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := S) k v') ⊆ s)
    (H : ∀ g w, Join h g w → M.step ⟨k, v⟩ w = M.step ⟨k, v'⟩ w) :
    M.RefNom s (Tree.op (R := S.R) ⟨k, v⟩) (Tree.op (R := S.R) ⟨k, v'⟩) h := by
  have hret : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (Tree.ret : S.Ret k → Tree S.R (S.Ret k)) :=
    fun π _ x => Tree.smul_ret π x
  -- a step of the one is a step of the other
  have hstep : ∀ {D N₀ : Finset 𝔸} {g w w' : W} {B : Finset 𝔸} {x : S.Ret k}, s ⊆ D →
      Join h g w → Disjoint B (D ∪ N₀) →
      M.Step (Tree.op (R := S.R) ⟨k, v⟩) w B (Tree.ret x) w' →
      M.Step (Tree.op (R := S.R) ⟨k, v'⟩) w B (Tree.ret x) w' := by
    intro D N₀ g w w' B x hsD hj hB hs
    obtain ⟨O, b, hst, hmem, hsub, -, hdw, hx⟩ := step_op_iff.1 hs
    exact step_op_iff.2 ⟨O, b, (H g w hj) ▸ hst, hmem, hsub,
      hB.mono_right (hv'.trans (hsD.trans Finset.subset_union_left)), hdw, hx⟩
  refine refNom_of_show fun E _ D q hsD hN hq hf ob hs => ?_
  have hs' : M.AShow E D (Tree.bind (Tree.op (R := S.R) ⟨k, v⟩) Tree.ret) h q ob := by
    rwa [Tree.bind_ret]
  rcases hs'.of_op_bind with hid | ⟨N₀, q₀, w, w', B₁, x, h₁, ob', m, hj, hst, hj', hB, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · have := AShow.op_bind hret m hj (hstep hsD hj hB hst) hj' hB
      (Finset.disjoint_empty_right _) hs₁
    rw [Tree.bind_ret] at this
    exact ⟨_, this, rfl⟩

theorem proof_agreeNom_op_congr {k : S.Kind} {v v' : S.Arg k} {s : Finset 𝔸} {h : W}
    (hv : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := S) k v) ⊆ s)
    (hv' : supp (𝔸 := 𝔸) (ActSig.Act.mk (S := S) k v') ⊆ s)
    (H : ∀ g w, Join h g w → M.step ⟨k, v⟩ w = M.step ⟨k, v'⟩ w) :
    M.AgreeNom s (Tree.op (R := S.R) ⟨k, v⟩) (Tree.op (R := S.R) ⟨k, v'⟩) h :=
  agreeNom_iff.2 ⟨proof_refNom_op_congr hv' H, proof_refNom_op_congr hv fun g w hj => (H g w hj).symm⟩

end General

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_step_new (w : W) :
    (M₀.withGhostT El).step (newA 𝔸 S₀ El W) w = some (newSet w) :=
  only_step_of (M := M₀.withGhost El) (a := newA 𝔸 S₀ El W) trivial w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_step_exhale {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hd : 𝓟.Determinate) (w : W) :
    (M₀.withGhostT El).step (exhA S₀ s 𝓟) w = orFault (exhaleSet 𝓟 w) :=
  only_step_of (M := M₀.withGhost El) (a := exhA S₀ s 𝓟) hd w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_step_exhale_of (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {e : El s} {w w₀ p : W} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) :
    (M₀.withGhostT El).step (exhA S₀ s 𝓟) w = some {Res.mk ∅ (e, w₀)} := by
  rw [proof_withGhostT_step_exhale hd, exhaleSet_eq hd hj hp hW1, orFault_singleton]
  rfl

theorem proof_agreeNom_exhale_weaken (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 𝓟' : Fam 𝔸 (El s) W}
    (hPP' : ∀ a, 𝓟.sat a ⊆ 𝓟'.sat a) (hd' : 𝓟'.Determinate) {e : El s} {h : W}
    (hh : h ∈ star (𝓟.sat e) Set.univ) {n : Finset 𝔸} (hn : supp 𝓟 ⊆ n) (hn' : supp 𝓟' ⊆ n) :
    (M₀.withGhostT El).AgreeNom n (exhaleT S₀ s 𝓟') (exhaleT S₀ s 𝓟) h := by
  have hd : 𝓟.Determinate := fun _ _ _ _ _ _ _ j1 j2 h1 h2 => hd' j1 j2 (hPP' _ h1) (hPP' _ h2)
  refine proof_agreeNom_op_congr (M := M₀.withGhostT El) (k := .inr (.exhale s)) (v := 𝓟') (v' := 𝓟)
    ?_ ?_ fun g w hj => ?_
  · rw [ActSig.supp_act]
    exact hn'
  · rw [ActSig.supp_act]
    exact hn
  · obtain ⟨p, w₀, hp, hj'⟩ := proof_join_star hh hj
    exact (proof_withGhostT_step_exhale_of hW1 hd' hj' (hPP' _ hp)).trans
      (proof_withGhostT_step_exhale_of hW1 hd hj' hp).symm

theorem proof_agreeNom_new_discard (hW1 : NomSepAlg.W1 𝔸 W) (n : Finset 𝔸) (h : W) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun _ =>
        (Tree.ret PUnit.unit : Tree (ghostSig 𝔸 S₀ El W).R PUnit))
      (Tree.ret PUnit.unit) h :=
  proof_agreeNom_op_discard hW1 (a := newA 𝔸 S₀ El W) (supp_subset fun _ _ => rfl) fun _ w _ =>
    ⟨newSet w, proof_withGhostT_step_new w, newSet_nonempty w,
      fun _ _ _ hmem hsub hdw => (newSet_mk hmem hsub hdw).1⟩

variable (hE : M₀.Equivariant) (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem proof_agreeNom_new_discard_bind {Y : Type u} [Nominal 𝔸 Y] {n : Finset 𝔸} {h : W}
    (hh : supp h ⊆ n) {d : Tree (ghostSig 𝔸 S₀ El W).R Y} (hd : Supports (↑n : Set 𝔸) d) :
    (M₀.withGhostT El).AgreeNom n (Tree.bind (newT 𝔸 S₀ El W) fun _ => d) d h := by
  have hnew : Supports (↑n : Set 𝔸) (newT 𝔸 S₀ El W) :=
    Tree.supports_op (a := newA 𝔸 S₀ El W) fun _ _ => rfl
  have hu : FunSupports (↑n : Set 𝔸) (fun _ : 𝔸 =>
      (Tree.ret PUnit.unit : Tree (ghostSig 𝔸 S₀ El W).R PUnit)) := fun π _ _ => Tree.smul_ret π _
  have hc := Tree.supports_bind hnew hu
  rw [Set.union_self] at hc
  have hdd : FunSupports (↑n : Set 𝔸) (fun _ : PUnit => d) := fun π hπ _ => hd π hπ
  have key := AgreeNom.bind (withGhostT_equivariant (El := El) hE)
    (withGhostT_noInvent (El := El) hI hW1) hW1 hc
    (supports_ret_of_supp (supp_subset fun _ _ => rfl)) hh hdd hdd
    (proof_agreeNom_new_discard hW1 n h) fun _ _ _ => AgreeNom.refl _ _ _
  rwa [Tree.bind_assoc, Tree.ret_bind] at key

end Ghost

end Machine

end SSA
