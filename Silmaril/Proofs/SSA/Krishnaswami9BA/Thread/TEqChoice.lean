module

public import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqChoice.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W}

section Step

variable {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {ρ : Finset 𝔸 → X → X' → W → Prop}
  {s : Finset 𝔸} {h : W}

theorem ARuns.proof_of_step {c c₁ : Tree S.R X} (hs : ∀ g w, Join h g w → M.Step c w ∅ c₁ w)
    (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q) (hf : E.Fits h q) :
    M.ARuns E D c h q ∅ ∅ c₁ h q := by
  obtain ⟨w, hj⟩ := hf
  have r := ARuns.step (M := M) (E := E) (D := D) hj (hs _ w hj) hj
    (Finset.disjoint_empty_left D) (ARuns.refl (D ∪ ∅) c₁ h q)
  rwa [Finset.union_empty] at r

theorem RelHalf.proof_of_step_left {c c₁ : Tree S.R X} {c' : Tree S.R X'}
    (hs : ∀ g w, Join h g w → M.Step c w ∅ c₁ w) (hr : M.RelHalf ρ s c c' h) :
    M.RelHalf ρ s c₁ c' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_, fun E _ D q hsD hN hq hf q' hc => ?_,
    fun E _ D q hsD hN hq hf q' hd => ?_, fun E _ D q hsD hN hq hf hi => ?_⟩
  · have r := (ARuns.proof_of_step hs E D q hf).trans (B₂ := B) (N₂ := N) (c₂ := Tree.ret x)
      (h₂ := h') (q₂ := q'') (by simpa using e.runs)
    rw [Finset.empty_union, Finset.empty_union] at r
    exact hr.exits E D q hsD hN hq hf B N x h' q'' (r.exits rfl) F
  · exact hr.covers E D q hsD hN hq hf q'
      ((ARuns.proof_of_step hs E D q hf).covers_of (by simpa using hc))
  · exact hr.divAt E D q hsD hN hq hf q'
      ((ARuns.proof_of_step hs E D q hf).divAt_of (by simpa using hd))
  · exact hr.infs E D q hsD hN hq hf ((ARuns.proof_of_step hs E D q hf).infs (by simpa using hi))

theorem RelHalf.proof_of_step_right {c : Tree S.R X} {c' c₁' : Tree S.R X'}
    (hs : ∀ g w, Join h g w → M.Step c' w ∅ c₁' w) (hr : M.RelHalf ρ s c c₁' h) :
    M.RelHalf ρ s c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_, fun E _ D q hsD hN hq hf q' hc => ?_,
    fun E _ D q hsD hN hq hf q' hd => ?_, fun E _ D q hsD hN hq hf hi => ?_⟩
  · obtain ⟨B', x', e', hd, hρ⟩ := hr.exits E D q hsD hN hq hf B N x h' q'' e F
    have r := (ARuns.proof_of_step hs E D q hf).trans (B₂ := B') (N₂ := N) (c₂ := Tree.ret x')
      (h₂ := h') (q₂ := q'') (by simpa using e'.runs)
    rw [Finset.empty_union, Finset.empty_union] at r
    exact ⟨B', x', r.exits rfl, hd, hρ⟩
  · exact (ARuns.proof_of_step hs E D q hf).covers_of
      (by simpa using hr.covers E D q hsD hN hq hf q' hc)
  · exact (ARuns.proof_of_step hs E D q hf).divAt_of
      (by simpa using hr.divAt E D q hsD hN hq hf q' hd)
  · exact (ARuns.proof_of_step hs E D q hf).infs (by simpa using hr.infs E D q hsD hN hq hf hi)

namespace Sched

variable (𝒮 : M.Sched)

theorem proof_step_node (κ : S.R 𝒮.ch → Tree S.R X) {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node 𝒮.ch κ)) {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r)
    (w : W) : M.Step (Tree.node 𝒮.ch κ) w ∅ (κ b) w := by
  refine ⟨𝒮.ch, κ, _, b, rfl, 𝒮.step_eq w, ?_, Finset.empty_subset _,
    ⟨s, hs, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] in
theorem _root_.SSA.Tree.proof_node_eq_op_bind (a : S.Act) (κ : S.R a → Tree S.R X) :
    Tree.node a κ = Tree.bind (Tree.op a) κ := by
  rw [Tree.op, Tree.bind_node]
  simp only [Tree.ret_bind]

theorem proof_relHalf_bind {k : S.R 𝒮.ch → Tree S.R X} {c' : Tree S.R X'}
    (H : ∀ x, x = 𝒮.l ∨ x = 𝒮.r → M.RelHalf ρ s (k x) c' h) :
    M.RelHalf ρ s (Tree.bind (Tree.op 𝒮.ch) k) c' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_, fun E _ D q hsD hN hq hf q' hc => ?_,
    fun E _ D q hsD hN hq hf q' hd => ?_, fun E _ D q hsD hN hq hf hi => ?_⟩
  · rcases 𝒮.show_of (ob := .exit B N x h' q'') e with
      hid | ⟨N₀, q₀, x₀, ob', m, hx, hs', hob⟩
    · exact False.elim hid
    · cases ob' with
      | exit B₁ N₁ x₁ h₁ q₁ =>
        simp only [AOb.pre, AOb.exit.injEq, Finset.empty_union] at hob
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hob
        obtain ⟨B', x', e', hd, hρ⟩ := (H x₀ hx).exits E (D ∪ N₀) q₀
          (hsD.trans Finset.subset_union_left) (hN.mono Finset.subset_union_left)
          (m.state_supports hN hq) (m.fits hf) B N₁ x h' q'' hs' F
        refine ⟨B', x', m.exits e', hd, ?_⟩
        rwa [Finset.union_assoc D N₀ N₁] at hρ
      | cover q₁ => simp [AOb.pre] at hob
      | div q₁ => simp [AOb.pre] at hob
      | inf => simp [AOb.pre] at hob
  · rcases 𝒮.show_of (ob := .cover q') hc with hid | ⟨N₀, q₀, x₀, ob', m, hx, hs', hob⟩
    · have hid' : E.Idle h D q (AOb.cover q' : AOb 𝔸 W E.Q X') := hid
      exact hid'.show (M := M) c'
    · cases ob' with
      | exit B₁ N₁ x₁ h₁ q₁ => simp [AOb.pre] at hob
      | cover q₁ =>
        simp only [AOb.pre, AOb.cover.injEq] at hob
        subst hob
        exact m.show (M := M) (ob := .cover q') ((H x₀ hx).covers E (D ∪ N₀) q₀
          (hsD.trans Finset.subset_union_left) (hN.mono Finset.subset_union_left)
          (m.state_supports hN hq) (m.fits hf) q' hs')
      | div q₁ => simp [AOb.pre] at hob
      | inf => simp [AOb.pre] at hob
  · rcases 𝒮.show_of (ob := .div q') hd with hid | ⟨N₀, q₀, x₀, ob', m, hx, hs', hob⟩
    · exact False.elim hid
    · cases ob' with
      | exit B₁ N₁ x₁ h₁ q₁ => simp [AOb.pre] at hob
      | cover q₁ => simp [AOb.pre] at hob
      | div q₁ =>
        simp only [AOb.pre, AOb.div.injEq] at hob
        subst hob
        exact m.show (M := M) (ob := .div q') ((H x₀ hx).divAt E (D ∪ N₀) q₀
          (hsD.trans Finset.subset_union_left) (hN.mono Finset.subset_union_left)
          (m.state_supports hN hq) (m.fits hf) q' hs')
      | inf => simp [AOb.pre] at hob
  · rcases 𝒮.show_of (ob := .inf) hi with hid | ⟨N₀, q₀, x₀, ob', m, hx, hs', hob⟩
    · have hid' : E.Idle h D q (AOb.inf : AOb 𝔸 W E.Q X') := hid
      exact hid'.show (M := M) c'
    · cases ob' with
      | exit B₁ N₁ x₁ h₁ q₁ => simp [AOb.pre] at hob
      | cover q₁ => simp [AOb.pre] at hob
      | div q₁ => simp [AOb.pre] at hob
      | inf =>
        exact m.show (M := M) (ob := .inf) ((H x₀ hx).infs E (D ∪ N₀) q₀
          (hsD.trans Finset.subset_union_left) (hN.mono Finset.subset_union_left)
          (m.state_supports hN hq) (m.fits hf) hs')

end Sched

end Step

namespace Sched

variable (𝒮 : M.Sched) {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_cut_thrF_op_bind (k : S.R 𝒮.ch → Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.cut (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) k) =
      Tree.node (R := S.R) 𝒮.ch fun b => Tree.cut (k b) := by
  rw [𝒮.thrF_op_bind]
  exact Tree.cut_node _ _ _

theorem proof_relHalf_of_teq_choice
    (h : M.TEqRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) c' p) :
    M.RelHalf (fun G e e' h' => EndRel sem (M.TEqRev sem) Q Sp G e e' (h', p.2)) D (Tree.cut c)
      (Tree.cut c') p.1 := by
  have hF := h.unfold
  have hsup := Tree.supports_cut (𝔸 := 𝔸) hF.safe.supports
  have seg := hF.seg.left
  rw [𝒮.proof_cut_thrF_op_bind] at hsup seg
  have key := RelHalf.proof_of_step_left (c₁ := Tree.cut (𝒮.pick c c' 𝒮.l))
    (fun g w _ => 𝒮.proof_step_node _ hsup (Or.inl rfl) w) seg
  rwa [𝒮.pick_l] at key

theorem proof_teq_choice_of_relHalf (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hQ : Monotone Q)
    (hSp : Monotone Sp) (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p)
    (hs' : M.SafeDRev sem Q Sp D c' p)
    (hr : M.RelHalf (fun G e e' h' => EndRel sem (M.TEqRev sem) Q Sp G e e' (h', p.2)) D
      (Tree.cut c) (Tree.cut c') p.1) :
    M.TEqRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) c' p := by
  have hsc := 𝒮.safeD_choice (fun _ _ h => hQ h) (fun _ _ h => hSp h) hs hs'
  have hsup := Tree.supports_cut (𝔸 := 𝔸) hsc.supports
  have hrefl := (TEqRev.refl hI hW hQ hSp hp hs').unfold.seg
  refine TEqRev.fold ⟨hp, hsc, hs', ?_⟩
  rw [𝒮.proof_cut_thrF_op_bind] at hsup ⊢
  refine ⟨?_, RelHalf.proof_of_step_right (c₁' := Tree.cut (𝒮.pick c c' 𝒮.r))
    (fun g w _ => 𝒮.proof_step_node _ hsup (Or.inr rfl) w) ?_⟩
  · rw [Tree.proof_node_eq_op_bind]
    refine 𝒮.proof_relHalf_bind fun x hx => ?_
    rcases hx with rfl | rfl
    · rw [𝒮.pick_l]
      exact hr
    · rw [𝒮.pick_r]
      exact hrefl.left
  · rw [𝒮.pick_r]
    exact hrefl.right

theorem proof_teq_of_teq_choice_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (h : M.TEqRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch))
      (𝒮.pick (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ')))
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml} {G' : Finset 𝔸} {p' : Part 𝔸 W Fml}
    (hg : Gives sem D p k v r m G' p') :
    M.TEqRev sem (m.post Q) (m.stop sem Sp) G' (κ r) (κ' r) p' := by
  have hF := h.unfold
  have hsc := (𝒮.safeD_of_choice (supp_fst_sub hF.part) hF.safe).1
  have seg := 𝒮.proof_relHalf_of_teq_choice h
  rw [Tree.cut_thr, Tree.cut_thr] at seg
  obtain ⟨B', x', e', -, hρ⟩ := seg.exits (Env.triv 𝔸 W) D PUnit.unit subset_rfl
    (Env.triv_named D) (Env.triv_supports _ _) (Env.triv_fits _ _) ∅ ∅ _ p.1 PUnit.unit
    (AExits.ret D _ p.1 _) ∅
  obtain ⟨rfl, rfl, -⟩ := e'.of_ret
  simp only [Finset.union_empty] at hρ
  obtain ⟨t', κ₁, e2, e4, hn⟩ := EndRel.of_node (sem := sem) (R := M.TEqRev sem) (Q := Q)
    (Sp := Sp) (G := D) (p := p) hρ (Tree.fs_val hsc.supports)
  obtain rfl := Sum.inr.inj e2
  rw [Tree.fs_val hF.safe'.supports] at e4
  obtain rfl : κ' = κ₁ := (Tree.node_mk_inj e4).2
  exact hn r m G' p' hg

theorem proof_not_teq_ret_choice {x y : X} (hxy : x ≠ y) :
    ¬ M.TEqRev sem Q Sp D (Tree.ret x)
      (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick (Tree.ret x) (Tree.ret y))) p := by
  intro h
  have hF := h.unfold
  have hsup := Tree.supports_cut (𝔸 := 𝔸) hF.safe'.supports
  have seg := hF.seg.right
  rw [𝒮.proof_cut_thrF_op_bind] at hsup seg
  rw [Tree.cut_ret] at seg
  have e2 : Tree.cut (𝒮.pick (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) (Tree.ret y) 𝒮.r) =
      Tree.ret (Sum.inl y) := by
    rw [𝒮.pick_r, Tree.cut_ret]
  have ex' : M.AExits (Env.triv 𝔸 W) (D ∪ ∅)
      (Tree.cut (𝒮.pick (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) (Tree.ret y) 𝒮.r)) p.1
      PUnit.unit ∅ ∅ (Sum.inl y) p.1 PUnit.unit := by
    rw [e2]
    exact AExits.ret _ _ _ _
  have ex := AExits.step (M := M) (E := Env.triv 𝔸 W) (q := PUnit.unit) (join_emp p.1)
    (𝒮.proof_step_node _ hsup (Or.inr rfl) p.1) (join_emp p.1) (Finset.disjoint_empty_left D) ex'
  obtain ⟨B', x', e', -, hρ⟩ := seg.exits (Env.triv 𝔸 W) D PUnit.unit subset_rfl
    (Env.triv_named D) (Env.triv_supports _ _) (Env.triv_fits _ _) _ _ _ _ _ ex ∅
  obtain ⟨-, rfl, -⟩ := e'.of_ret
  rcases hρ with ⟨z, e1, e3⟩ | ⟨t, t', _, _, _, _, e1, -⟩
  · exact hxy ((Sum.inl.inj e1).trans (Sum.inl.inj e3).symm)
  · cases e1

end Sched

end Machine

end SSA
