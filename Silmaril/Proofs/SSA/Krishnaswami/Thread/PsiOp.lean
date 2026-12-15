module

public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiOp.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

theorem proof_step_op_ro {a : S.Act} {h g w w' h' : W} {b : S.R a} {B : Finset 𝔸}
    {c' : Tree S.R (S.R a)} (H : M.step a w = some {Res.mk ∅ (b, w)}) (hj : Join h g w)
    (hs : M.Step (Tree.op a) w B c' w') (hj' : Join h' g w') :
    B = ∅ ∧ c' = Tree.ret b ∧ h' = h ∧ w' = w := by
  obtain ⟨O, b', hstep, hmem, hsub, -, -, rfl⟩ := step_op_iff.1 hs
  obtain rfl : ({Res.mk ∅ (b, w)} : Set _) = O := Option.some.inj (H.symm.trans hstep)
  have heq : Res.mk B (b', w') = Res.mk ∅ (b, w) := hmem
  have hbw : (b', w') = (b, w) := Res.mk_empty_eq heq.symm
  obtain ⟨hb, hw⟩ := Prod.mk.inj hbw
  subst hb hw
  have hB : B = ∅ := by
    have hsupp := congrArg (supp (𝔸 := 𝔸)) heq
    rw [Res.supp_mk, Res.supp_mk, Finset.sdiff_empty] at hsupp
    have hd := Finset.sdiff_eq_self_iff_disjoint.1 hsupp
    exact Finset.eq_empty_of_forall_notMem fun n hn => Finset.disjoint_left.1 hd (hsub hn) hn
  exact ⟨hB, rfl, join_cancel hj' hj, rfl⟩

section Along

variable {E : Env 𝔸 W}

theorem AExits.proof_op_ro {a : S.Act} {b : S.R a} {D : Finset 𝔸} {c : Tree S.R (S.R a)} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : S.R a} (e : M.AExits E D c h q B N x h' q'') :
    c = Tree.op a → (∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) →
      B = ∅ ∧ x = b ∧ h' = h ∧ M.AExits E D (Tree.ret b) h q ∅ N b h q'' := by
  induction e with
  | ret D x h q => exact fun hc _ => (Tree.ret_ne_node _ _ _ hc).elim
  | @step D c c' h h₁ w w' h'' q q'' B B' N x hj hs hj' _ e _ =>
    intro hc H
    subst hc
    obtain ⟨hB, hc', hh, -⟩ := proof_step_op_ro (H _ _ hj) hj hs hj'
    subst hB hc' hh
    obtain ⟨hB', hx, hh'⟩ := e.of_ret
    subst hB' hx hh'
    rw [Finset.union_empty] at e
    exact ⟨Finset.union_empty _, rfl, rfl, e⟩
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hd hdh _ ih =>
    intro hc H
    obtain ⟨hB, hx, hh, e'⟩ := ih hc H
    exact ⟨hB, hx, hh, AExits.move hm hj hd hdh e'⟩

theorem AExits.proof_ret_op_ro {a : S.Act} {b : S.R a} {D : Finset 𝔸} {h w : W} {q q'' : E.Q}
    {N : Finset 𝔸} (H : M.step a w = some {Res.mk ∅ (b, w)}) (hj : Join h (E.frame q) w)
    (e : M.AExits E D (Tree.ret b : Tree S.R (S.R a)) h q ∅ N b h q'') :
    M.AExits E D (Tree.op a) h q ∅ N b h q'' := by
  have hs : M.Step (Tree.op a) w ∅ (Tree.ret b) w :=
    step_op_iff.2 ⟨_, b, H, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩
  have e' : M.AExits E (D ∪ ∅) (Tree.ret b : Tree S.R (S.R a)) h q ∅ N b h q'' := by
    rwa [Finset.union_empty]
  have := AExits.step hj hs hj (Finset.disjoint_empty_left D) e'
  rwa [Finset.union_empty] at this

end Along

open Classical in
theorem proof_asys_op_ro {E : Env 𝔸 W} {a : S.Act} {h : W} {b : S.R a}
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) :
    Sys.WSim (M.asys E) (M.asys E) (fun (u v : Finset 𝔸 × Tree S.R (S.R a) × W × E.Q) =>
      u.2.2.1 = h ∧ (u.2.1 = Tree.op a ∨ u.2.1 = Tree.ret b) ∧
        v = (u.1, Tree.ret b, h, u.2.2.2))
      (fun u => if u.2.1 = Tree.op a then 1 else 0) where
  step := by
    rintro ⟨D, c, h₁, q⟩ _ ⟨D', c', h', q'⟩ ⟨hh, hc, rfl⟩ hs
    obtain ⟨w, B, w', hj, hst, hj', -, hD, hq⟩ := asys_step_iff.1 hs
    dsimp only at hh hc hj hst hj' hD hq ⊢
    subst hh hq
    rcases hc with rfl | rfl
    · obtain ⟨rfl, rfl, rfl, -⟩ := proof_step_op_ro (H _ _ hj) hj hst hj'
      rw [Finset.union_empty] at hD
      subst hD
      refine Or.inr ⟨⟨rfl, Or.inr rfl, rfl⟩, ?_⟩
      have hne : (Tree.ret b : Tree S.R (S.R a)) ≠ Tree.op a := Tree.ret_ne_node _ _ _
      simp [hne]
    · exact (M.not_step_ret hst).elim
  move := by
    rintro ⟨D, c, h₁, q⟩ _ acc ⟨D', c', h', q'⟩ ⟨hh, hc, rfl⟩ hm
    obtain ⟨N, w, hmv, hj, hdis, hdh, hD, hc', hh'⟩ := asys_move_iff.1 hm
    dsimp only at hh hc hj hdis hdh hD hc' hh' hmv
    subst hh hh' hc'
    exact ⟨acc, (D', Tree.ret b, h', q'),
      (asys_move_iff (M := M)).2 ⟨N, w, hmv, hj, hdis, hdh, hD, rfl, rfl⟩, id, rfl, hc, rfl⟩
  bot := by
    rintro ⟨D, c, h₁, q⟩ _ ⟨-, hc, -⟩ (hb : c = ⊥)
    subst hb
    rcases hc with hc | hc
    · exact (Tree.bot_ne_node _ _ hc).elim
    · exact (Tree.bot_ne_ret _ hc).elim

theorem ADiv.proof_not_op_ro {E : Env 𝔸 W} {a : S.Act} {h : W} {b : S.R a}
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) {D : Finset 𝔸} {q : E.Q} :
    ¬ M.ADiv E D (Tree.op a) h q := fun hd => by
  rcases hd.unfold with h0 | ⟨w, B, c', w', h', hj, hs, hj', -, hd'⟩
  · exact Tree.bot_ne_node _ _ h0.symm
  · obtain ⟨-, rfl, -, -⟩ := proof_step_op_ro (H _ _ hj) hj hs hj'
    exact ADiv.not_ret hd'

theorem proof_agreeAlong_op_ret {a : S.Act} {h : W} {b : S.R a}
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) :
    M.AgreeAlong (Tree.op a) (Tree.ret b) h := by
  have hR : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q),
      (fun (u v : Finset 𝔸 × Tree S.R (S.R a) × W × E.Q) =>
        u.2.2.1 = h ∧ (u.2.1 = Tree.op a ∨ u.2.1 = Tree.ret b) ∧
          v = (u.1, Tree.ret b, h, u.2.2.2)) (D, Tree.op a, h, q) (D, Tree.ret b, h, q) :=
    fun E D q => ⟨rfl, Or.inl rfl, rfl⟩
  refine ⟨fun E D q hf N q'' o => ⟨?_, ?_⟩, fun E D q _ q' => ⟨?_, ?_⟩,
    fun E D q _ q' => ⟨?_, ?_⟩, fun E D q _ => ⟨?_, ?_⟩⟩
  · rintro ⟨B, x, h', e, rfl⟩
    obtain ⟨hB, hx, hh, e'⟩ := e.proof_op_ro rfl H
    subst hB hx hh
    exact ⟨∅, _, _, e', rfl⟩
  · rintro ⟨B, x, h', e, rfl⟩
    obtain ⟨hB, hx, hh⟩ := e.of_ret
    subst hB hx hh
    obtain ⟨w, hj⟩ := hf
    exact ⟨∅, _, _, e.proof_ret_op_ro (H _ _ hj) hj, rfl⟩
  · rintro ⟨D', c', h', r⟩
    obtain ⟨v', hv', -, -, rfl⟩ := (proof_asys_op_ro H).reach (hR E D q) r
    exact ⟨_, _, _, hv'⟩
  · rintro ⟨D', c', h', r⟩
    obtain ⟨v', hv', -, rfl⟩ := (asys_ret b (Tree.op a)).reach ⟨rfl, rfl⟩ r
    exact ⟨_, _, _, hv'⟩
  · rintro ⟨D', c', h', r, hd⟩
    obtain ⟨v', -, hh, hc, -⟩ := (proof_asys_op_ro H).reach (hR E D q) r
    dsimp only at hh hc
    subst hh
    rcases hc with rfl | rfl
    · exact (ADiv.proof_not_op_ro H hd).elim
    · exact (ADiv.not_ret hd).elim
  · rintro ⟨D', c', h', r, hd⟩
    obtain ⟨v', -, hc, -⟩ := (asys_ret b (Tree.op a)).reach ⟨rfl, rfl⟩ r
    dsimp only at hc
    subst hc
    exact (ADiv.not_ret hd).elim
  · exact fun hi => (proof_asys_op_ro H).inf (hR E D q) hi
  · exact fun hi => (asys_ret b (Tree.op a)).inf ⟨rfl, rfl⟩ hi

theorem proof_psiRo_op {a : S.Act} {h : W} {b : S.R a} (D : Finset 𝔸)
    (H : ∀ g w, Join h g w → M.step a w = some {Res.mk ∅ (b, w)}) :
    M.psiRo (S.R a) D (Tree.op a) h := by
  intro g w hj
  refine ⟨fun hf => ?_, Or.inr ⟨b, (proof_agreeAlong_op_ret fun g' w' hj' => ?_).agreeNom _⟩⟩
  · have := H g w hj
    rw [faults_op_iff.1 hf] at this
    cases this
  · obtain ⟨gg, -, hw'⟩ := join_assoc hj hj'
    exact H gg w' hw'

theorem ARuns.proof_of_op {a : S.Act} {E : Env 𝔸 W} {D : Finset 𝔸} {c c' : Tree S.R (S.R a)}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    c = Tree.op a → (c' = Tree.op a ∧ h' = h ∧ B = ∅) ∨ ∃ b, c' = Tree.ret b := by
  induction r with
  | refl D c h q => exact fun hc => Or.inl ⟨hc, rfl, rfl⟩
  | step _ hs _ _ r _ =>
    intro hc
    subst hc
    obtain ⟨O, b, -, -, -, -, -, rfl⟩ := step_op_iff.1 hs
    exact Or.inr ⟨b, r.of_ret.1⟩
  | move _ _ _ _ _ ih => exact ih

theorem proof_nbAt_op {a : S.Act} {w : W} (hP : M.PersAct a) (D : Finset 𝔸)
    (H : ∀ g w', Join w g w' → ∃ O, M.step a w' = some O ∧ O ≠ ∅) :
    M.NbAt D (Tree.op a) w := by
  intro E _ D₁ q q' _ _ _ hfit B N c' h' r
  rcases r.proof_of_op rfl with ⟨hc, hh, hB⟩ | ⟨b, rfl⟩
  · subst hc hh hB
    obtain ⟨w₁, hj⟩ := r.fits hfit
    obtain ⟨O, hstep, hO⟩ := H _ _ hj
    obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hO
    obtain ⟨B₀, ⟨b, w₁'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (supp a ∪ supp w₁ ∪ (D₁ ∪ N))
    rw [← Res.mk_inter_supp] at ho
    have hda : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (b, w₁')) (supp a) :=
      (hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)).mono_left
        Finset.inter_subset_left
    have hdw : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (b, w₁')) (supp w₁) :=
      (hd.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).mono_left
        Finset.inter_subset_left
    have hdD : Disjoint (B₀ ∩ supp (𝔸 := 𝔸) (b, w₁')) (D₁ ∪ ∅ ∪ N) := by
      rw [Finset.union_empty]
      exact (hd.mono_right Finset.subset_union_right).mono_left Finset.inter_subset_left
    have h0 : M.step a h' ≠ none := by
      obtain ⟨O₀, h1, -⟩ := H _ _ (join_emp h')
      rw [h1]
      exact Option.some_ne_none _
    obtain ⟨h'', hj'⟩ := hP.frame h0 hj hstep ho Finset.inter_subset_right hda hdw
    have hs : M.Step (Tree.op a) w₁ (B₀ ∩ supp (𝔸 := 𝔸) (b, w₁')) (Tree.ret b) w₁' :=
      step_op_iff.2 ⟨O, b, hstep, ho, Finset.inter_subset_right, hda, hdw, rfl⟩
    exact Or.inl ⟨_, _, b, h'',
      (r.trans (ARuns.step hj hs hj' hdD (ARuns.refl _ _ _ _))).exits rfl⟩
  · exact Or.inl ⟨B, N, b, h', r.exits rfl⟩

theorem proof_psiNb_op {a : S.Act} {h : W} (hP : M.PersAct a) (D : Finset 𝔸)
    (H : ∀ g w, Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅) :
    M.psiNb (S.R a) D (Tree.op a) h := by
  intro g w hj
  refine ⟨fun hf => ?_, proof_nbAt_op hP D fun g' w' hj' => ?_⟩
  · obtain ⟨O, hO, -⟩ := H g w hj
    rw [faults_op_iff.1 hf] at hO
    cases hO
  · obtain ⟨gg, -, hw'⟩ := join_assoc hj hj'
    exact H gg w' hw'

end Machine

end SSA
