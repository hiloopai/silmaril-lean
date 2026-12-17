module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruThr.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruThr.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V54a6cc9d.Proofs

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

open _root_.SSA.Machine
open SSA.V54a6cc9d.Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem Along.refl {D : Finset 𝔸} {c₀ : Tree S.R X} {h₀ : W} (hnf : ¬ M.Faults c₀ h₀) :
    Machine.Along M D c₀ h₀ c₀ h₀ :=
  ⟨hnf, fun B _ _ hx hB => ⟨B, hx, hB⟩⟩

theorem Along.step {D : Finset 𝔸} {c₀ c c' : Tree S.R X} {h₀ h h' : W} {B : Finset 𝔸}
    (ha : Machine.Along M D c₀ h₀ c h) (hs : M.Step c h B c' h') (hB : Disjoint B D) :
    Machine.Along M D c₀ h₀ c' h' := by
  refine ⟨?_, fun B' x h'' hx hB' => ?_⟩
  · rintro ⟨c'', w'', a, κ, hr, e, hn⟩
    exact ha.1 ⟨c'', w'', a, κ, Reaches.step hs hr, e, hn⟩
  · exact ha.2 (B ∪ B') x h'' (Exits.step hs hx) (Finset.disjoint_union_left.2 ⟨hB, hB'⟩)

theorem Along.exit {D : Finset 𝔸} {c₀ : Tree S.R X} {h₀ h : W} {x : X}
    (ha : Machine.Along M D c₀ h₀ (Tree.ret x) h) : ∃ B, M.Exits c₀ h₀ B x h ∧ Disjoint B D :=
  ha.2 ∅ x h (Exits.ret x h) (Finset.disjoint_empty_left _)

theorem LocalAct.step_alone (hW : NomSepAlg.W1 𝔸 W) {a : S.Act} (ha : M.LocalAct a)
    {κ : S.R a → Tree S.R X} {h g w w' h' : W} {B : Finset 𝔸} {c' : Tree S.R X}
    (h0 : M.step a h ≠ none) (hj : Join h g w) (hs : M.Step (Tree.node a κ) w B c' w')
    (hj' : Join h' g w') : M.Step (Tree.node a κ) h B c' h' :=
  ha.persAct.step_move hW h0 hj hs hj' (join_emp h) (join_emp h')
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)

variable {Fml : Type u} [Nominal 𝔸 Fml]

theorem safeDTot_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hnb : ∀ a w, M.step a w ≠ some ∅) {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)}
    {lvl : Fml → ℕ} (Sp : PostP 𝔸 W Fml) (τ : Tok 𝔸 Fml) (m : WithTop ℕ) (O : Finset ℕ)
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hnd : ¬ M.Diverges c h) :
    M.SafeDTotRev tot sem lvl (fun _ _ => Set.univ) Sp D (Tree.thrF c) ((h, τ) : Part 𝔸 W Fml) m
      O := by
  by_contra hbad
  refine hnd ⟨fun c h => ¬ M.Faults c h ∧ ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) c ∧
    ¬ M.SafeDTotRev tot sem lvl (fun _ _ => Set.univ) Sp D (Tree.thrF c) ((h, τ) : Part 𝔸 W Fml) m O,
    ⟨hnf, D, hs, hbad⟩, ?_⟩
  clear hbad hnf hs hnd
  rintro c h ⟨hnf, D, hs, hbad⟩
  have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) hs
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact Or.inl rfl
  · refine (hbad ?_).elim
    rw [Tree.thrF_ret] at hsup ⊢
    exact safeDTot_retRev hsup (Set.mem_univ _)
  · refine Or.inr ?_
    by_contra hno
    refine hbad ?_
    rw [Tree.thrF_node_mk] at hsup ⊢
    have h0 : M.step ⟨k, v⟩ h ≠ none := fun e =>
      hnf ⟨_, _, ⟨k, v⟩, κ, Reaches.refl _ _, rfl, e⟩
    have hda : supp (⟨k, v⟩ : S.Act) ⊆ D := supp_subset (Tree.supports_node_act hs)
    refine safeDTot_baseRev hsup fun g w hj =>
      ⟨(hL _).safe h0 hj, fun _ => hnb _ _, fun B b w' hact hd => ?_⟩
    obtain ⟨O₁, hO, hmem, hsub, hdw⟩ := hact
    obtain ⟨h', hj'⟩ := (hL _).frame h0 hj hO hmem hsub (hd.mono_right hda) hdw
    have hstep : M.Step (Tree.node ⟨k, v⟩ κ) w B (κ b) w' :=
      ⟨⟨k, v⟩, κ, O₁, b, rfl, hO, hmem, hsub, ⟨D, hs, hd⟩, hdw, rfl⟩
    have halone : M.Step (Tree.node ⟨k, v⟩ κ) h B (κ b) h' :=
      Machine.LocalAct.step_alone hW (hL _) h0 hj hstep hj'
    refine ⟨h', hj', ?_⟩
    by_contra hbad'
    refine hno ⟨B, κ b, h', halone, ?_, _, ?_, hbad'⟩
    · rintro ⟨c'', w'', a, κ', hr, e, hn⟩
      exact hnf ⟨c'', w'', a, κ', Reaches.step halone hr, e, hn⟩
    · have hN : M.StepN (Tree.node ⟨k, v⟩ κ) w B (supp (b, w')) (κ b) w' :=
        ⟨⟨k, v⟩, κ, O₁, b, rfl, hO, hmem, hsub, ⟨D, hs, hd⟩, hdw, rfl, rfl⟩
      refine (hN.supports hs).mono (Finset.coe_subset.2 ?_)
      exact Finset.union_subset_union_left Finset.subset_union_left

omit [Nominal 𝔸 X] [Nominal 𝔸 Fml] in
theorem acts_local_thrF (hL : ∀ a, M.LocalAct a) (c : Tree S.R X) :
    Machine.Acts (M.LocalNode Fml) (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X) := by
  refine ⟨fun c => ∃ c₁ : Tree S.R X, c = Tree.thrF c₁, ⟨c, rfl⟩, ?_⟩
  rintro _ a κ ⟨c₁, rfl⟩ e
  rcases Tree.cases c₁ with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ₁, rfl⟩
  · rw [Tree.thrF_bot] at e
    exact (Tree.bot_ne_node _ _ e).elim
  · rw [Tree.thrF_ret] at e
    exact (Tree.ret_ne_node _ _ _ e).elim
  · rw [Tree.thrF_node_mk] at e
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨⟨k, v, rfl, hL _⟩, fun r => ⟨κ₁ r, rfl⟩⟩

end Machine

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

section Done

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem done_dom : (Cfg.done T t x p o : Cfg 𝔸 S W Fml X).pool.dom = ∅ :=
  one_done_pool

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem done_out : (Cfg.done T t x p o : Cfg 𝔸 S W Fml X).out.val t = some (x, p) :=
  one_done_out

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem done_ne_one {T' : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p' : Part 𝔸 W Fml} : (Cfg.done T t x p o : Cfg 𝔸 S W Fml X) ≠ Cfg.one T' t c p' o := fun e =>
  one_dom_ne (T := T') (t := t) (c := c) (p := p') (o := o) (by rw [← e]; exact done_dom)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem step_done (g : Part 𝔸 W Fml) :
    Step M sem (Cfg.one T t (Tree.ret x) p o) g t ∅ ∅ (Cfg.done T t x p o) :=
  Step.ret (FMap.val_single_self _ _)

private theorem smul_done' (π : FinPerm 𝔸) :
    π • (Cfg.done T t x p o : Cfg 𝔸 S W Fml X) =
      Cfg.done (π • T) (π t) (π • x) (π • p) (π • o) := by
  unfold Cfg.done
  rw [Cfg.smul_putOut, Cfg.smul_dropThr, Cfg.smul_one, Tree.smul_ret]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem Move.one_done {c : Tree (thrSigF 𝔸 Fml S).R X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {σ₁ : Cfg 𝔸 S W Fml X} (h : Move sem (Cfg.one T t c p o) g l σ₁ g') :
    ∃ T₁ : Tbl 𝔸 W Fml, σ₁ = Cfg.one T₁ t c p o ∧
      Move sem (Cfg.done T t x p o : Cfg 𝔸 S W Fml X) g l (Cfg.done T₁ t x p o) g' := by
  cases h with
  | quiet hq => exact ⟨T, rfl, .quiet hq⟩
  | node hact hn =>
    refine ⟨_, rfl, Move.node (σ := Cfg.done T t x p o) hact ?_⟩
    refine hn.mono_right fun a ha => ?_
    rcases Finset.mem_union.1 ha with ha | ha
    · rw [done_dom] at ha
      exact absurd ha (Finset.notMem_empty _)
    · have ha' : a ∈ (FMap.empty.insert t (x, p) : FMap 𝔸 (X × Part 𝔸 W Fml)).dom := ha
      rw [FMap.dom_insert, FMap.dom_empty] at ha'
      have e : a = t := by simpa using ha'
      subst e
      exact Finset.mem_union_left _ (FMap.mem_dom_of_eq_some (FMap.val_single_self _ _))
  | cont ho _ _ => cases ho

end Done

section Thr

variable [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem one_setThr' (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p p' : Part 𝔸 W Fml) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).setThr t c' p' = Cfg.one T t c' p' o := by
  simp [Cfg.one, Cfg.setThr, fmap_single_insert]

theorem estep_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {τ : Tok 𝔸 Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hK : Known E D (Cfg.one T t (Tree.thrF c) (h, τ) o) q) (hnf : ¬ M.Faults c h)
    (hs : (sys M sem E).step (D, Cfg.one T t (Tree.thrF c) (h, τ) o, q) u') :
    (∃ (B : Finset 𝔸) (c' : Tree S.R X) (h' : W),
      u'.2 = (Cfg.one T t (Tree.thrF c') (h', τ) o, q) ∧ M.Step c h B c' h' ∧ Disjoint B D) ∨
    ∃ x, c = Tree.ret x ∧ u' = (D, Cfg.done T t x (h, τ) o, q) := by
  have hc : Supports (↑D : Set 𝔸) c := Tree.supports_of_thrF
    (Cfg.supports_thr hK.pool (FMap.val_single_self _ _)).2.1
  have hs' : EStep M sem E.part (D, Cfg.one T t (Tree.thrF c) (h, τ) o, q) u' := hs
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exfalso
    rw [Tree.thrF_bot] at hs'
    cases hs' with
    | @mk _ _ σ₂ _ s B N z hFz hst hd =>
      obtain rfl := Finset.mem_singleton.1 (show s ∈ ({t} : Finset 𝔸) from hst.mem_pool)
      exact hst.not_bot (FMap.val_single_self _ _)
  · refine Or.inr ⟨x, rfl, ?_⟩
    rw [Tree.thrF_ret] at hs' hK
    cases hs' with
    | @mk _ _ σ₂ _ s B N z hFz hst hd =>
      obtain rfl := Finset.mem_singleton.1 (show s ∈ ({t} : Finset 𝔸) from hst.mem_pool)
      obtain ⟨rfl, rfl, rfl⟩ := hst.ret_inv (FMap.val_single_self _ _)
      rw [Finset.union_empty, Finset.union_eq_left.2 (hK.supp_whole hFz)]
      rfl
  · refine Or.inl ?_
    rw [Tree.thrF_node_mk] at hs' hK
    cases hs' with
    | @mk _ _ σ₂ _ s B N z hFz hst hd =>
      obtain rfl := Finset.mem_singleton.1 (show s ∈ ({t} : Finset 𝔸) from hst.mem_pool)
      have hsc : (Cfg.one T s (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act)
          fun b => Tree.thrF (κ b)) (h, τ) o : Cfg 𝔸 S W Fml X).pool.val s =
            some (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun b => Tree.thrF (κ b),
              (h, τ)) :=
        FMap.val_single_self _ _
      obtain ⟨e, z', b, w', h', he, hj, hact, hj', rfl, rfl⟩ := hst.base_inv hsc
      obtain rfl := join_func hj (hFz.thr_join hsc he)
      obtain ⟨O₁, hO, hmem, hsub, hdw⟩ := hact
      have hdB : Disjoint B D := hd.mono_right Finset.subset_union_left
      have h0 : M.step ⟨k, v⟩ h ≠ none := fun e' =>
        hnf ⟨_, _, ⟨k, v⟩, κ, Machine.Reaches.refl _ _, rfl, e'⟩
      have hstep : M.Step (Tree.node ⟨k, v⟩ κ) z'.1 B (κ b) w' :=
        ⟨⟨k, v⟩, κ, O₁, b, rfl, hO, hmem, hsub, ⟨D, hc, hdB⟩, hdw, rfl⟩
      refine ⟨B, κ b, h', ?_, Machine.LocalAct.step_alone hW (hL _) h0 hj.1 hstep hj', hdB⟩
      show ((Cfg.one T s _ (h, τ) o : Cfg 𝔸 S W Fml X).setThr s (Tree.thrF (κ b)) (h', τ), q) = _
      rw [one_setThr']

variable {D₁ : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml} {q : E.Q}

theorem sreach_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hK : Start E D₁ T t p o q) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀) (hnf : ¬ M.Faults c₀ p.1)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q) u') :
    (∃ (c : Tree S.R X) (h : W), u'.2 = (Cfg.one T t (Tree.thrF c) (h, p.2) o, q) ∧
      Machine.Along M D₁ c₀ p.1 c h) ∨
    ∃ (x : X) (h : W), u'.2 = (Cfg.done T t x (h, p.2) o, q) ∧
      ∃ B, M.Exits c₀ p.1 B x h ∧ Disjoint B D₁ := by
  have hK₀ : Known E D₁ (Cfg.one T t (Tree.thrF c₀) p o) q :=
    hK.known (Tree.thrF_supports hc₀)
  induction hr with
  | refl => exact Or.inl ⟨c₀, p.1, rfl, Machine.Along.refl hnf⟩
  | @tail b u' hrb hst ih =>
    obtain ⟨Db, σb, qb⟩ := b
    have hKb := Known.reach hW (Sys.SReach.reach hrb) hK₀
    have hDb : D₁ ⊆ Db := names_of_reach (Sys.SReach.reach hrb)
    rcases ih with ⟨c, h, e, ha⟩ | ⟨x, h, e, -⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rcases estep_thrF hW hL hKb ha.1 hst with ⟨B, c', h', e', hs, hB⟩ | ⟨x, rfl, rfl⟩
      · exact Or.inl ⟨c', h', e', Machine.Along.step ha hs (hB.mono_right hDb)⟩
      · exact Or.inr ⟨x, h, rfl, Machine.Along.exit ha⟩
    · exfalso
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have hst' : EStep M sem E.part (Db, Cfg.done T t x (h, p.2) o, qb) u' := hst
      cases hst' with
      | mk hF hs hd =>
        have hmem := hs.mem_pool
        rw [done_dom] at hmem
        exact Finset.notMem_empty _ hmem

theorem reach_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hK : Start E D₁ T t p o q) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀) (hnf : ¬ M.Faults c₀ p.1)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q) u') :
    (∃ (T' : Tbl 𝔸 W Fml) (c : Tree S.R X) (h : W),
      u'.2.1 = Cfg.one T' t (Tree.thrF c) (h, p.2) o ∧ Machine.Along M D₁ c₀ p.1 c h) ∨
    ∃ B x h, M.Exits c₀ p.1 B x h := by
  have hK₀ : Known E D₁ (Cfg.one T t (Tree.thrF c₀) p o) q :=
    hK.known (Tree.thrF_supports hc₀)
  induction hr with
  | refl => exact Or.inl ⟨T, c₀, p.1, rfl, Machine.Along.refl hnf⟩
  | @tail b u' hrb htr ih =>
    rcases ih with ⟨T', c, h, e, ha⟩ | hex
    · obtain ⟨Db, σb, qb⟩ := b
      obtain rfl : σb = Cfg.one T' t (Tree.thrF c) (h, p.2) o := e
      have hKb := Known.reach hW hrb hK₀
      have hDb : D₁ ⊆ Db := names_of_reach hrb
      rcases htr with hst | ⟨acc, hm⟩
      · rcases estep_thrF hW hL hKb ha.1 hst with ⟨B, c', h', e', hs, hB⟩ | ⟨x, rfl, -⟩
        · exact Or.inl ⟨T', c', h', congrArg Prod.fst e', Machine.Along.step ha hs (hB.mono_right hDb)⟩
        · obtain ⟨B, hx, -⟩ := Machine.Along.exit ha
          exact Or.inr ⟨B, x, h, hx⟩
      · obtain ⟨T'', hσ, -⟩ := emove_one hm (Tree.thrF c)
        exact Or.inl ⟨T'', c, h, hσ, ha⟩
    · exact Or.inr hex

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem good_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hnb : ∀ a w, M.step a w ≠ some ∅) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀)
    (hF : Fits sem (Cfg.one T t (Tree.thrF c₀) p o) (E.part q)) (hnf : ¬ M.Faults c₀ p.1)
    (hnd : ¬ M.Diverges c₀ p.1) :
    M.SafeDTotRev True sem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅) D₁ (Tree.thrF c₀) p ⊤ ∅ ∧
      GoodRev M sem D₁ (Cfg.one T t (Tree.thrF c₀) p o) (E.part q) := by
  have hsafe : M.SafeDTotRev True sem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅) D₁
      (Tree.thrF c₀) p ⊤ ∅ :=
    Machine.safeDTot_thrF hW hL hnb (fun _ _ => ∅) p.2 ⊤ ∅ hc₀ hnf hnd
  exact ⟨hsafe, good_one_of_safeDRev (Sp := fun _ => ∅)
    (hsafe.safeD.conseq (fun _ _ _ => Set.mem_univ _) fun _ _ hy => hy.elim fun _ h => h.elim)
    (Finset.Subset.refl _) (stopOk_empty o) hF⟩

theorem runsFirst_thrF (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Start E D₁ T t p o q) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀)
    (hF : Fits sem (Cfg.one T t (Tree.thrF c₀) p o) (E.part q)) (hnf : ¬ M.Faults c₀ p.1)
    (hnd : ¬ M.Diverges c₀ p.1) :
    RunsFirstNoAct M sem E t D₁ (Cfg.one T t (Tree.thrF c₀) p o) q (Tree.thrF c₀) Tree.ret := by
  obtain ⟨hsafe, hG⟩ := good_thrF (T := T) (t := t) (o := o) (E := E) (q := q) hW hL hnb hc₀ hF
    hnf hnd
  exact local_first_via_sound_noAct hW hE hI (fun a => (hL a).persAct) hsem trivial hsafe
    (Machine.acts_local_thrF hL c₀) Tree.ret (Finset.Subset.refl _)
    (hK.known (Tree.thrF_supports hc₀)) hG
    (by rw [Tree.bind_ret]; exact FMap.val_single_self _ _)

theorem ShLe.ret_done {G D : Finset 𝔸} {y : X} {p' : Part 𝔸 W Fml} {q : E.Q}
    (hK : Known E D (Cfg.one T t (Tree.ret y) p' o : Cfg 𝔸 S W Fml X) q) :
    ShLeB387 M sem E G (D, Cfg.one T t (Tree.ret y) p' o, q) (D, Cfg.done T t y p' o, q) := by
  refine ShLeB387.of_lead
    (R := fun (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) => ∃ T' : Tbl 𝔸 W Fml,
      u.2.1 = Cfg.one T' t (Tree.ret y) p' o ∧ v = (u.1, Cfg.done T' t y p' o, u.2.2) ∧
        Known E u.1 u.2.1 u.2.2)
    (Sw := fun u v => u = v) ⟨?_, ?_, ?_⟩ ?_ (fun u v e => e ▸ ShLeB387.refl G u) ⟨T, rfl, rfl, hK⟩
  ·
    rintro ⟨D', σ, q'⟩ v u' ⟨T', e, rfl, hK'⟩ hs
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) p' o := e
    have hs' : EStep M sem E.part (D', Cfg.one T' t (Tree.ret y) p' o, q') u' := hs
    cases hs' with
    | @mk _ _ σ₂ _ s B N z hFz hst hd =>
      obtain rfl := Finset.mem_singleton.1 (show s ∈ ({t} : Finset 𝔸) from hst.mem_pool)
      obtain ⟨rfl, rfl, rfl⟩ := hst.ret_inv (FMap.val_single_self _ _)
      show (D' ∪ ∅ ∪ supp z.1, _, q') = (D', Cfg.done T' s y p' o, q')
      rw [Finset.union_empty, Finset.union_eq_left.2 (hK'.supp_whole hFz)]
      rfl
  ·
    rintro ⟨D', σ, q'⟩ v b u' ⟨T', e, rfl, hK'⟩ hm
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) p' o := e
    have hKu := hK'.move hm
    have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l b q')
        (D', Cfg.one T' t (Tree.ret y) p' o, q') u' := hm
    cases hm' with
    | @mk _ _ σ' _ q'' B N l z hF hmE hmv hfit hd =>
      obtain ⟨T₁, rfl, hmv'⟩ := Move.one_done (x := y) hmv
      obtain ⟨z', hF', hz'⟩ := (step_done (M := M) (E.part q')).fitsAt_fst hF
        (fun k v κ p e => Tree.ret_ne_node _ _ _
          (Prod.mk.inj (Option.some.inj ((FMap.val_single_self _ _).symm.trans e))).1)
      have hfit' : Fits sem (Cfg.done T₁ t y p' o) (E.part q'') :=
        (step_done (M := M) (E.part q'')).fits hfit
      refine ⟨b, (D' ∪ N ∪ supp z.1, Cfg.done T₁ t y p' o, q''), ?_, id, T₁, rfl, rfl, hKu⟩
      have h1 := EMove.mk (mv := fun q B N l q' => E.move q B N l b q') (D := D') hF' hmE hmv'
        hfit' (by rw [hz']; exact hd)
      rw [hz'] at h1
      exact h1
  ·
    rintro ⟨D', σ, q'⟩ v ⟨T', e, -, -⟩ ⟨s, p₁, hb⟩
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) p' o := e
    by_cases hst : s = t
    · subst hst
      have e' := (FMap.val_single_self _ _).symm.trans hb
      exact Tree.bot_ne_ret y (Prod.mk.inj (Option.some.inj e')).1.symm
    · rw [show (Cfg.one T' t (Tree.ret y) p' o : Cfg 𝔸 S W Fml X).pool.val s = none from
        FMap.val_single_of_ne hst _] at hb
      cases hb
  · rintro ⟨D', σ, q'⟩ v ⟨T', e, rfl, -⟩
    obtain rfl : σ = Cfg.one T' t (Tree.ret y) p' o := e
    exact ⟨rfl, fun he => (one_dom_ne he).elim⟩

end Thr

theorem DetThru.thrF (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml}
    (hs : Supports (↑D : Set 𝔸) c₀) (hd : M.Det c₀ {p.1}) :
    DetThru M sem D (Tree.thrF c₀) p := by
  intro E _ D₁ q t T o hD hK hF
  have hc₀ : Supports (↑D₁ : Set 𝔸) c₀ := hs.mono (Finset.coe_subset.2 hD)
  obtain ⟨hnf, hone⟩ := hd p.1 rfl emp p.1 (join_emp _)

  have hnd : ∀ B x h, M.Exits c₀ p.1 B x h → ¬ M.Diverges c₀ p.1 := by
    intro B x h hx
    rcases hone with ⟨-, hno⟩ | ⟨-, -, hnd, -⟩
    · exact (hno _ ⟨B, x, h, hx, rfl⟩).elim
    · exact hnd
  have hK₀ : Known E D₁ (Cfg.one T t (Tree.thrF c₀) p o) q :=
    hK.known (Tree.thrF_supports hc₀)
  refine ⟨?_, ?_⟩
  ·
    rintro ⟨σ', q', hemp, D', hr⟩
    rcases reach_thrF hW hL hK hc₀ hnf hr with ⟨T', c, h, e, -⟩ | ⟨B, x, h, hx⟩
    · have e' : σ' = Cfg.one T' t (Tree.thrF c) (h, p.2) o := e
      rw [e'] at hemp
      exact (one_dom_ne hemp).elim
    · have hRF := runsFirst_thrF hW hE hI hL hnb hsem hK hc₀ hF hnf (hnd B x h hx)
      obtain ⟨D₂, y, p', hrun, -⟩ := hRF.1 (fun _ => True) false
        (fun _ _ _ => Or.inr fun _ => trivial) (fun _ _ _ _ _ => trivial)
        ⟨_, Sys.Reach.refl _, trivial, fun e => nomatch e⟩
      rw [one_setThr'] at hrun
      have hsr : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q)
          (D₂, Cfg.one T t (Tree.ret y) p' o, q) :=
        Sys.rtg_mono (fun _ _ h => SStep.step h) hrun.srun
      obtain ⟨z, hz⟩ : Fits sem (Cfg.one T t (Tree.ret y) p' o) (E.part q) :=
        (GoodRev.reach hsr.reach (good_thrF hW hL hnb hc₀ hF hnf (hnd B x h hx)).2).fits
      exact ⟨D₂ ∪ ∅ ∪ supp z.1, y, p',
        hsr.tail (EStep.mk hz (step_done _) (Finset.disjoint_empty_left _))⟩
  ·
    intro D₂ z r hsr
    rcases sreach_thrF hW hL hK hc₀ hnf hsr with ⟨c, h, e, -⟩ | ⟨x, h, e, B₂, hx₂, hB₂⟩
    · exact (done_ne_one (congrArg Prod.fst e)).elim
    have e₁ : (Cfg.done T t z r o : Cfg 𝔸 S W Fml X) = Cfg.done T t x (h, p.2) o :=
      congrArg Prod.fst e
    have e₂ : (z, r) = (x, ((h, p.2) : Part 𝔸 W Fml)) :=
      Option.some.inj (by rw [← done_out (T := T) (t := t) (o := o), e₁, done_out])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
    have hRF := runsFirst_thrF hW hE hI hL hnb hsem hK hc₀ hF hnf (hnd B₂ z h hx₂)
    refine ShLeB387.of_runsFirst_noAct hRF (Finset.Subset.refl _) fun D' y p' hrun => ?_
    rw [one_setThr'] at hrun ⊢
    have hsr' : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q)
        (D', Cfg.one T t (Tree.ret y) p' o, q) :=
      Sys.rtg_mono (fun _ _ h => SStep.step h) hrun.srun
    have hK' : Known E D' (Cfg.one T t (Tree.ret y) p' o) q := Known.reach hW hsr'.reach hK₀
    have hD' : D₁ ⊆ D' := names_of_reach hsr'.reach
    rcases sreach_thrF hW hL hK hc₀ hnf hsr' with ⟨c, h₁, e, ha⟩ | ⟨x, h₁, e, -⟩
    swap
    · exact (done_ne_one (congrArg Prod.fst e).symm).elim
    have e₃ := congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.pool.val t) (congrArg Prod.fst e)
    simp only [Cfg.one, FMap.val_single_self, Option.some.injEq, Prod.mk.injEq] at e₃
    obtain ⟨ec, rfl⟩ := e₃
    obtain rfl : c = Tree.ret y :=
      Tree.thrF_injective (𝔸 := 𝔸) (Fml := Fml) (by rw [Tree.thrF_ret]; exact ec.symm)
    obtain ⟨B₁, hx₁, hB₁⟩ := Machine.Along.exit ha

    have hres : Res.mk B₁ (y, h₁) = Res.mk B₂ (z, h) := by
      rcases hone with ⟨-, hno⟩ | ⟨o₁, -, -, huniq⟩
      · exact (hno _ ⟨B₁, y, h₁, hx₁, rfl⟩).elim
      · rw [huniq _ ⟨B₁, y, h₁, hx₁, rfl⟩, huniq _ ⟨B₂, z, h, hx₂, rfl⟩]
    obtain ⟨π, hπe, hπ, -, -⟩ := Res.exists_perm_of_mk_eq hres D₁ hB₁ hB₂
    have hπe' : (π • y, π • h₁) = (z, h) := hπe
    obtain ⟨hπy, hπh⟩ := Prod.mk.inj hπe'

    have hπT : π • T = T := hK.tbl π fun a ha => hπ a (Finset.mem_coe.1 ha)
    have hπt : π t = t := hπ t hK.id
    have hπp : π • p = p := smul_eq_of_fixes_supp fun a ha => hπ a (hK.part ha)
    have hπq : π • q = q := hK.state π fun a ha => hπ a (Finset.mem_coe.1 ha)
    have hπo : π • o = o := by
      cases o with
      | none => rfl
      | some Q => exact congrArg some (smul_eq_of_fixes_supp fun a ha => hπ a (hK.tok Q rfl ha))
    have hπp2 : π • p.2 = p.2 := congrArg Prod.snd hπp
    have hdone : π • (Cfg.done T t y (h₁, p.2) o : Cfg 𝔸 S W Fml X) = Cfg.done T t z (h, p.2) o := by
      rw [smul_done', hπT, hπt, hπo, hπy]
      show Cfg.done T t z (π • h₁, π • p.2) o = _
      rw [hπh, hπp2]

    have hKd : Known E D' (Cfg.done T t y (h₁, p.2) o : Cfg 𝔸 S W Fml X) q := by
      have hst : Step M sem (Cfg.one T t (Tree.ret y) (h₁, p.2) o) (E.part q) t ∅ ∅
          (Cfg.done T t y (h₁, p.2) o) := step_done _
      have hsup := hst.supports hW hK'.pool
      rw [Finset.union_empty] at hsup
      exact ⟨hK'.env, hsup, hK'.state⟩
    have h2 := ShLeB387.rename (M := M) hW hE hsem hK.env hKd hD' hπ D₂
    rw [hdone, hπq] at h2
    exact (ShLe.ret_done hK').trans (h2.fewer Finset.subset_union_right)

end SC.Pool

end SSA.V54a6cc9d.Proofs
