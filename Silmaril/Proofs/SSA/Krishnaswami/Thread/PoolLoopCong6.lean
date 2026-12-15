module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong6.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

namespace Sys

variable {St St' : Type*}

theorem WSim.proof_reach_step {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}
    (hS : WSim U V R μ) (Inv : St → Prop)
    (hstep : ∀ u u', Inv u → U.step u u' → μ u' < μ u → Inv u')
    (hmove : ∀ u b u', Inv u → U.move u b u' → Inv u')
    {u w : St} {v : St'} (hr : U.Reach u w) (hR : R u v) (hI : Inv u) :
    (∃ v₁ v₂ v', V.Reach v v₁ ∧ V.step v₁ v₂ ∧ V.Reach v₂ v' ∧ R w v') ∨
      ∃ v', V.Reach v v' ∧ R w v' ∧ Inv w := by
  induction hr with
  | refl => exact Or.inr ⟨v, Reach.refl v, hR, hI⟩
  | @tail mid w _ ht ih =>
    rcases ih with ⟨v₁, v₂, v', h1, h2, h3, hR'⟩ | ⟨v', h1, hR', hI'⟩
    · obtain ⟨v'', h4, hR''⟩ := hS.reach hR' (Relation.ReflTransGen.single ht)
      exact Or.inl ⟨v₁, v₂, v'', h1, h2, h3.trans h4, hR''⟩
    · rcases ht with hs | ⟨b, hm⟩
      · rcases hS.step _ _ _ hR' hs with ⟨v₁, v'', hv₁, hv'', hR''⟩ | ⟨hR'', hμ⟩
        · exact Or.inl ⟨v', v₁, v'', h1, hv₁, hv''.reach, hR''⟩
        · exact Or.inr ⟨v', h1, hR'', hstep _ _ hI' hs hμ⟩
      · obtain ⟨b', v'', hv'', -, hR''⟩ := hS.move _ _ _ _ hR' hm
        exact Or.inr ⟨v'', h1.trans (Reach.move hv''), hR'', hmove _ _ _ hI' hm⟩

end Sys

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_pool_val_other {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s t : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hts : t ≠ s) (htB : t ∉ B) :
    σ'.pool.val t = σ.pool.val t := by
  cases h <;>
    simp_all [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.putOut, Cfg.setRest, Cfg.setTok,
      Cfg.dropTok]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_grow_or_gone {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hnr : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p)) :
    s ∉ σ'.pool.dom ∨ σ.pool.dom ⊆ σ'.pool.dom := by
  cases h <;> first
    | exact (hnr _ _ ‹_›).elim
    | (left
       simp [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, Cfg.setRest, Cfg.dropTok, FMap.dom_erase]
       done)
    | (right
       intro b hb
       simp only [Cfg.setThr, Cfg.withTbl, Cfg.setTok, FMap.dom_insert, Finset.mem_insert]
       tauto)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem NoRight.proof_estep {Q : Type u} {part : Q → Part 𝔸 W Fml} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q} (h : NoRight t v)
    (hs : EStep M sem part v v') (hμ : rmeas v' < rmeas v) : NoRight t v' := by
  cases hs with
  | @mk D σ σ' q s B N z hF hst hd =>
    obtain ⟨htD, hp, ho⟩ := h
    have htB : t ∉ B := fun hb => Finset.disjoint_left.1 hd hb (Finset.mem_union_left _ htD)
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ htD), ?_⟩
    by_cases hret : ∃ y p, σ.pool.val s = some (Tree.ret y, p)
    · obtain ⟨y, p, hy⟩ := hret
      obtain ⟨-, -, rfl⟩ := hst.ret_inv hy
      by_cases hts : t = s
      · subst hts
        refine ⟨fun a p' e => ?_, fun a p' e => ?_⟩
        · simp [Cfg.dropThr, Cfg.putOut] at e
        · have e' : (y, p) = (Sum.inr a, p') := by simpa [Cfg.dropThr, Cfg.putOut] using e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
          exact hp a p hy
      · refine ⟨fun a p' e => hp a p' ?_, fun a p' e => ho a p' ?_⟩
        · simpa [Cfg.dropThr, Cfg.putOut, FMap.val_erase_of_ne _ hts] using e
        · simpa [Cfg.dropThr, Cfg.putOut, FMap.val_insert_of_ne _ hts] using e
    · have hnr : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p) := fun x p e => hret ⟨x, p, e⟩
      have hout := hst.out_eq hnr
      refine ⟨fun a p' e => ?_, fun a p' e => ho a p' (by rw [hout] at e; exact e)⟩
      by_cases hts : t = s
      · subst hts
        rcases hst.proof_grow_or_gone hnr with hgone | hgrow
        · rw [FMap.not_mem_dom_iff.1 hgone] at e
          cases e
        · have hc := Finset.card_le_card hgrow
          have hμ' : 2 * σ'.pool.dom.card + σ'.out.dom.card <
              2 * σ.pool.dom.card + σ.out.dom.card := hμ
          rw [hout] at hμ'
          omega
      · rw [hst.proof_pool_val_other hts htB] at e
        exact hp a p' e

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem NoRight.proof_emove {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Q → Prop} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q} (h : NoRight t v)
    (hm : EMove sem part mv v v') : NoRight t v' := by
  cases hm with
  | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
    obtain ⟨htD, hp, ho⟩ := h
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ htD),
      fun a p e => hp a p (by rw [hmv.ids.1] at e; exact e),
      fun a p e => ho a p (hmv.out_sub e)⟩

section Stuck

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem proof_sreach_of_stuck (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : (sys M sem E).Reach u u') (hF : F u.2.2) :
    (sys M sem E).SReach u u' ∧ F u'.2.2 := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hF⟩
  | tail _ ht ih =>
    obtain ⟨hs, hF'⟩ := ih
    rcases ht with hst | ⟨acc, hm⟩
    · refine ⟨hs.tail hst, ?_⟩
      rw [sreach_env (Relation.ReflTransGen.single hst)]
      exact hF'
    · have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') _ _ := hm
      cases hm' with
      | mk _ hmE _ _ _ => exact (hstuck _ hF' _ _ _ _ _ hmE).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem DivF.proof_div (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : DivF M sem E F u) (hF : F u.2.2) :
    (sys M sem E).Div u := by
  obtain ⟨u₁, hr, -, hd⟩ := h
  exact Sys.Div.of_sreach (proof_sreach_of_stuck hstuck hr hF).1 hd

theorem DivF.proof_more [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} (hK : Known E D σ q) (hsd : sd ⊆ D)
    (hD : D ⊆ D') (h : DivF M sem E F (D, σ, q)) : DivF M sem E F (D', σ, q) := by
  obtain ⟨u₁, hr, hFu, hd⟩ := h
  have hS := more_sim (M := M) hW hE hsem hK.env D'
  obtain ⟨v₁, hr', hR⟩ := hS.reach (moreRel_one hK hD) hr
  have hd' := hS.div hR hd
  obtain ⟨-, -, π, hπ, rfl⟩ := hR
  exact ⟨_, hr', hF π (fun a ha => hπ a (hsd ha)) _ hFu, hd'⟩

variable {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_resume_keep (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (hF : F v.2.2.2.2) (h : (sys M sem (E.resume M sem d F)).tr v v') : F v'.2.2.2.2 := by
  rw [sys_resume] at h
  rcases h with ha | ⟨acc, ⟨hb, -⟩ | hm⟩
  · exact w3r_keep (M := M) (sem := sem) (d := d) F _ _ hF (Or.inl ha)
  · exact w3r_keep (M := M) (sem := sem) (d := d) F _ _ hF (Or.inr hb)
  · obtain ⟨B, N, l, hmE⟩ := w3r_move hm
    exact (hstuck _ hF _ _ _ _ _ hmE).elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_gate_of_ok {E₀ : Env 𝔸 W Fml (Y ⊕ A)} (ok : E₀.Q → Prop)
    (hok : ∀ u u', ok u.2.2 → (sys M sem E₀).tr u u' → ok u'.2.2) :
    Sys.Sim (sys M sem E₀) (sys M sem (E₀.gate ok))
      (fun u v => ok u.2.2 ∧ ∃ b, v = (u.1, u.2.1, (u.2.2, b))) where
  step := by
    rintro u _ u' ⟨ho, b, rfl⟩ hs
    have ho' := hok u u' ho (Or.inl hs)
    cases hs with
    | @mk D σ σ' q s B N z hF hs hd =>
      exact ⟨_, EStep.mk (part := (E₀.gate ok).part) (q := (q, b)) hF hs hd, ho', b, rfl⟩
  move := by
    rintro u _ acc u' ⟨ho, b, rfl⟩ hm
    have ho' := hok u u' ho (Or.inr ⟨acc, hm⟩)
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      exact ⟨acc, _, EMove.mk (part := (E₀.gate ok).part) (q := (q, b)) (q' := (q', b || acc)) hF
        ⟨hmE, rfl, fun _ _ _ _ _ => Or.inr ho⟩ hmv hfit hd, id, ho', b || acc, rfl⟩
  bot := by
    rintro u _ ⟨-, b, rfl⟩ hb
    exact hb

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_loop_flag (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).Reach u w)
    (hu : u.2.2.2 = true → F u.2.2.1.2.2) : w.2.2.2 = true → F w.2.2.1.2.2 := by
  induction h with
  | refl => exact hu
  | @tail mid w _ ht ih =>
    intro hw
    rcases ht with hs | ⟨acc, hm⟩
    · have hfl := gate_step_flag hs
      obtain ⟨_, hs', rfl⟩ := (gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem d F)
        ok).step _ _ _ rfl hs
      exact proof_resume_keep hstuck (ih (hfl.symm.trans hw)) (Or.inl hs')
    · have hfl := gate_move_flag hm
      obtain ⟨acc', _, hm', hacc, rfl⟩ := (gate_sim (M := M) (sem := sem)
        (E₀ := E.resume M sem d F) ok).move _ _ _ _ rfl hm
      by_cases hmid : mid.2.2.2 = true
      · exact proof_resume_keep hstuck (ih hmid) (Or.inr ⟨acc', hm'⟩)
      · have hor : (mid.2.2.2 || acc) = true := hfl.symm.trans hw
        have hacc' : acc = true := by
          rcases Bool.or_eq_true_iff.1 hor with h | h
          · exact absurd h hmid
          · exact h
        obtain rfl := hacc hacc'
        have hm₂ := hm'
        rw [sys_resume] at hm₂
        have h2 : ((W3r M sem E d).b (mid.1, mid.2.1, mid.2.2.1) (w.1, w.2.1, w.2.2.1) ∧
            (true = true → F mid.2.2.1.2.2)) ∨
            (W3r M sem E d).m (mid.1, mid.2.1, mid.2.2.1) true (w.1, w.2.1, w.2.2.1) := hm₂
        rcases h2 with ⟨-, h⟩ | hm''
        · exact proof_resume_keep hstuck (h rfl) (Or.inr ⟨true, hm'⟩)
        · obtain ⟨B, N, l, hmE⟩ := w3r_move hm''
          exact (hmk _ _ _ _ _ hmE).elim

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem FutJ.proof_divF (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FutJ M sem E d F v) (hB : BRel sem E d v u) :
    DivF M sem E F u := by
  obtain ⟨e, hr, hFe, hd⟩ := h
  obtain ⟨u₁, hr₁, hB₁⟩ := (resume_merge hW hM).reach hB hr
  exact ⟨u₁, hr₁, by rw [hB₁.q_eq]; exact hFe, (resume_merge hW hM).div hB₁ hd⟩

section GateFut

variable {ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop}
  {g e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_futJ_of_reach (hr : (sys M sem ((E.resume M sem d F).gate ok)).Reach g e)
    (h : FutJ M sem E d F (e.1, e.2.1, e.2.2.1)) : FutJ M sem E d F (g.1, g.2.1, g.2.2.1) := by
  obtain ⟨_, hr', rfl⟩ := (gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem d F) ok).reach
    rfl hr
  obtain ⟨e', h1, h2, h3⟩ := h
  exact ⟨e', (reach_resume_iff.1 hr').trans h1, h2, h3⟩

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_futJ_of_div (hd : (sys M sem ((E.resume M sem d F).gate ok)).Div e)
    (hF : F e.2.2.1.2.2) : FutJ M sem E d F (e.1, e.2.1, e.2.2.1) :=
  ⟨_, Sys.Reach.refl _, hF, Sys3.div_joined_of_apart (div_resume_iff.1
    ((gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem d F) ok).div rfl hd))⟩

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_futJ_of_bot (hb : e.2.2.1.1.AtBot) (hF : F e.2.2.1.2.2) :
    FutJ M sem E d F (e.1, e.2.1, e.2.2.1) :=
  ⟨_, Sys.Reach.refl _, hF, Sys.Div.of_bot (S := (W3r M sem E d).joined) (Or.inr hb)⟩

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_futJ_of_inf (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hi : (sys M sem ((E.resume M sem d F).gate ok)).Inf g) :
    FutJ M sem E d F (g.1, g.2.1, g.2.2.1) := by
  have hnomark : ∀ s s', ¬ (W3r M sem E d).m s true s' := fun s s' hm => by
    obtain ⟨B, N, l, hmE⟩ := w3r_move hm
    exact hmk _ _ _ _ _ hmE
  have hstuck' : ∀ s acc s', F s.2.2.2.2 → ¬ (W3r M sem E d).m s acc s' :=
    fun s acc s' hF hm => by
      obtain ⟨B, N, l, hmE⟩ := w3r_move hm
      exact hstuck _ hF _ _ _ _ _ hmE
  have h1 := inf_resume_iff.1
    ((gate_sim (M := M) (sem := sem) (E₀ := E.resume M sem d F) ok).inf rfl hi)
  obtain ⟨s₁, hr, hFs, hi'⟩ := Sys3.inf_apart_reach hnomark h1
  exact ⟨s₁, hr, hFs,
    Sys3.div_of_inf_apart (w3r_keep (M := M) (sem := sem) (d := d) F) hstuck' hFs hi'⟩

end GateFut

end Stuck

section Stage

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

theorem BdryAt.proof_thr' (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    u'.2.1.pool.val t = some (Tree.dagger c' a, r) := by
  obtain ⟨D', σ', q'⟩ := u'
  obtain ⟨σ₂, g₁, q''⟩ := x
  obtain ⟨c₀, hc₀, hcc⟩ := hB.right.thr hB.thr
  obtain rfl : c₀ = Tree.bind (Tree.ret (Sum.inr a)) (Tree.go c') := hcc
  have hJ := hB.join
  cases hJ with
  | mk hsp _ _ _ _ =>
    rw [Tree.go_inr] at hc₀
    exact hsp.pool.left hc₀

theorem proof_bdry_div_stage (H : LoopHyp M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) (ℓ : ℕ) :
    DivF M sem E F u' ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A)
        (r₂ : Part 𝔸 W Fml) (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₃ ∧ F s₃.2.2 ∧
          BdryAt M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
          DivF M sem E F (D₂, σc₂, qc₂) ∧
          ((∀ m, ℓ ≤ m → ∀ a', Tree.rounds c' m a ≠ Tree.ret (Sum.inr a')) →
            ∃ v₁ v₂, (sys M sem E).Reach u' v₁ ∧ (sys M sem E).step v₁ v₂ ∧
              (sys M sem E).Reach v₂ s₃) := by
  obtain ⟨u₁, hr, hFu₁, hdiv⟩ := hd
  -- the pool of `c`, up to the state in `F`: a run of the first pool with `m` rounds
  obtain ⟨n, hn⟩ := hB.prefix H F false hr
  obtain ⟨m, hnm, hℓm⟩ : ∃ m, n ≤ m ∧ ℓ ≤ m := ⟨max n ℓ, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn m hnm
  have hFx₁ : F x₁.2.2 := by
    have e : x₁.2.2 = u₁.2.2 := hR₁.q_eq
    rw [e]
    exact hFu₁
  have hdJ : (W3r M sem E (Tree.go c)).joined.Div (D₁, τ₁, x₁) :=
    (resume_split H.hW).div hR₁ hdiv
  -- from a state in `F` the gate is open
  have hG := proof_gate_of_ok (M := M) (sem := sem) (E₀ := E.resume M sem (Tree.go c) F)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
    (fun u u' ho h => proof_resume_keep hstuck ho h)
  have hA := gate_agree (M := M) (sem := sem) (E := E) (d := Tree.go c) (d' := Tree.go c')
    (fun _ => rfl) F (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
  -- the first pool with `m` rounds of `c'` goes on as the pool of `c'`, or a result on the right is taken
  have key : FutJ M sem E (Tree.go c') F (D, σ₁.setThr t (Tree.rounds c' m a) r, x) ∨
      ∃ (Dw : Finset 𝔸) (σw : Cfg 𝔸 S W Fml (Y ⊕ A))
        (xw : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (bw : Bool),
        (sys M sem (E.loop M sem c F)).Reach
          (D, σ₁.setThr t (Tree.rounds c' m a) r, (x, false)) (Dw, σw, (xw, bw)) ∧
        (sys M sem ((E.resume M sem (Tree.go c') F).gate
          fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).Reach
          (D, σ₁.setThr t (Tree.rounds c' m a) r, (x, false)) (Dw, σw, (xw, bw)) ∧
        Taken (A := A) (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)
          (Dw, σw, (xw, bw)) ∧
        FutJ M sem E (Tree.go c) F (Dw, σw, xw) := by
    rcases Sys3.div_cases (fun v => F v.2.2.2.2) hdJ with
      ⟨s', hs, hdiv'⟩ | ⟨s', hs, hbot⟩ | hinfB
    · -- the first pool diverges
      obtain ⟨_, hg, hok', b', rfl⟩ := hG.reach ⟨hFx₁, b₁, rfl⟩ (reach_resume_iff.2 hs.reach)
      have hdG := hG.div ⟨hok', b', rfl⟩ (div_resume_iff.2 hdiv')
      obtain ⟨D₂, σ₂, hr₂, hd₂⟩ := (hB.poolLe H hF m false).divAt _ ⟨_, _, hrτ.trans hg, hdG⟩
      rcases hA.reach hr₂ with hV | ⟨⟨Dw, σw, xw, bw⟩, hUw, hVw, hTk, hUe⟩
      · rcases hA.div hd₂ with hVd | ⟨⟨Dw, σw, xw, bw⟩, hUs, hVs, hTk, hUd⟩
        · exact Or.inl (proof_futJ_of_reach hV (proof_futJ_of_div hVd hok'))
        · have henv := sreach_env hUs
          have hx : xw = s'.2.2 := congrArg Prod.fst henv
          refine Or.inr ⟨Dw, σw, xw, bw, hr₂.trans hUs.reach, hV.trans hVs.reach, hTk,
            proof_futJ_of_div hUd ?_⟩
          show F xw.2.2
          rw [hx]
          exact hok'
      · exact Or.inr ⟨Dw, σw, xw, bw, hUw, hVw, hTk, proof_futJ_of_reach hUe (proof_futJ_of_div hd₂ hok')⟩
    · -- a thread that goes on is at `⊥`
      obtain ⟨_, hg, hok', b', rfl⟩ := hG.reach ⟨hFx₁, b₁, rfl⟩ (reach_resume_iff.2 hs.reach)
      obtain ⟨D₂, σ₂, hr₂⟩ := (hB.poolLe H hF m false).covers _ ⟨_, _, hrτ.trans hg⟩
      rcases hA.reach hr₂ with hV | ⟨⟨Dw, σw, xw, bw⟩, hUw, hVw, hTk, hUe⟩
      · exact Or.inl (proof_futJ_of_reach hV (proof_futJ_of_bot hbot hok'))
      · exact Or.inr ⟨Dw, σw, xw, bw, hUw, hVw, hTk, proof_futJ_of_reach hUe (proof_futJ_of_bot hbot hok')⟩
    · -- the threads that go on step for ever
      have hiA := Sys3.inf_apart_of_infB (w3r_keep (M := M) (sem := sem) (d := Tree.go c) F)
        hFx₁ hinfB
      have hiG := hG.inf ⟨hFx₁, b₁, rfl⟩ (inf_resume_iff.2 hiA)
      have hi' := (hB.poolLe H hF m false).infs (Sys.Inf.of_reach hrτ hiG)
      rcases hA.inf hi' with hV | ⟨⟨Dw, σw, xw, bw⟩, hUw, hVw, hTk, hUi⟩
      · exact Or.inl (proof_futJ_of_inf hmk hstuck hV)
      · exact Or.inr ⟨Dw, σw, xw, bw, hUw, hVw, hTk, proof_futJ_of_inf hmk hstuck hUi⟩
  rcases key with hfut | ⟨Dw, σw, xw, bw, hUw, hVw, ⟨hfl, s, a', r', ho⟩, hfut⟩
  · exact Or.inl (hfut.proof_divF H.hW H.hM (hB.right_brel m))
  · right
    have hFw : F xw.2.2 := by
      rcases hfl with hb | hb
      · exact proof_loop_flag hmk hstuck hUw (fun h => by cases h) hb
      · exact hb
    obtain ⟨hst, Dc, σc₀, qc₀, hDDc, hDc, hK₀, hBc, hnext⟩ := hB.next H hF m hUw ho
    rw [hst] at ho
    have hdc : DivF M sem E F (Dw, σc₀, qc₀) :=
      (hfut.proof_divF H.hW H.hM hBc).proof_more H.hW H.hE H.hsem hF hK₀ (hB.base.trans hDDc) hDc
    have hVE : (W3r M sem E (Tree.go c')).joined.Reach
        (D, σ₁.setThr t (Tree.rounds c' m a) r, x) (Dw, σw, xw) := by
      obtain ⟨_, h, rfl⟩ := (gate_sim (M := M) (sem := sem)
        (E₀ := E.resume M sem (Tree.go c') F)
        (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2)).reach rfl hVw
      exact reach_resume_iff.1 h
    by_cases hℓ : ∀ m', ℓ ≤ m' → ∀ a'', Tree.rounds c' m' a ≠ Tree.ret (Sum.inr a'')
    · have hNR : NoRight t (D, σ₁.setThr t (Tree.rounds c' m a) r, x) := by
        refine ⟨hB.id, fun a'' p e => ?_, fun a'' p e => ?_⟩
        · rw [show (σ₁.setThr t (Tree.rounds c' m a) r).pool.val t =
            some (Tree.rounds c' m a, r) from FMap.val_insert_self _ _ _] at e
          exact hℓ m hℓm a'' (congrArg Prod.fst (Option.some.inj e))
        · have hs : t ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some e
          rw [hB.right.out_empty] at hs
          exact absurd hs (Finset.notMem_empty _)
      rcases (resume_merge H.hW H.hM).proof_reach_step (NoRight t)
        (fun u u' h hs hμ => by
          rcases hs with ha | hb
          · exact h.proof_estep ha hμ
          · exact h.proof_emove hb)
        (fun u b u' h hm => h.proof_emove hm) hVE (hB.right_brel m) hNR with
        ⟨v₁, v₂, v', h1, h2, h3, hBw⟩ | ⟨v', -, -, hNRw⟩
      · obtain ⟨ρ'₀, hBd⟩ := hnext v' hBw
        exact ⟨v', Dw, _, xw, a', r', σc₀, qc₀, ρ'₀, h1.trans ((Sys.Reach.step h2).trans h3),
          by rw [hBw.q_eq]; exact hFw, hBd, hdc, fun _ => ⟨v₁, v₂, h1, h2, h3⟩⟩
      · exact (hNRw.2.2 a' r' ho).elim
    · obtain ⟨v', hr', hBw⟩ := (resume_merge H.hW H.hM).reach (hB.right_brel m) hVE
      obtain ⟨ρ'₀, hBd⟩ := hnext v' hBw
      exact ⟨v', Dw, _, xw, a', r', σc₀, qc₀, ρ'₀, hr', by rw [hBw.q_eq]; exact hFw, hBd, hdc,
        fun h => absurd h hℓ⟩

theorem proof_divF_dagger (H : LoopHyp M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) : DivF M sem E F u' := by
  -- the first stage ends in `F`
  rcases proof_bdry_div_stage H hF hmk hstuck hB hd 0 with
    h | ⟨s₀, D₀, σ₁₀, x₀, a₀, r₀, σc₀, qc₀, ρ'₀, hr₀, hFs₀, hB₀, hd₀, -⟩
  · exact h
  refine ⟨s₀, hr₀, hFs₀, ?_⟩
  have hstepF : ∀ {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}, (sys M sem E).step s s' →
      F s.2.2 → F s'.2.2 := fun {s s'} hst hFs => by
    rw [sreach_env (Relation.ReflTransGen.single hst)]
    exact hFs
  -- from then on each stage has a step
  refine ⟨fun s => F s.2.2 ∧ ((sys M sem E).Div s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A) (r₂ : Part 𝔸 W Fml)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).SReach s s₃ ∧ BdryAt M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
        DivF M sem E F (D₂, σc₂, qc₂)),
    ⟨hFs₀, Or.inr ⟨s₀, _, _, _, _, _, _, _, _, Relation.ReflTransGen.refl, hB₀, hd₀⟩⟩, ?_⟩
  have hdiv : ∀ s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q, F s.2.2 → (sys M sem E).Div s →
      (sys M sem E).bot s ∨ ∃ s', (sys M sem E).step s s' ∧ F s'.2.2 ∧
        ((sys M sem E).Div s' ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A) (r₂ : Part 𝔸 W Fml)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).SReach s' s₃ ∧ BdryAt M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
        DivF M sem E F (D₂, σc₂, qc₂)) := fun s hFs hs => by
    rcases hs.unfold with hb | ⟨s', hst, hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨s', hst, hstepF hst hFs, Or.inl hd'⟩
  rintro s ⟨hFs, hs | ⟨s₃, D₂, σ₁₂, x₂, a₂, r₂, σc₂, qc₂, ρ'₂, hsr, hB₂, hd₂⟩⟩
  · exact hdiv s hFs hs
  · rcases Relation.ReflTransGen.cases_head hsr with rfl | ⟨s', hst, hsr'⟩
    · -- the thread is about to start a round
      by_cases hbot : Tree.dagger c' a₂ = ⊥
      · left
        have h := hB₂.proof_thr'
        rw [hbot] at h
        exact ⟨t, r₂, h⟩
      · obtain ⟨ℓ, hℓ⟩ := Tree.rounds_ne_ret_inr hbot
        rcases proof_bdry_div_stage H hF hmk hstuck hB₂ hd₂ ℓ with
          hdv | ⟨s₃', D₃, σ₁₃, x₃, a₃, r₃, σc₃, qc₃, ρ'₃, -, -, hB₃, hd₃, hprog⟩
        · exact hdiv s hFs (hdv.proof_div hstuck hFs)
        · obtain ⟨v₁, v₂, h1, h2, h3⟩ := hprog hℓ
          obtain ⟨hs1, hFv₁⟩ := proof_sreach_of_stuck hstuck h1 hFs
          have hFv₂ : F v₂.2.2 := hstepF h2 hFv₁
          obtain ⟨hs3, -⟩ := proof_sreach_of_stuck hstuck h3 hFv₂
          rcases Relation.ReflTransGen.cases_head hs1 with rfl | ⟨s', hst, hrest⟩
          · exact Or.inr ⟨v₂, h2, hFv₂, Or.inr ⟨s₃', _, _, _, _, _, _, _, _, hs3, hB₃, hd₃⟩⟩
          · exact Or.inr ⟨s', hst, hstepF hst hFs,
              Or.inr ⟨s₃', _, _, _, _, _, _, _, _, (hrest.tail h2).trans hs3, hB₃, hd₃⟩⟩
    · exact Or.inr ⟨s', hst, hstepF hst hFs,
        Or.inr ⟨s₃, _, _, _, _, _, _, _, _, hsr', hB₂, hd₂⟩⟩

theorem proof_divAt_dagger (H : LoopHyp M sem J sd c c') {p : Part 𝔸 W Fml} {q : E.Q}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q q' := by
  obtain ⟨D', σ', hr, hd'⟩ := hd
  -- beside `E`, which may halt at `q'`, renamed
  let Hh : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ q₁ = π • q'
  have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q₁, Hh q₁ → Hh (π • q₁) := by
    rintro π hπ _ ⟨ρ, hρ, rfl⟩
    exact ⟨π * ρ, fun a ha => by
      rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
  have hHq' : Hh q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
  obtain ⟨b, hb, hr₀⟩ := halt_reach (H := Hh) hr hHq'
  have hd₀ : (sys M sem (E.halt Hh)).Div (D', σ', (q', true)) := halt_div true hd'
  have HD : LoopHyp M sem J D c c' := H.mono hsd
  have hKh : Start (E.halt Hh) D T t p o (q, b) :=
    ⟨hK.env.halt hH, hK.id, hK.tbl, hK.part, hK.tok,
      fun π hπ => Prod.ext (hK.state π hπ) rfl⟩
  obtain ⟨σ₁, x, ρ', hB⟩ := BdryAt.start (E := E.halt Hh) (q := (q, b)) HD
    (Finset.Subset.refl D) ha hm hKh hF
  obtain ⟨⟨D'', σ'', q₁, b₁⟩, hr', ⟨hb₁, π, hπ, hq₁⟩, hd''⟩ :=
    proof_divF_dagger (E := E.halt Hh) HD (F := fun x => x.2 = true ∧ Hh x.1)
      (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩)
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hB ⟨_, hr₀, ⟨rfl, hHq'⟩, hd₀⟩
  have hq₁' : q₁ = π • q' := hq₁
  subst hq₁'
  obtain ⟨_, hr'', rfl⟩ := (halt_sim Hh).reach
    (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
  have hs' : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' a) p :=
    Machine.SafeD.dagger H.hcs' H.hc' hsd ha hm
  exact DivAt.rename H.hE H.hsem (hK.known hs'.supports) hπ
    ⟨D'', σ'', hr'', (halt_sim Hh).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd''⟩

end Stage

section Congruence

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

theorem Le.proof_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have H : LoopHyp M sem J sd c c' := ⟨hW, hM, hE, hI, hsem, hJ, hcs, hcs', hc, hc', hle⟩
  have hfin := showsFin_dagger hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm
  refine ⟨Machine.SafeD.dagger hcs hc hsd ha hm, Machine.SafeD.dagger hcs' hc' hsd ha hm,
    ⟨hfin.ends, hfin.covers, ?_, ?_⟩⟩
  · intro E _ D₁ q t T o hD hK _ hF q' hd
    exact proof_divAt_dagger H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD)) (hJ D D₁ hD hm) hK
      hF q' hd
  · intro E _ D₁ q t T o hD hK _ hF hi
    exact infs_dagger H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD)) (hJ D D₁ hD hm) hK
      hF hi

theorem Equiv.proof_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Equiv M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Equiv M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  ⟨Le.proof_dagger hW hM hE hI hsem hJ hcs hcs' hc hc'
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    Le.proof_dagger hW hM hE hI hsem hJ hcs' hcs hc' hc
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Congruence

end Pool

end SSA
