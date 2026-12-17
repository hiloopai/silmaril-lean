module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruSeq.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool
open SSA.Vb0560279.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem one_idle {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {o : Option Fml} :
    (((Cfg.one T t c p o).dropThr t).dropTok t).withTbl Tbl.nil = (Cfg.idle : Cfg 𝔸 S W Fml X) := by
  have h1 : (FMap.single t (c, p)).erase t = FMap.empty := FMap.ext_val (funext fun a => by
    by_cases ha : a = t
    · subst ha
      simp
    · simp [ha])
  have h2 : (tokOne t o).erase t = FMap.empty := FMap.ext_val (funext fun a => by
    by_cases ha : a = t
    · subst ha
      simp
    · cases o <;> simp [tokOne, ha])
  simp [Cfg.one, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Cfg.idle, h1, h2]

theorem idle_prod_self (g : Part 𝔸 W Fml) :
    BigJoin ((Cfg.idle : Cfg 𝔸 S W Fml X).part g) (Cfg.idle : Cfg 𝔸 S W Fml X).slots g := by
  have hs : (Cfg.idle : Cfg 𝔸 S W Fml X).slots = insert Slot.rest {Slot.env} := by
    simp [Cfg.slots, Cfg.idle, Tbl.nil]
  rw [hs]
  exact BigJoin.insert (by simp) (BigJoin.singleton _ _) (join_comm (join_emp g))

theorem idle_prod {g g₁ : Part 𝔸 W Fml}
    (h : BigJoin ((Cfg.idle : Cfg 𝔸 S W Fml X).part g) (Cfg.idle : Cfg 𝔸 S W Fml X).slots g₁) :
    g₁ = g :=
  h.func (idle_prod_self g)

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

theorem Cfg.smul_idle (π : FinPerm 𝔸) : π • (Cfg.idle : Cfg 𝔸 S W Fml X) = Cfg.idle := by
  show (⟨π • Tbl.nil, π • FMap.empty, π • FMap.empty, π • FMap.empty, π • emp⟩ :
    Cfg 𝔸 S W Fml X) = _
  simp only [Tbl.smul_nil, FMap.smul_empty, NomSepAlg.smul_emp]
  rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem sreach_part_aux {E₁ E₂ : SSA.Pool.Env 𝔸 W Fml X} {q₁ : E₁.Q} {q₂ : E₂.Q}
    (hq : E₂.part q₂ = E₁.part q₁) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₁.Q}
    (h : (sys M sem E₁).SReach u u') (hu : u.2.2 = q₁) :
    u'.2.2 = q₁ ∧ (sys M sem E₂).SReach (u.1, u.2.1, q₂) (u'.1, u'.2.1, q₂) := by
  induction h with
  | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hs ih =>
    obtain ⟨hb, ih⟩ := ih
    have hs' : EStep M sem E₁.part b c := hs
    cases hs' with
    | @mk D σ σ' q s B N z hF hst hd =>
      have hq' : q = q₁ := hb
      subst hq'
      rw [← hq] at hF hst
      exact ⟨rfl, ih.tail (EStep.mk (part := E₂.part) hF hst hd)⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem sreach_part {E₁ E₂ : SSA.Pool.Env 𝔸 W Fml X} {q₁ : E₁.Q} {q₂ : E₂.Q}
    (hq : E₂.part q₂ = E₁.part q₁) {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}
    (h : (sys M sem E₁).SReach (D, σ, q₁) (D', σ', q₁)) :
    (sys M sem E₂).SReach (D, σ, q₂) (D', σ', q₂) :=
  (sreach_part_aux hq h rfl).2

section Start

variable {E : SSA.Pool.Env 𝔸 W Fml X} {d : Z → Tree (thrSigF 𝔸 Fml S).R X} {D : Finset 𝔸}
  {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Z] in
theorem seq_start_idle {c : Tree (thrSigF 𝔸 Fml S).R Z} (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    (∀ I : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop, I (D, Cfg.one T t (Tree.bind c d) p o, q) →
        FRelOf sem E I d (D, Cfg.one T t (Tree.bind c d) p o, q)
          (D, Cfg.one T t c p o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q))) ∧
      ∀ c' : Tree (thrSigF 𝔸 Fml S).R Z,
        BRel sem E d (D, Cfg.one T t c' p o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q))
          (D, Cfg.one T t (Tree.bind c' d) p o, q) := by
  obtain ⟨g₁, hside, -, hFR, hBR⟩ := seq_start_via_sound (D := D) (d := d) (c := c) htD hF
  rw [one_idle] at hside hFR hBR
  obtain rfl := idle_prod hside
  exact ⟨hFR, hBR⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Z] in
theorem brel_done {z : Z} {r : Part 𝔸 W Fml} {D₂ Dv : Finset 𝔸} (htD : t ∈ D₂) (hDv : Dv ⊆ D₂)
    (hF : Fits sem (Cfg.one T t (d z) r o) (E.part q)) :
    BRel sem E d (D₂, Cfg.done T t z r o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q))
      (Dv, Cfg.one T t (d z) r o, q) := by
  have hF' : Fits sem (Cfg.one T t (Tree.bind (Tree.ret z) d) r o) (E.part q) := by
    rwa [Tree.ret_bind]
  obtain ⟨ρ₁, hP, hJ, -, -, -, -⟩ :=
    (seq_start_idle (D := D₂) (d := d) (c := Tree.ret z) htD hF').1 (fun _ => True) trivial
  obtain rfl : ρ₁ = Cfg.one T t (Tree.bind (Tree.ret z) d) r o := PRel.cont_func prel_one_bind hP
  rw [Tree.ret_bind] at hP hJ
  have hU : Unret (insert t ∅) (Cfg.done T t z r o)
      (Cfg.one T t (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) r o) :=
    (Unret.refl (Cfg.one T t (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) r o)).ret
      (FMap.val_single_self _ _) (Finset.notMem_empty _) rfl
  refine ⟨_, _, hU, hP, ?_, ?_⟩
  · cases hJ with
    | mk hsp hside hfit hsub hids => exact JRel.mk hsp hside hfit hDv hids
  · intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · rw [show (Cfg.done T t z r o : Cfg 𝔸 S W Fml Z).pool.dom = ∅ from one_done_pool] at h
      exact absurd h (Finset.notMem_empty _)
    · have h' : a ∈ insert t (∅ : Finset 𝔸) := h
      rw [Finset.mem_insert] at h'
      rcases h' with rfl | h'
      · exact htD
      · exact absurd h' (Finset.notMem_empty _)

end Start

section Transfer

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R X}
  {G : Finset 𝔸}
  {v₁ v₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
  {u₁ u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem ShLe.seq_covers (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : ShLeB387 M sem (E.resume M sem d fun _ => False) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁) (hB : BRel sem E d v₂ u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u₁ u') :
    ∃ (u₂' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (π : FinPerm 𝔸),
      (sys M sem E).Reach u₂ u₂' ∧ (∀ a ∈ G, π a = a) ∧ π • u₂'.2.2 = u'.2.2 := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resume_split_sound hW).reach hR hr
  obtain ⟨w, hr₂, ⟨π, hπ, hw⟩, -⟩ := hle.fin
    (fun y : Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) => y.2.2.2 = u'.2.2) false
    ⟨fun _ _ h => Or.inr fun _ => h, fun e => nomatch e⟩
    ⟨(D₁, σ₁₁, x'), reach_resume_iff.2 hr₁, hF'.q_eq, fun e => nomatch e⟩
  obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
  refine ⟨u₂', π, hr₃, hπ, ?_⟩
  rw [hB₃.q_eq]
  exact hw

theorem ShLe.seq_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hNF : (E.resume M sem d fun _ => False).Named G) (hN : E.Named G)
    (hle : ShLeB387 M sem (E.resume M sem d fun _ => False) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁)
    (hB : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → BRel sem E d (stSmul π v₂) (stSmul π u₂))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach u₁ (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ (u₂' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (π : FinPerm 𝔸),
      (sys M sem E).Reach u₂ u₂' ∧ (∀ a ∈ G, π a = a) ∧ π • u₂'.2 = (σ', q') := by
  obtain ⟨⟨D₁, σ₁₁, x'⟩, hr₁, hF'⟩ := (resume_split_sound hW).reach hR hr
  obtain ⟨he₁, hinv⟩ := hF'.end_inv he
  obtain ⟨⟨Dw, σw, xw⟩, hr₂, ⟨π, hπ, hw⟩, -⟩ := hle.fin (fun y => y = (σ₁₁, x')) false
    ⟨fun σ₁ q₁ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact he₁), fun e => nomatch e⟩
    ⟨(D₁, σ₁₁, x'), reach_resume_iff.2 hr₁, rfl, fun e => nomatch e⟩
  obtain ⟨_, hr₂', rfl⟩ := (sys_smul hE hsem hNF hπ).reach (R := fun u v => v = stSmul π u) rfl hr₂
  have e : stSmul π (Dw, σw, xw) = (Dw.map π.toEmbedding, σ₁₁, x') :=
    congrArg (Prod.mk (Dw.map π.toEmbedding)) hw
  rw [e] at hr₂'
  obtain ⟨u₂'', hr₃, hB₃⟩ := (resume_merge hW hM).reach (hB π hπ) (reach_resume_iff.1 hr₂')
  have h2 := hinv _ _ hB₃
  have hπi : ∀ a ∈ G, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  obtain ⟨_, hr₄, rfl⟩ := (sys_smul hE hsem hN hπi).reach (R := fun u v => v = stSmul π⁻¹ u) rfl hr₃
  have e₂ : stSmul π⁻¹ (stSmul π u₂) = u₂ := by
    obtain ⟨Du, σu, qu⟩ := u₂
    show ((Du.map π.toEmbedding).map π⁻¹.toEmbedding, π⁻¹ • π • σu, π⁻¹ • π • qu) = _
    rw [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul]
  rw [e₂] at hr₄
  refine ⟨_, π, hr₄, hπ, ?_⟩
  show (π • π⁻¹ • u₂''.2.1, π • π⁻¹ • u₂''.2.2) = _
  rw [smul_inv_smul, smul_inv_smul]
  exact h2

theorem ShLe.seq_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : ShLeB387 M sem (E.resume M sem d fun _ => False) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁) (hB : BRel sem E d v₂ u₂)
    (hi : (sys M sem E).Inf u₁) : (sys M sem E).Inf u₂ := by
  have h₁ : (W3r M sem E d).joined.Inf v₁ := (resume_split_sound hW).inf hR hi
  have h₂ : (sys M sem (E.resume M sem d fun _ => False)).Inf v₁ :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 h₁)
  have h₃ := inf_resume_iff.1 (hle.inf h₂)
  exact (resume_merge hW hM).inf hB (Sys3.inf_apart_false_iff.1 h₃)

theorem ShLe.seq_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F (π • q) → F q)
    (hle : ShLeB387 M sem (E.resume M sem d F) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁) (hB : BRel sem E d v₂ u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u₁ u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' := by
  obtain ⟨v', hr₁, hF'⟩ := (resume_split_sound hW).reach hR hr
  have hd₁ : (W3r M sem E d).joined.Div v' := (resume_split_sound hW).div hF' hd
  have hFv' : F v'.2.2.2.2 := by
    rw [hF'.q_eq]
    exact hFu
  have hkeep := w3r_keep (M := M) (sem := sem) (d := d) F
  have hkeepS : ∀ s s', (W3r M sem E d).joined.SReach s s' → F s.2.2.2.2 → F s'.2.2.2.2 := by
    intro s s' hs hF
    induction hs with
    | refl => exact hF
    | tail _ ht ih => exact hkeep _ _ ih ht
  have hnomark : ∀ s s', ¬ (W3r M sem E d).m s true s' := fun s s' hm => by
    obtain ⟨B, N, l, hmE⟩ := w3r_move hm
    exact hmk _ _ _ _ _ hmE
  have hstuck' : ∀ s acc s', F s.2.2.2.2 → ¬ (W3r M sem E d).m s acc s' :=
    fun s acc s' hF hm => by
      obtain ⟨B, N, l, hmE⟩ := w3r_move hm
      exact hstuck _ hF _ _ _ _ _ hmE

  have hfin : ∀ (b : Bool) (s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z ×
      (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)) (A : Prop), (W3r M sem E d).joined.Reach v₁ s' →
      F s'.2.2.2.2 → (b = true → (sys M sem (E.resume M sem d F)).Div s') →
      (A → s'.2.2.1.AtBot) →
      ∃ w, (sys M sem (E.resume M sem d F)).Reach v₂ w ∧ F w.2.2.2.2 ∧
        (b = true → (sys M sem (E.resume M sem d F)).Div w) ∧ (A → w.2.2.1.AtBot) := by
    intro b s' A hs hFs hdiv hbot
    obtain ⟨w, hr₂, ⟨π, hπ, hw, hwb⟩, hd₂⟩ := hle.fin
      (fun y : Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) =>
        F y.2.2.2 ∧ (A → y.2.1.AtBot)) b
      ⟨fun _ _ h => Or.inr fun _ => h, fun _ _ _ _ h => h⟩
      ⟨s', reach_resume_iff.2 hs, ⟨hFs, hbot⟩, hdiv⟩
    refine ⟨w, hr₂, hFπ π hπ _ hw, hd₂, fun hA => ?_⟩
    obtain ⟨t, p, ht⟩ := hwb hA
    have ht' : (π • w.2.2.1).pool.val t = some (⊥, p) := ht
    have h1 := FMap.smul_val_of_some π⁻¹ ht'
    rw [Cfg.smul_pool, inv_smul_smul] at h1
    exact ⟨π⁻¹ t, π⁻¹ • p, h1.trans (congrArg (fun c => some (c, π⁻¹ • p)) (Tree.smul_bot π⁻¹))⟩
  rcases Sys3.div_cases (fun v => F v.2.2.2.2) hd₁ with ⟨s', hs, hdiv⟩ | ⟨s', hs, hbot⟩ | hinf
  ·
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨w, hr₂, hFw, hd₂, -⟩ := hfin true s' False (hr₁.trans hs.reach) hFs
      (fun _ => div_resume_iff.2 hdiv) False.elim
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃
      (Sys3.div_joined_of_apart (div_resume_iff.1 (hd₂ rfl)))⟩
    rw [hB₃.q_eq]
    exact hFw
  ·
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨w, hr₂, hFw, -, hwb⟩ := hfin false s' True (hr₁.trans hs.reach) hFs
      (fun e => nomatch e) fun _ => hbot
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB (reach_resume_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃
      (Sys.Div.of_bot (S := (W3r M sem E d).joined) (Or.inr (hwb trivial)))⟩
    rw [hB₃.q_eq]
    exact hFw
  ·
    have hi : ((W3r M sem E d).apart fun v => F v.2.2.2.2).Inf v' :=
      Sys3.inf_apart_of_infB hkeep hFv' hinf
    have hi₀ : (sys M sem (E.resume M sem d F)).Inf v₁ :=
      inf_resume_iff.2 (Sys.Inf.of_reach (Sys3.reach_apart_iff.2 hr₁) hi)
    have hi₂ := inf_resume_iff.1 (hle.inf hi₀)
    obtain ⟨s₁, hr₂, hFs₁, hi₃⟩ := Sys3.inf_apart_reach hnomark hi₂
    have hd₃ : (W3r M sem E d).joined.Div s₁ := Sys3.div_of_inf_apart hkeep hstuck' hFs₁ hi₃
    obtain ⟨u₂', hr₃, hB₃⟩ := (resume_merge hW hM).reach hB hr₂
    refine ⟨u₂', hr₃, ?_, (resume_merge hW hM).div hB₃ hd₃⟩
    rw [hB₃.q_eq]
    exact hFs₁

end Transfer

section Core

variable {D sd : Finset 𝔸} {u : Tree (thrSigF 𝔸 Fml S).R Z}
  {κ : Z → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {E : SSA.Pool.Env 𝔸 W Fml X}
  [MulAction (FinPerm 𝔸) E.Q] {D₁ D₂ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
  {o : Option Fml} {z₁ : Z} {r₁ : Part 𝔸 W Fml}

theorem Start.resume_idle (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D₁) {F : E.Q → Prop}
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q, F q → F (π • q))
    (hK : Start E D₁ T t p o q) :
    Start (E.resume M sem κ F) D₁ T t p o ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q) :=
  Start.resume hW hM hE hI hsem hκ hsd hFπ hK (fun π _ => Cfg.smul_idle π) (idle_prod_self _)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] in
theorem sreach_bind_of_end
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q)) :
    ∃ Dm : Finset 𝔸, Dm ⊆ D₂ ∧
      (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind u κ) p o, q)
        (Dm, Cfg.one T t (κ z₁) r₁ o, q) := by
  obtain ⟨Dv', τ', τ₀', hDv, hU, hR, hsr, -⟩ := follow_reach (E := E) (d := κ) (q := q)
    (Dv := D₁) SSA.Pool.Env.quiet_no_move hend.reach rfl (Finset.Subset.refl D₁) (Unret.refl _)
    prel_one_bind
  obtain rfl := done_cont hU hR
  exact ⟨Dv', hDv, hsr⟩

theorem brel_done_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D₁) (hK : Start E D₁ T t p o q)
    {Dv : Finset 𝔸} (hD₁₂ : D₁ ⊆ D₂) (hDv : Dv ⊆ D₂)
    (hF : Fits sem (Cfg.one T t (κ z₁) r₁ o) (E.part q)) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ D₁, π a = a) :
    BRel sem E κ
      (stSmul π (D₂, Cfg.done T t z₁ r₁ o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q)))
      (stSmul π (Dv, Cfg.one T t (κ z₁) r₁ o, q)) := by
  have hπ' : ∀ a ∈ (↑D₁ : Set 𝔸), π a = a := fun a ha => hπ a (Finset.mem_coe.1 ha)
  have ho : π • o = o := by
    cases o with
    | none => rfl
    | some Q => exact congrArg some (supports_iff_supp.2 (hK.tok Q rfl) π hπ')
  have hq : π • q = q := hK.state π hπ'
  have hT : π • T = T := hK.tbl π hπ'
  have ht : π t = t := hπ t hK.id
  have hpart : π • E.part q = E.part q := by rw [← hK.env.part π hπ, hq]
  have e₁ : π • (Cfg.done T t z₁ r₁ o : Cfg 𝔸 S W Fml Z) = Cfg.done T t (π • z₁) (π • r₁) o := by
    unfold Cfg.done
    rw [Cfg.smul_putOut, Cfg.smul_dropThr, Cfg.smul_one, Tree.smul_ret, hT, ht, ho]
  have e₂ : π • (Cfg.one T t (κ z₁) r₁ o : Cfg 𝔸 S W Fml X) =
      Cfg.one T t (κ (π • z₁)) (π • r₁) o := by
    rw [Cfg.smul_one, hT, ht, ho, hκ π (fun a ha => hπ a (hsd (Finset.mem_coe.1 ha))) z₁]
  show BRel sem E κ (D₂.map π.toEmbedding, π • (Cfg.done T t z₁ r₁ o : Cfg 𝔸 S W Fml Z),
      (π • (Cfg.idle : Cfg 𝔸 S W Fml X), π • E.part q, π • q))
    (Dv.map π.toEmbedding, π • (Cfg.one T t (κ z₁) r₁ o : Cfg 𝔸 S W Fml X), π • q)
  rw [e₁, e₂, Cfg.smul_idle, hpart, hq]
  refine brel_done ?_ (Finset.map_subset_map.2 hDv) ?_
  · rw [FinPerm.mem_map, FinPerm.inv_apply_of_fixes ht]
    exact hD₁₂ hK.id
  · have h := hF.smul hsem π
    rwa [e₂, hpart] at h

theorem DetThru.bind_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D) (hdu : DetThru M sem D u p) (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hends : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t (Tree.bind u κ) p o) q σ' q') :
    ∃ (D₂ : Finset 𝔸) (z₁ : Z) (r₁ : Part 𝔸 W Fml),
      (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
        (D₂, Cfg.done T t z₁ r₁ o, E.part q) := by
  obtain ⟨σ', q', he, D', hr⟩ := hends
  obtain ⟨hFR, -⟩ := seq_start_idle (D := D₁) (d := κ) (c := u) hK.id hF
  obtain ⟨⟨D₁₁, σ₁₁, x'⟩, hr₁, hF'⟩ :=
    (resume_split_sound hW).reach (hFR (Sound M sem E) hG) hr
  obtain ⟨he₁, -⟩ := hF'.end_inv he
  have hFu : Fits sem (Cfg.one T t u p o) (E.part q) := by
    obtain ⟨z, hz⟩ := hF
    exact ⟨z, fitsAt_one_cast hz⟩
  obtain ⟨D₂, z₁, r₁, hsr⟩ := (hdu (E.resume M sem κ fun _ => False) D₁ _ t T o hD
    (Start.resume_idle hW hM hE hI hsem hκ (hsd.trans hD) (fun _ _ _ h => h) hK) hFu).1
    ⟨σ₁₁, x', he₁, D₁₁, reach_resume_iff.2 hr₁⟩
  exact ⟨D₂, z₁, r₁, sreach_part (E₁ := E.resume M sem κ fun _ => False)
    (q₁ := (Cfg.idle, E.part q, q)) (E₂ := SSA.Pool.Env.quiet 𝔸 W Fml Z) (q₂ := E.part q) rfl hsr⟩

theorem DetThru.bind_shLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D) (hdu : DetThru M sem D u p) (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q)) :
    Fits sem (Cfg.one T t (κ z₁) r₁ o) (E.part q) ∧
      ShLeB387 M sem E D₁ (D₁, Cfg.one T t (Tree.bind u κ) p o, q)
        (D₂, Cfg.one T t (κ z₁) r₁ o, q) := by
  have hD₁₂ : D₁ ⊆ D₂ := names_of_reach hend.reach
  obtain ⟨Dm, hDm, hsr⟩ := sreach_bind_of_end (E := E) (κ := κ) hend
  have hFκ : Fits sem (Cfg.one T t (κ z₁) r₁ o) (E.part q) := fits_reach hsr.reach hF
  refine ⟨hFκ, ?_⟩

  have hle : ∀ (E' : SSA.Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E'.Q] (q' : E'.Q) (F : E'.Q → Prop),
      (∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q, F q → F (π • q)) → Start E' D₁ T t p o q' →
      E'.part q' = E.part q →
      ShLeB387 M sem (E'.resume M sem κ F) D₁
        (D₁, Cfg.one T t u p o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E'.part q', q'))
        (D₂, Cfg.done T t z₁ r₁ o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E'.part q', q')) := by
    intro E' _ q' F hFπ hK' hq'
    have hFu : Fits sem (Cfg.one T t u p o) (E'.part q') := by
      rw [hq']
      obtain ⟨z, hz⟩ := hF
      exact ⟨z, fitsAt_one_cast hz⟩
    exact (hdu (E'.resume M sem κ F) D₁ _ t T o hD
      (Start.resume_idle hW hM hE hI hsem hκ (hsd.trans hD) hFπ hK') hFu).2 D₂ z₁ r₁
      (sreach_part (E₁ := SSA.Pool.Env.quiet 𝔸 W Fml Z) (q₁ := E.part q) (E₂ := E'.resume M sem κ F)
        (q₂ := (Cfg.idle, E'.part q', q')) hq' hend)
  obtain ⟨hFR, -⟩ := seq_start_idle (D := D₁) (d := κ) (c := u) hK.id hF
  have hR := hFR (Sound M sem E) hG
  have hB : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → BRel sem E κ
      (stSmul π (D₂, Cfg.done T t z₁ r₁ o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q)))
      (stSmul π (D₂, Cfg.one T t (κ z₁) r₁ o, q)) := fun π hπ =>
    brel_done_smul hsem hκ (hsd.trans hD) hK hD₁₂ (Finset.Subset.refl _) hFκ hπ
  have hB₁ : BRel sem E κ (D₂, Cfg.done T t z₁ r₁ o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q))
      (D₂, Cfg.one T t (κ z₁) r₁ o, q) :=
    brel_done (hD₁₂ hK.id) (Finset.Subset.refl _) hFκ
  have hle₀ := hle E q (fun _ => False) (fun _ _ _ h => h) hK rfl
  refine ⟨fun Φ b hΦ hf => ?_, fun hi => ShLe.seq_infs hW hM hle₀ hR hB₁ hi⟩
  cases b with
  | false =>
    obtain ⟨⟨D', σ', q'⟩, hr, hw, -⟩ := hf
    rcases hΦ.1 σ' q' hw with he | hall
    · obtain ⟨u₂', π, hr', hπ, e⟩ := ShLe.seq_ends hW hM hE hsem
        (hK.env.resume hW hM hE hI hsem hκ (hsd.trans hD) fun _ _ _ h => h) hK.env hle₀ hR hB hr he
      exact ⟨u₂', hr', ⟨π, hπ, by rw [e]; exact hw⟩, fun e => nomatch e⟩
    · obtain ⟨u₂', π, hr', hπ, e⟩ := ShLe.seq_covers hW hM hle₀ hR hB₁ hr
      refine ⟨u₂', hr', ⟨π, hπ, ?_⟩, fun e => nomatch e⟩
      show Φ (π • u₂'.2.1, π • u₂'.2.2)
      rw [e]
      exact hall _
  | true =>
    obtain ⟨⟨D', σ', q'⟩, hr, hw, hd⟩ := hf

    let H : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ q₁ = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q₁, H q₁ → H (π • q₁) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by
        rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hHq' : H q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
    obtain ⟨b, hb, hr₀⟩ := halt_reach (H := H) hr hHq'
    have hd₀ : (sys M sem (E.halt H)).Div (D', σ', (q', true)) := halt_div true (hd rfl)
    have hqb : Supports (X := (E.halt H).Q) (↑D₁ : Set 𝔸) (q, b) := fun π hπ =>
      Prod.ext (hK.state π hπ) rfl
    have hKh : Start (E.halt H) D₁ T t p o (q, b) :=
      ⟨hK.env.halt hH, hK.id, hK.tbl, hK.part, hK.tok, hqb⟩
    obtain ⟨hFRh, -⟩ :=
      seq_start_idle (D := D₁) (E := E.halt H) (q := (q, b)) (d := κ) (c := u) hK.id hF
    obtain ⟨⟨D'', σ'', q''⟩, hr', hF', hd''⟩ := ShLe.seq_div (E := E.halt H) hW hM
      (fun x => x.2 = true ∧ H x.1)
      (fun π hπ x hx => ⟨hx.1, by
        have h := hH π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)) _ hx.2
        rwa [show (π • x).1 = π • x.1 from rfl, inv_smul_smul] at h⟩)
      (hle (E.halt H) (q, b) _ (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩) hKh rfl)
      (hFRh (Sound M sem (E.halt H)) (hG.halt b))
      (brel_done (E := E.halt H) (q := (q, b)) (hD₁₂ hK.id) (Finset.Subset.refl _) hFκ)
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hr₀ ⟨rfl, hHq'⟩ hd₀
    obtain ⟨q₁, b₁⟩ := q''
    obtain ⟨rfl, π, hπ, rfl⟩ : b₁ = true ∧ H q₁ := hF'
    obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach
      (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
    refine ⟨_, hr'', ⟨π⁻¹, fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha), ?_⟩, fun _ =>
      (halt_sim H).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd''⟩
    show Φ (π⁻¹ • σ'', π⁻¹ • π • q')
    rw [inv_smul_smul]
    exact hΦ.2 rfl σ' _ q' hw

end Core

section Bind

variable {D sd : Finset 𝔸} {u : Tree (thrSigF 𝔸 Fml S).R Z}
  {κ : Z → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {E : SSA.Pool.Env 𝔸 W Fml X}
  [MulAction (FinPerm 𝔸) E.Q] {D₁ D₂ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
  {o : Option Fml} {z₁ : Z} {r₁ : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem sreach_fewer {D₀ D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} (hD : D₀ ⊆ D)
    (h : (sys M sem E).SReach (D, σ, q) (D', σ', q')) :
    ∃ D₀', D₀' ⊆ D' ∧ (sys M sem E).SReach (D₀, σ, q) (D₀', σ', q') := by
  have key : ∀ u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q, (sys M sem E).SReach (D, σ, q) u' →
      ∃ v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q, (sys M sem E).SReach (D₀, σ, q) v' ∧
        v'.1 ⊆ u'.1 ∧ v'.2 = u'.2 := by
    intro u' h
    induction h with
    | refl => exact ⟨_, Relation.ReflTransGen.refl, hD, rfl⟩
    | tail _ hs ih =>
      obtain ⟨v, hv, hR⟩ := ih
      obtain ⟨v', hs', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step _ _ _ hR hs
      exact ⟨v', hv.tail hs', hR'⟩
  obtain ⟨⟨D₀', τ⟩, hv, hsub, rfl⟩ := key _ h
  exact ⟨D₀', hsub, hv⟩

theorem ValidRuns.done_start {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} (hW : NomSepAlg.W1 𝔸 W)
    (hu : ValidRuns M sem Mid (fun _ => ∅) D u p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t u p o) (E.part q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q)) :
    D₁ ⊆ D₂ ∧ Supports (↑D₂ : Set 𝔸) z₁ ∧ Start E D₂ T t r₁ o q ∧ (z₁, r₁) ∈ Mid D₂ := by
  have hD₁₂ : D₁ ⊆ D₂ := names_of_reach hend.reach
  have hc₁₂ : (↑D₁ : Set 𝔸) ⊆ ↑D₂ := Finset.coe_subset.2 hD₁₂
  have hKq : Start (SSA.Pool.Env.quiet 𝔸 W Fml Z) D₁ T t p o (E.part q) :=
    ⟨SSA.Pool.Env.quiet_named D₁, hK.id, hK.tbl, hK.part, hK.tok,
      supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)⟩
  have hKn := Known.reach hW hend.reach (hKq.known (hu.sup.mono (Finset.coe_subset.2 hD)))
  have hout : (Cfg.done T t z₁ r₁ o : Cfg 𝔸 S W Fml Z).out.val t = some (z₁, r₁) := one_done_out
  obtain ⟨-, hz₁, hr₁⟩ := Cfg.supports_out hKn.pool hout
  have hok := hu.runs _ D₁ _ t T o hD hKq (stopOk_empty o) hF _ _ _ hend.reach
  exact ⟨hD₁₂, supports_iff_supp.2 hz₁, ⟨hK.env.mono hD₁₂, hD₁₂ hK.id, hK.tbl.mono hc₁₂, hr₁,
    fun Q hQ => (hK.tok Q hQ).trans hD₁₂, hK.state.mono hc₁₂⟩, (hok.out t z₁ r₁ hout).2⟩

theorem DetThru.bind_sreach_done (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {κ' : Z → Tree (thrSigF 𝔸 Fml S).R X} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hdu : DetThru M sem D u p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q))
    (hnext : (∃ σ' q', Ends M sem E D₂ (Cfg.one T t (κ z₁) r₁ o) q σ' q') →
      ∃ (D₃ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
        (sys M sem E).SReach (D₂, Cfg.one T t (κ' z₁) r₁ o, q) (D₃, Cfg.done T t y r o, q))
    (hends : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t (Tree.bind u κ) p o) q σ' q') :
    ∃ (D₃ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
      (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind u κ') p o, q)
        (D₃, Cfg.done T t y r o, q) := by
  obtain ⟨-, hle⟩ := DetThru.bind_shLe hW hM hE hI hsem hκ hsd hdu hD hK hF hG hend
  obtain ⟨σ', q', he, D', hr⟩ := hends

  obtain ⟨⟨Dw, σw, qw⟩, hrw, ⟨π, hπ, e⟩, -⟩ := hle.fin (fun x => x = (σ', q')) false
    ⟨fun σ₁ q₁ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact he), fun e => nomatch e⟩
    ⟨(D', σ', q'), hr, rfl, fun e => nomatch e⟩
  have hew : σw.pool.dom = ∅ := by
    have h1 : (π • σw).pool.dom = ∅ := by
      rw [show π • σw = σ' from (Prod.mk.inj e).1]
      exact he
    rw [Cfg.smul_pool, FMap.smul_dom] at h1
    exact Finset.map_eq_empty.1 h1
  obtain ⟨D₃, y, r, hsr₂⟩ := hnext ⟨σw, qw, hew, Dw, hrw⟩
  obtain ⟨Dm, hDm, hsr₁⟩ := sreach_bind_of_end (E := E) (κ := κ') hend
  obtain ⟨D₃', -, hsr₃⟩ := sreach_fewer hDm hsr₂
  exact ⟨D₃', y, r, hsr₁.trans hsr₃⟩

theorem DetThru.bind_shLe_done (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {κ' : Z → Tree (thrSigF 𝔸 Fml S).R X} (hκ : FunSupports (↑sd : Set 𝔸) κ)
    (hκ' : FunSupports (↑sd : Set 𝔸) κ') (hsd : sd ⊆ D)
    (hdu : DetThru M sem D u p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hGn : Sound M sem E.noMv (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hG' : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ') p o, q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q))
    (hKκ : Known E D₂ (Cfg.one T t (κ z₁) r₁ o) q)
    (hnext : ∀ (Dw : Finset 𝔸) (z' : X) (r' : Part 𝔸 W Fml),
      (sys M sem E).SReach (D₂, Cfg.one T t (κ z₁) r₁ o, q) (Dw, Cfg.done T t z' r' o, q) →
      ShLeB387 M sem E D₁ (D₂, Cfg.one T t (κ' z₁) r₁ o, q) (Dw, Cfg.done T t z' r' o, q))
    {D₃ : Finset 𝔸} {z : X} {r : Part 𝔸 W Fml}
    (hsr : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind u κ) p o, q)
      (D₃, Cfg.done T t z r o, q)) :
    ShLeB387 M sem E D₁ (D₁, Cfg.one T t (Tree.bind u κ') p o, q) (D₃, Cfg.done T t z r o, q) := by
  have hD₁₂ : D₁ ⊆ D₂ := names_of_reach hend.reach
  obtain ⟨-, hle⟩ := DetThru.bind_shLe hW hM hE hI hsem hκ' hsd hdu hD hK (fits_one_iff.1 hF) hG'
    hend

  obtain ⟨-, hlen⟩ := DetThru.bind_shLe (E := E.noMv) hW hM hE hI hsem hκ hsd hdu hD hK.noMv hF
    hGn hend
  have hsrn : (sys M sem E.noMv).SReach (D₁, Cfg.one T t (Tree.bind u κ) p o, q)
      (D₃, Cfg.done T t z r o, q) :=
    sreach_part (E₁ := E) (q₁ := q) (E₂ := E.noMv) (q₂ := q) rfl hsr
  obtain ⟨⟨Dw, σw, qw⟩, hrw, ⟨π, hπ, e⟩, -⟩ := hlen.fin
    (fun x => x = (Cfg.done T t z r o, q)) false
    ⟨fun σ₁ q₁ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact one_done_pool),
      fun e => nomatch e⟩
    ⟨(D₃, Cfg.done T t z r o, q), hsrn.reach, rfl, fun e => nomatch e⟩
  have hsw : (sys M sem E).SReach (D₂, Cfg.one T t (κ z₁) r₁ o, q) (Dw, σw, qw) :=
    noMv_sreach hrw
  have e₁ : π • σw = Cfg.done T t z r o := (Prod.mk.inj e).1
  have e₂ : π • (qw : E.Q) = q := (Prod.mk.inj e).2
  obtain ⟨hdn, hqi⟩ := Start.smul_done hK (S := S) (π := π⁻¹)
    (fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)) z r
  obtain rfl : q = qw :=
    ((inv_smul_smul π (qw : E.Q)).symm.trans ((congrArg (π⁻¹ • ·) e₂).trans hqi)).symm
  obtain rfl : Cfg.done T t (π⁻¹ • z) (π⁻¹ • r) o = σw :=
    ((inv_smul_smul π σw).symm.trans ((congrArg (π⁻¹ • ·) e₁).trans hdn)).symm
  have hle₂ := hnext Dw _ _ hsw
  have hKw : Known E Dw (Cfg.done T t (π⁻¹ • z) (π⁻¹ • r) o) q := Known.reach hW hsw.reach hKκ
  have hren : ShLeB387 M sem E D₁ (Dw, Cfg.done T t (π⁻¹ • z) (π⁻¹ • r) o, q)
      (Dw.map π.toEmbedding ∪ D₃, π • (Cfg.done T t (π⁻¹ • z) (π⁻¹ • r) o : Cfg 𝔸 S W Fml X),
        π • q) :=
    ShLeB387.rename hW hE hsem hK.env hKw (hD₁₂.trans (names_of_reach hsw.reach)) hπ D₃
  rw [e₁, hK.state π fun a ha => hπ a (Finset.mem_coe.1 ha)] at hren
  exact ((hle.trans hle₂).trans hren).fewer Finset.subset_union_right

end Bind

theorem DetThru.bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Z : Type u} [Nominal 𝔸 Z] {D sd : Finset 𝔸} {u : Tree (thrSigF 𝔸 Fml S).R Z}
    {κ : Z → Tree (thrSigF 𝔸 Fml S).R X} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {p : Part 𝔸 W Fml} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hu : ValidRuns M sem Mid (fun _ => ∅) D u p) (hdu : DetThru M sem D u p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → supp r ⊆ D' →
      (∃ D'', D' ⊆ D'' ∧ (z, r) ∈ Mid D'') → DetThru M sem D' (κ z) r)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind u κ) p) :
    DetThru M sem D (Tree.bind u κ) p := by
  intro E _ D₁ q t T o hD hK hF
  have hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ) p o, q) :=
    (hv.valid hW hD hK (stopOk_empty o) hF).sound
  have hFu : Fits sem (Cfg.one T t u p o) (E.part q) := by
    obtain ⟨z, hz⟩ := hF
    exact ⟨z, fitsAt_one_cast hz⟩

  have key : ∀ (D₂ : Finset 𝔸) (z₁ : Z) (r₁ : Part 𝔸 W Fml),
      (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
        (D₂, Cfg.done T t z₁ r₁ o, E.part q) →
      D₁ ⊆ D₂ ∧ Start E D₂ T t r₁ o q ∧ Supports (↑D₂ : Set 𝔸) (κ z₁) ∧
        Fits sem (Cfg.one T t (κ z₁) r₁ o) (E.part q) ∧ DetThru M sem D₂ (κ z₁) r₁ := by
    intro D₂ z₁ r₁ hend
    obtain ⟨hD₁₂, hz₁, hK₂, hmid⟩ := ValidRuns.done_start hW hu hD hK hFu hend
    obtain ⟨Dm, -, hsr⟩ := sreach_bind_of_end (E := E) (κ := κ) hend
    exact ⟨hD₁₂, hK₂, hκ.apply_of (hsd.trans (hD.trans hD₁₂)) hz₁, fits_reach hsr.reach hF,
      hk D₂ z₁ r₁ (hD.trans hD₁₂) (fun π hπ => by rw [Tree.smul_ret, hz₁ π hπ]) hK₂.part
        ⟨D₂, Finset.Subset.refl _, hmid⟩⟩
  refine ⟨fun hends => ?_, fun D₃ z r hsr => ?_⟩
  · obtain ⟨D₂, z₁, r₁, hend⟩ :=
      DetThru.bind_end hW hM hE hI hsem hκ hsd hdu hD hK hF hG hends
    obtain ⟨-, hK₂, -, hFκ, hdκ⟩ := key D₂ z₁ r₁ hend
    exact DetThru.bind_sreach_done hW hM hE hI hsem hκ hsd hdu hD hK hF hG hend
      (hdκ E D₂ q t T o (Finset.Subset.refl _) hK₂ hFκ).1 hends
  · have hends : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t (Tree.bind u κ) p o) q σ' q' :=
      ⟨_, _, one_done_pool, D₃, hsr.reach⟩
    obtain ⟨D₂, z₁, r₁, hend⟩ :=
      DetThru.bind_end hW hM hE hI hsem hκ hsd hdu hD hK hF hG hends
    obtain ⟨hD₁₂, hK₂, hκz, hFκ, hdκ⟩ := key D₂ z₁ r₁ hend
    exact DetThru.bind_shLe_done hW hM hE hI hsem hκ hκ hsd hdu hD hK hF
      (hv.valid hW hD hK.noMv (stopOk_empty o) hF).sound hG hend (hK₂.known hκz)
      (fun Dw z' r' hsw =>
        ((hdκ E D₂ q t T o (Finset.Subset.refl _) hK₂ hFκ).2 Dw z' r' hsw).mono hD₁₂) hsr

end SC.Pool

end SSA.Vb0560279.Proofs
