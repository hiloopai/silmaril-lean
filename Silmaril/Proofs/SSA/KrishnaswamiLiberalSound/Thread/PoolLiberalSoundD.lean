module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundC.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundD.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

theorem TblMg.proof_widen {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {P' : Finset 𝔸} (hPP : P ⊆ P')
    (hag : ∀ b ∈ P', b ∉ P → T₂.lk.val b = T.lk.val b ∧ T₂.th.val b = T.th.val b) :
    TblMg P' T₂ T Tm := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [h.1 a]
    by_cases ha : a ∈ P
    · rw [ite_eq_left ha, ite_eq_left (hPP ha)]
    · by_cases ha' : a ∈ P'
      · rw [ite_eq_right ha, ite_eq_left ha', (hag a ha' ha).1]
      · rw [ite_eq_right ha, ite_eq_right ha']
  · rw [h.2 a]
    by_cases ha : a ∈ P
    · rw [ite_eq_left ha, ite_eq_left (hPP ha)]
    · by_cases ha' : a ∈ P'
      · rw [ite_eq_right ha, ite_eq_left ha', (hag a ha' ha).2]
      · rw [ite_eq_right ha, ite_eq_right ha']

theorem TblMg.proof_thInsIn {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∈ P) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    TblMg P (T₂.thIns a e) T (Tm.thIns a e) := by
  refine ⟨h.1, fun b => ?_⟩
  show (Tm.th.insert a e).val b = if b ∈ P then (T₂.th.insert a e).val b else T.th.val b
  by_cases hb : b = a
  · subst hb
    rw [ite_eq_left ha, FMap.val_insert_self, FMap.val_insert_self]
  · rw [FMap.val_insert_of_ne _ hb, FMap.val_insert_of_ne _ hb, h.2]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem TAct.proof_mgIn {P : Finset 𝔸} {T₂ T Tm T₂' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h : TAct sem T₂ p l T₂' p') (hm : TblMg P T₂ T Tm) (hent : (Lbl.ent l) ∈ P) :
    ∃ Tm', TAct sem Tm p l Tm' p' ∧ TblMg P T₂' T Tm' := by
  obtain ⟨Tm', hT, hlk, hth⟩ := TAct.lift h (T₂ := Tm) (by rw [hm.1, ite_eq_left hent])
    (by rw [hm.2, ite_eq_left hent])
  refine ⟨Tm', hT, fun a => ?_, fun a => ?_⟩
  · rw [hlk a]
    by_cases ha : a = (Lbl.ent l)
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left hent]
    · rw [ite_eq_right ha, hm.1 a]
      by_cases haP : a ∈ P
      · rw [ite_eq_left haP, ite_eq_left haP, (TAct.val_ne h ha).1]
      · rw [ite_eq_right haP, ite_eq_right haP]
  · rw [hth a]
    by_cases ha : a = (Lbl.ent l)
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left hent]
    · rw [ite_eq_right ha, hm.2 a]
      by_cases haP : a ∈ P
      · rw [ite_eq_left haP, ite_eq_left haP, (TAct.val_ne h ha).2]
      · rw [ite_eq_right haP, ite_eq_right haP]

theorem Step.proof_carryMgR {P : Finset 𝔸} {σ₂ σ₂' ρ m : Cfg 𝔸 S W Fml X} {g g₁ g₁' zm : Part 𝔸 W Fml}
    {t : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ₂ g t B N σ₂')
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ₂.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hR : MgRel P σ₂ ρ m) (hold : σ₂.lk.dom ∪ σ₂.th.dom ⊆ P) (hBP : B ⊆ P)
    (hBρ : ∀ b ∈ B, b ∉ ρ.pool.dom ∧ b ∉ ρ.out.dom ∧ b ∉ ρ.tok.dom)
    (hz : BigJoin (m.part g) m.slots zm) (hzB : ∀ b ∈ B, b ∉ zm.2.2.2.dom)
    (hmo : Disjoint m.pool.dom m.out.dom)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁')
    (hq : ∀ a, a ∉ P → g₁'.2.2.2.val a = g₁.2.2.2.val a) :
    ∃ m', Step M sem m g t B N m' ∧ MgRel P σ₂' ρ m' := by
  have hsel : ∀ {c p}, σ₂.pool.val t = some (c, p) → m.pool.val t = some (c, p) ∧
      ρ.pool.val t = none := fun ht => ⟨hR.pool.right ht, hR.pool.left_none ht⟩
  have hnode : ∀ {l : SSA.Pool.Lbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml},
      TAct sem σ₂.toTbl p l T' p' → l.made ⊆ B →
      ∃ Tm', TAct sem m.toTbl p l Tm' p' ∧ TblMg P T' ρ.toTbl Tm' := fun hact hmade =>
    TAct.proof_mgIn hact hR.tbl (by
      rcases TAct.ent_or hact with h1 | h1
      · exact hold h1
      · exact hBP (hmade h1))
  cases h with
  | @base k v κ p e zb B b w' h' ht he hpe hact hj' => exact absurd ht (hnb k v κ p)
  | @fork P' Q κ p pc pp pp' zf a T' ht hP' hpc hsplit hap hao hact hzf haz =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    obtain ⟨haρ, haρo, haρk⟩ := hBρ a (Finset.mem_singleton_self a)
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (by simp [Lbl.made])
    have hap' : a ∉ m.pool.dom := fun hm => (hR.pool.mem_dom.1 hm).elim haρ hap
    have hao' : a ∉ m.out.dom := fun hm => (hR.out.mem_dom.1 hm).elim haρo hao
    refine ⟨_, Step.fork hmt hP' hpc hsplit hap' hao' hact' hz
      (hzB a (Finset.mem_singleton_self a)), ?_⟩
    exact (MgRel.setTokR (MgRel.setThrR (MgRel.withTblR (MgRel.setThrR hR (FMap.not_mem_dom_iff.1 haρ) _ _) hT') hρt _ _)
      (FMap.not_mem_dom_iff.1 haρk) Q)
  | @stop κ p Q ht htk hth hpQ =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    have htP : t ∈ P := hold (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hth))
    have hth' : m.th.val t = some (Q, .running) := by rw [hR.tbl.2 t, ite_eq_left htP]; exact hth
    refine ⟨_, Step.stop hmt (hR.tok.right htk) hth' hpQ, ?_⟩
    exact (MgRel.dropTokR (MgRel.dropThrR (MgRel.withTblR hR (TblMg.proof_thInsIn hR.tbl htP _)) hρt) (hR.tok.left_none htk))
  | @stopRest κ p r' Q ht htk hpQ hth hr =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    have htP : t ∈ P := by
      by_contra htP
      obtain ⟨r₀, hr₀, hb₀⟩ := Cfg.prod_stopRest hside ht htk
      obtain rfl := join_func hr hr₀
      obtain rfl := hside'.func hb₀
      have h1 := hq t htP
      rw [Cfg.tok_whole hside htk] at h1
      have h2 : (FMap.erase g₁.2.2.2 t).val t = some ⟨Q⟩ := h1
      rw [FMap.val_erase_self] at h2
      cases h2
    have hth' : m.th.val t = none := by rw [hR.tbl.2 t, ite_eq_left htP]; exact hth
    obtain ⟨r'', hr''⟩ := bigJoin_join (i := Slot.thr t) (j := Slot.rest)
      (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hmt)) Cfg.rest_mem_slots (by simp) hz
    rw [Cfg.part_thr_of hmt] at hr''
    obtain ⟨x, hx, hxr⟩ := join_assoc' hr'' (join_comm hR.rest)
    obtain rfl := join_func hr hx
    exact ⟨_, Step.stopRest hmt (hR.tok.right htk) hpQ hth' hr'',
      MgRel.dropTokR (MgRel.setRestR (MgRel.dropThrR hR hρt) (join_comm hxr)) (hR.tok.left_none htk)⟩
  | @ret x p ht =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    have hmo' : m.out.val t = none := FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hmo (FMap.mem_dom_of_eq_some hmt) hm
    exact ⟨_, Step.ret hmt, MgRel.putOutR (MgRel.dropThrR hR hρt) (hR.out.none_iff.1 hmo').1 x p⟩
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (by simp [Lbl.made])
    exact ⟨_, Step.join hmt hact', MgRel.setThrR (MgRel.withTblR hR hT') hρt _ _⟩
  | @detach a κ p p' T' ht hact =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (by simp [Lbl.made])
    exact ⟨_, Step.detach hmt hact', MgRel.setThrR (MgRel.withTblR hR hT') hρt _ _⟩
  | @newlock Rf κ p r p' ℓ T' ht hact =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (by simp [Lbl.made])
    exact ⟨_, Step.newlock hmt hact', MgRel.setThrR (MgRel.withTblR hR hT') hρt _ _⟩
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (by simp [Lbl.made])
    exact ⟨_, Step.acquire hmt hact', MgRel.setThrR (MgRel.withTblR hR hT') hρt _ _⟩
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (by simp [Lbl.made])
    exact ⟨_, Step.release hmt hact', MgRel.setThrR (MgRel.withTblR hR hT') hρt _ _⟩
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨hmt, hρt⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (by simp [Lbl.made])
    exact ⟨_, Step.destroy hmt hact', MgRel.setThrR (MgRel.withTblR hR hT') hρt _ _⟩

theorem proof_libJoinF_case_own (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸}
    {ρ σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {V P : Finset 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    (h : LibJoinF M sem E G π (D, ρ, ⟨σ₂, g₁, q, V, P⟩) u m)
    (hF : FitsAt sem ρ (stripTok P g₁) z)
    (hst : Step M sem σ₂ (E.part q) t B N σ₂')
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ₂.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hprod' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁')
    (hq : (stripTok (P ∪ B) g₁').2 = (stripTok P g₁).2)
    (hfit : Fits sem ρ (stripTok (P ∪ B) g₁'))
    (hd : Disjoint (B \ V) (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ
      ⟨σ₂', g₁', q, V \ B, P ∪ B⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ, ⟨σ₂', g₁', q, V \ B, P ∪ B⟩) u' m' := by
  obtain ⟨s, zm, hsD, hGs, hsρ, hsp, hse, hsf, hsm, hzms, hsg, -, hFm, hρg, hz1, hspl, hVD, hPD⟩ :=
    LibJoinF.ctx hN h hF
  have hb := h.base.base
  -- the names that the step makes are new to the support
  have hBs : ∀ b ∈ B, b ∉ s := fun b hbB hbs => by
    by_cases hbV : b ∈ V
    · exact Finset.disjoint_left.1 hsf hbs hbV
    · exact Finset.disjoint_left.1 hd (Finset.mem_sdiff.2 ⟨hbB, hbV⟩)
        (Finset.mem_union_left _ (hsD hbs))
  have hBρ : ∀ b ∈ B, b ∉ ρ.pool.dom ∧ b ∉ ρ.out.dom ∧ b ∉ ρ.tok.dom ∧ ρ.lk.val b = none ∧
      ρ.th.val b = none := fun b hb' => Cfg.fresh_of_supports hsρ (hBs b hb')
  have hBσ : ∀ b ∈ B, σ₂.lk.val b = none ∧ σ₂.th.val b = none := fun b hb' =>
    let h1 := Cfg.fresh_of_supports hsp (hBs b hb')
    ⟨h1.2.2.2.1, h1.2.2.2.2⟩
  have hzB : ∀ b ∈ B, b ∉ zm.2.2.2.dom := fun b hb' hm => hBs b hb' (part_tok_dom hzms hm)
  -- the merged table, read at `P ∪ B`
  have hR0 := (LibMg.mgRel hb.mg)
  have htbl0 : TblMg (P ∪ B) σ₂.toTbl ρ.toTbl m.toTbl := by
    refine TblMg.proof_widen hR0.tbl Finset.subset_union_left ?_
    intro b hb' hbP
    have hbB : b ∈ B := (Finset.mem_union.1 hb').resolve_left hbP
    exact ⟨(hBσ b hbB).1.trans (hBρ b hbB).2.2.2.1.symm,
      (hBσ b hbB).2.trans (hBρ b hbB).2.2.2.2.symm⟩
  have hR : MgRel (P ∪ B) σ₂ ρ m := ⟨hR0.pool, hR0.tok, hR0.out, hR0.rest, htbl0⟩
  have hq' : ∀ a, a ∉ P ∪ B → g₁'.2.2.2.val a = g₁.2.2.2.val a := fun a ha => by
    have h1 := congrArg (fun y => y.2.2.val a) hq
    have hP' : a ∉ P := fun h' => ha (Finset.mem_union_left _ h')
    rw [show (stripTok (P ∪ B) g₁').2.2.2.val a = g₁'.2.2.2.val a from stripTok_run_of ha _,
      show (stripTok P g₁).2.2.2.val a = g₁.2.2.2.val a from stripTok_run_of hP' _] at h1
    exact h1
  obtain ⟨m', hstm, hR'⟩ := Step.proof_carryMgR hst hnb hR (hb.old.1.trans Finset.subset_union_left)
    Finset.subset_union_right (fun b hb' => ⟨(hBρ b hb').1, (hBρ b hb').2.1, (hBρ b hb').2.2.1⟩)
    hFm.prod hzB hFm.out hb.libProd hprod' hq'
  have hBz : Disjoint B (s ∪ supp zm.1) := Finset.disjoint_left.2 fun b hb' hm =>
    (Finset.mem_union.1 hm).elim (hBs b hb') (fun h' => hBs b hb' (part_fst_supp hzms h'))
  have hT : (sys M sem E).step (s, m, q) (s ∪ N ∪ supp zm.1, m', q) := EStep.mk hFm hstm hBz
  -- the names after
  have hNs : N ⊆ s ∪ B := by
    intro a ha
    have h1 := Step.learnt hI hst hsp hb.libProd ha
    simp only [Finset.mem_union] at h1 ⊢
    rcases h1 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inl (part_fst_supp hsg h1)
    · exact Or.inr h1
  obtain ⟨hids, htbl⟩ := Step.doms hst
  have hBP' : Disjoint B (ρ.pool.dom ∪ ρ.out.dom) := Finset.disjoint_left.2 fun b hb' hm =>
    (Finset.mem_union.1 hm).elim (hBρ b hb').1 (hBρ b hb').2.1
  have hloose' : ∀ z' : Part 𝔸 W Fml, FitsAt sem m' (E.part q) z' → ∀ (a : 𝔸) (Q : Fml),
      z'.2.2.2.val a = some ⟨Q⟩ → a ∉ P ∪ B → ρ.th.val a = none →
      ∀ p ∈ sem Q, stripTok (P ∪ B) p = p := by
    intro z' hz' a Q hza haP hth p hp
    have hm'th : m'.th.val a = none := by rw [hR'.tbl.th_of haP]; exact hth
    rcases Step.runs hstm hFm hz'.prod a ⟨Q⟩ hza hm'th with ⟨h0, -⟩ | hemp
    · have haP0 : a ∉ P := fun h' => haP (Finset.mem_union_left _ h')
      have h1 := h.loose zm hFm a Q h0 haP0 hth p hp
      have hzs : Supports (↑s : Set 𝔸) zm.2.2.2 := fun π hπ =>
        congrArg (fun y : Part 𝔸 W Fml => y.2.2.2) (hzms π hπ)
      have hQs : supp (𝔸 := 𝔸) Q ⊆ s := by
        have := supp_subset (FMap.supports_val hzs h0)
        rwa [Excl.supp_mk] at this
      have hdisj : Disjoint (tkn p) B := Finset.disjoint_left.2 fun b hbp hbB =>
        hBs b hbB (hQs (hTok Q p hp (tkn_subset_supp_snd p hbp)))
      rw [stripTok_union_fresh hdisj]
      exact h1
    · rw [hemp p hp]; exact stripTok_emp' _
  obtain ⟨π', u', hT', hJ⟩ := LibJoinF.of_step hW hE hsem hN
    (v' := (D ∪ N ∪ supp z.1, ρ, ⟨σ₂', g₁', q, V \ B, P ∪ B⟩)) h hGs hsm hse hT rfl
    ⟨MgRel.libMg (o := ⟨σ₂', g₁', q, V \ B, P ∪ B⟩) hR', hfit, hprod', hKS',
      ⟨htbl.trans (Finset.union_subset_union_left hb.old.1),
        Finset.disjoint_union_left.2 ⟨hb.old.2, Finset.disjoint_left.2 fun b hb' hm =>
          (Finset.mem_union.1 hm).elim (fun h' => (FMap.not_mem_dom_iff.2 (hBρ b hb').2.2.2.1) h')
            (fun h' => (FMap.not_mem_dom_iff.2 (hBρ b hb').2.2.2.2) h')⟩⟩,
      ⟨s ∪ N, Finset.union_subset (hsD.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)) (Finset.subset_union_right.trans Finset.subset_union_left),
        hGs.trans Finset.subset_union_left,
        hsρ.mono (Finset.coe_subset.2 Finset.subset_union_left), hst.supports hW hsp,
        hse.mono (Finset.coe_subset.2 Finset.subset_union_left),
        Finset.disjoint_union_left.2 ⟨hsf.mono_right Finset.sdiff_subset,
          Finset.disjoint_of_subset_left hNs (Finset.disjoint_union_left.2
            ⟨hsf.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩)⟩⟩,
      Finset.disjoint_union_left.2 ⟨h.base.privIds, hBP'⟩, hloose',
      ⟨Finset.disjoint_of_subset_right hids (Finset.disjoint_union_right.2
          ⟨h.tokApart.1, Finset.disjoint_left.2 fun a ha hb' => (hBρ a hb').2.2.1 ha⟩),
        Finset.disjoint_of_subset_left (Step.tok_dom hst)
          (Finset.disjoint_union_left.2 ⟨h.tokApart.2, hBP'⟩)⟩⟩
  exact ⟨π', u', m', hT', hJ⟩

end

theorem Cfg.proof_whole_snd_setThr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' g z z' : Part 𝔸 W Fml} (hs : σ.pool.val t = some (c, p)) (hp : p'.2 = p.2)
    (hz : BigJoin (σ.part g) σ.slots z)
    (hz' : BigJoin ((σ.setThr t c' p').part g) (σ.setThr t c' p').slots z') : z.2 = z'.2 := by
  rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))]
    at hz'
  exact (bigJoin_snd hz).func ((bigJoin_snd hz').congr fun i _ => Cfg.part_snd_setThr hs hp g i)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

omit [Nominal 𝔸 X] in
theorem BStep.proof_tbl_eq {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') : σ₂'.lk = σ₂.lk ∧ σ₂'.th = σ₂.th := by
  cases h <;> exact ⟨rfl, rfl⟩

omit [Nominal 𝔸 X] in
theorem BStep.proof_ids_sub {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') (hl0 : l.made = ∅) :
    σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∧ σ₂'.tok.dom ⊆ σ₂.tok.dom := by
  cases h with
  | base hs₂ _ _ _ _ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    refine ⟨fun a ha => ?_, subset_rfl⟩
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with (rfl | ha) | ha <;> tauto
  | fork _ _ _ _ _ _ _ => exact (Finset.singleton_ne_empty _ hl0).elim
  | stop hs₂ _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union, Finset.mem_erase]
        at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_erase] at ha ⊢
      exact ha.2
  | stopRest hs₂ _ _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_erase] at ha ⊢
      exact ha.2
  | ret hs₂ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    refine ⟨fun a ha => ?_, subset_rfl⟩
    simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert] at ha ⊢
    rcases ha with ha | rfl | ha <;> tauto
  | node hs₂ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    refine ⟨fun a ha => ?_, subset_rfl⟩
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with (rfl | ha) | ha <;> tauto

theorem BStep.proof_mergeLib (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {P : Finset 𝔸}
    {σ₂ σ₂' ρ ρ' m : Cfg 𝔸 S W Fml X} {g g₁ g₁' zm : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (hb : BStep M sem σ₂ t B N l σ₂') (hl0 : l.made = ∅)
    (hR : MgRel P σ₂ ρ m) (hold : σ₂.lk.dom ∪ σ₂.th.dom ⊆ P)
    (hold' : Disjoint P (ρ.lk.dom ∪ ρ.th.dom))
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁')
    (hmv : Move sem ρ (stripTok P g₁) l ρ' (stripTok P g₁')) (hfit : Fits sem ρ' (stripTok P g₁'))
    (hFm : FitsAt sem m g zm) (hρg : BigJoin (ρ.part g₁) ρ.slots zm)
    (hdz : Disjoint B (supp zm.1))
    (hloose : ∀ (a : 𝔸) (Q : Fml), zm.2.2.2.val a = some ⟨Q⟩ → a ∉ P → ρ.th.val a = none →
      ∀ p ∈ sem Q, stripTok P p = p) :
    ∃ m' N', Step M sem m g t B N' m' ∧ MgRel P σ₂' ρ' m' ∧ ρ'.pool = ρ.pool ∧
      ρ'.out = ρ.out ∧ ρ'.tok = ρ.tok ∧ ρ'.lk.dom ∪ ρ'.th.dom ⊆ ρ.lk.dom ∪ ρ.th.dom := by
  have hthP : ∀ {a x}, ρ.th.val a = some x → a ∉ P := fun hx hP' =>
    Finset.disjoint_left.1 hold' hP' (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hx))
  cases hb with
  | @base k v κ p g₀ w _ _ b w' h' hs₂ hnf hjw hact hjw' hdv hN =>
    obtain ⟨e0, -⟩ := hmv.quiet_inv
    subst ρ'
    have hmt := hR.pool.right hs₂
    have hρt := hR.pool.left_none hs₂
    have hR' := MgRel.setThrR hR hρt (κ b) (h', p.2)
    have hspl' : Spl (m.setThr t (κ b) (h', p.2)) ρ (σ₂.setThr t (κ b) (h', p.2)) :=
      LibMg.spl (o := (⟨σ₂.setThr t (κ b) (h', p.2), g₁', PUnit.unit, ∅, P⟩ :
        LibSt 𝔸 S W Fml X PUnit.{u + 1})) (MgRel.libMg hR') ⟨hold, hold'⟩
    obtain ⟨y', hy'⟩ := hfit
    have hsnd : g₁.2 = g₁'.2 := Cfg.proof_whole_snd_setThr (p' := (h', p.2)) hs₂ rfl hside hside'
    have hρ' : BigJoin (ρ.part g₁') ρ.slots ((y'.1, zm.2) : Part 𝔸 W Fml) :=
      Cfg.prod_reenv hρg hy'.prod rfl hsnd.symm
    have hm' := (hspl'.prod_iff hside').2 hρ'
    obtain ⟨e, he, hpe⟩ := Cfg.take_thr hFm.prod hmt
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hm' (FMap.val_insert_self _ _ _)
    obtain rfl := (Cfg.setThr_others.1 he').func he
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    have hze : supp (𝔸 := 𝔸) zm.1 = supp p.1 ∪ supp e'.1 := hW _ _ _ hpe.1
    have hze' : supp (𝔸 := 𝔸) y'.1 = supp h' ∪ supp e'.1 := hW _ _ _ hpe'.1
    have hBe : Disjoint B (supp e'.1) :=
      hdz.mono_right (by rw [hze]; exact Finset.subset_union_right)
    obtain ⟨O₂, hO₂, hmem₂⟩ := (hM ⟨k, v⟩).move hnf hjw hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hjw' hpe.1 hpe'.1 hBe
    have hBsub' : B ⊆ supp (b, y'.1) := by
      intro a ha
      have h1 := hBsub ha
      have h2 : a ∉ supp w := Finset.disjoint_left.1 hBw ha
      rw [supp_prod, hW _ _ _ hjw'] at h1
      rw [hW _ _ _ hjw] at h2
      rw [supp_prod, hze']
      simp only [Finset.mem_union] at h1 h2 ⊢
      tauto
    exact ⟨_, _, Step.base hmt he hpe ⟨O₂, hO₂, hmem₂, hBsub', hdz⟩ hpe'.1, hR', rfl, rfl, rfl,
      subset_rfl⟩
  | fork _ _ _ _ _ _ _ => exact (Finset.singleton_ne_empty _ hl0).elim
  | @stop κ p Q hs₂ htk hpQ =>
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hdom : T'.lk.dom ∪ T'.th.dom ⊆ ρ.lk.dom ∪ ρ.th.dom := by
      have := (EAct.dom_sub hact)
      simpa [Lbl.made] using this
    have hmt := hR.pool.right hs₂
    have hρt := hR.pool.left_none hs₂
    have hmtk : m.tok.val t = some Q := hR.tok.right htk
    have hρk : ρ.tok.val t = none := hR.tok.left_none htk
    have hzt : zm.2.2.2.val t = some ⟨Q⟩ := Cfg.tok_whole hFm.prod hmtk
    obtain ⟨R, hR0, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok t (Cfg.prod_dropThr.2 hR0)
    rw [Cfg.tokPart_of (σ := σ₂.dropThr t) htk] at hjr
    obtain rfl := hside'.func hr
    cases hact with
    | node hl _ => exact hl.elim
    | stop _ Q' _ hj hth hT =>
      have htP : t ∉ P := hthP hth
      obtain ⟨Q'', hth'', -, -, hT'⟩ := hT.stop_inv
      obtain rfl : Q' = Q'' := (Prod.mk.inj (Option.some.inj (hth.symm.trans hth''))).1
      have hQ : Q' = Q := Excl.mk.inj (Option.some.inj ((runTok_sub ⟨_, hj⟩).symm.trans
        (by rw [stripTok_run_of htP]; exact Cfg.tok_whole hside htk)))
      subst hQ hT'
      have hmth : m.th.val t = some (Q', .running) := by rw [hR.tbl.th_of htP]; exact hth
      exact ⟨_, _, Step.stop hmt hmtk hmth hpQ,
        MgRel.dropTokR (MgRel.dropThrR (MgRel.withTblL hR (hR.tbl.thIns htP _)) hρt) hρk, rfl, rfl, rfl, hdom⟩
    | gone _ Q' _ hj hth hq =>
      have hrQ : (stripTok P g₁).2.2.2.val t = some ⟨Q'⟩ := runTok_sub ⟨_, hj⟩
      have htP : t ∉ P := fun hP' => by
        rw [stripTok_run_mem hP'] at hrQ
        cases hrQ
      have hQ : Q' = Q := Excl.mk.inj (Option.some.inj (hrQ.symm.trans
        (by rw [stripTok_run_of htP]; exact Cfg.tok_whole hside htk)))
      subst hQ
      have hmth : m.th.val t = none := by rw [hR.tbl.th_of htP]; exact hth
      -- the part of the formula is the unit
      have h1 := stripTok_join (P := P) hpR
      have h2 := stripTok_join (P := P) hjr
      rw [stripTok_runTok htP] at h2
      rw [join_func (join_comm h2) hj] at h1
      have hsp : stripTok P p = emp := join_cancel h1 (join_comm (join_emp _))
      have hp : p = emp := by
        rw [← hsp]
        exact (hloose t Q' hzt htP hth p hpQ).symm
      subst hp
      exact ⟨_, _, Step.stopRest hmt hmtk hpQ hmth (join_comm (join_emp m.rest)),
        MgRel.dropTokR (MgRel.setRestR (MgRel.dropThrR hR hρt) (r := σ₂.rest) hR.rest) hρk, rfl, rfl, rfl, hdom⟩
  | @stopRest κ p r' Q hs₂ htk hpQ hpr =>
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hdom : T'.lk.dom ∪ T'.th.dom ⊆ ρ.lk.dom ∪ ρ.th.dom := by
      have := (EAct.dom_sub hact)
      simpa [Lbl.made] using this
    have hmt := hR.pool.right hs₂
    have hρt := hR.pool.left_none hs₂
    have hmtk : m.tok.val t = some Q := hR.tok.right htk
    have hρk : ρ.tok.val t = none := hR.tok.left_none htk
    have hsm₂ := FMap.mem_dom_of_eq_some hs₂
    have hside₀ : BigJoin (((σ₂.dropThr t).setRest r').part g) ((σ₂.dropThr t).setRest r').slots
        g₁ := by
      rw [Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_setRest, Cfg.part_dropThr,
        Function.update_comm (by simp : Slot.thr t ≠ Slot.rest)]
      exact bigJoin_merge (i := Slot.thr t) (j := Slot.rest) (Cfg.thr_mem_slots.2 hsm₂)
        Cfg.rest_mem_slots (by simp) hside (by rw [Cfg.part_thr_of hs₂]; exact hpr)
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok t hside₀
    rw [Cfg.tokPart_of (σ := (σ₂.dropThr t).setRest r') htk] at hjr
    obtain rfl := hside'.func hr
    cases hact with
    | node hl _ => exact hl.elim
    | gone _ Q' _ hj hth hq =>
      have hrQ : (stripTok P g₁).2.2.2.val t = some ⟨Q'⟩ := runTok_sub ⟨_, hj⟩
      have htP : t ∉ P := fun hP' => by
        rw [stripTok_run_mem hP'] at hrQ
        cases hrQ
      have hmth : m.th.val t = none := by rw [hR.tbl.th_of htP]; exact hth
      obtain ⟨r'', hr''⟩ := bigJoin_join (i := Slot.thr t) (j := Slot.rest)
        (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hmt)) Cfg.rest_mem_slots (by simp) hFm.prod
      rw [Cfg.part_thr_of hmt] at hr''
      obtain ⟨x, hx, hxr⟩ := join_assoc' hr'' (join_comm hR.rest)
      obtain rfl := join_func hpr hx
      exact ⟨_, _, Step.stopRest hmt hmtk hpQ hmth hr'',
        MgRel.dropTokR (MgRel.setRestR (MgRel.dropThrR hR hρt) (join_comm hxr)) hρk, rfl, rfl, rfl, hdom⟩
    | stop _ Q' _ hj hth hT =>
      have htP : t ∉ P := hthP hth
      obtain ⟨Q'', hth'', -, hjp, hT'⟩ := hT.stop_inv
      obtain rfl : Q' = Q'' := (Prod.mk.inj (Option.some.inj (hth.symm.trans hth''))).1
      have hQ : Q' = Q := Excl.mk.inj (Option.some.inj ((runTok_sub ⟨_, hj⟩).symm.trans
        (by rw [stripTok_run_of htP]; exact Cfg.tok_whole hside htk)))
      subst hQ hT'
      have h2 := stripTok_join (P := P) hjr
      rw [stripTok_runTok htP] at h2
      obtain rfl := join_cancel hj (join_comm h2)
      obtain rfl : p = emp := join_cancel hjp (join_comm (join_emp _))
      obtain rfl := join_func hpr (join_comm (join_emp σ₂.rest))
      have hmth : m.th.val t = some (Q', .running) := by rw [hR.tbl.th_of htP]; exact hth
      exact ⟨_, _, Step.stop hmt hmtk hmth hpQ,
        MgRel.dropTokR (MgRel.dropThrR (MgRel.withTblL hR (hR.tbl.thIns htP _)) hρt) hρk, rfl, rfl, rfl, hdom⟩
  | @ret x p hs₂ =>
    obtain ⟨e0, -⟩ := hmv.quiet_inv
    subst ρ'
    have hmt := hR.pool.right hs₂
    have hρt := hR.pool.left_none hs₂
    have hmo' : m.out.val t = none := FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hFm.out (FMap.mem_dom_of_eq_some hmt) hm
    exact ⟨_, _, Step.ret hmt, MgRel.putOutR (MgRel.dropThrR hR hρt) (hR.out.none_iff.1 hmo').1 x p, rfl, rfl,
      rfl, subset_rfl⟩
  | @node c c' p p' l₀ _ _ T₀ T₀' hs₂ hn h₀ =>
    obtain ⟨T', hact, -, rfl⟩ := hmv.node_inv
    have hl0' : l₀.made = ∅ := hl0
    have hdom : T'.lk.dom ∪ T'.th.dom ⊆ ρ.lk.dom ∪ ρ.th.dom := by
      have := (EAct.dom_sub hact)
      rw [hl0', Finset.union_empty] at this
      exact this
    have hmt := hR.pool.right hs₂
    have hρt := hR.pool.left_none hs₂
    obtain ⟨R, -, hpR⟩ := Cfg.take_thr hside hs₂
    have hT := hact.tact_of_plain hn.plain
    have hmade : ∀ n ∈ l₀.made, n ∉ P := fun n hn' => by
      rw [hl0'] at hn'
      exact absurd hn' (Finset.notMem_empty n)
    have hent : Lbl.ent l₀ ∉ P := by
      rcases TAct.ent_or hT with h1 | h1
      · exact fun hP' => Finset.disjoint_left.1 hold' hP' h1
      · exact hmade _ h1
    have hT' := TAct.restrictS h₀ hT (stripTok_sub (Sub.of_join_left hpR)) hent
    obtain ⟨Tm', hTm, hmg⟩ := TAct.mg hT' hR.tbl hmade hold'
    exact ⟨_, _, Step.of_nodeOf hmt hn hTm, MgRel.setThrR (MgRel.withTblL hR hmg) hρt c' p', rfl, rfl, rfl,
      hdom⟩

theorem proof_libJoinF_case_out (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸}
    {ρ ρ' σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {V P : Finset 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : LibJoinF M sem E G π (D, ρ, ⟨σ₂, g₁, q, V, P⟩) u m)
    (hF : FitsAt sem ρ (stripTok P g₁) z)
    (hst : BStep M sem σ₂ t B N l σ₂') (hl0 : l.made = ∅)
    (hprod' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁')
    (hmv : Move sem ρ (stripTok P g₁) l ρ' (stripTok P g₁'))
    (hfit : Fits sem ρ' (stripTok P g₁'))
    (hd : Disjoint (B \ V) (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ'
      ⟨σ₂', g₁', q, V \ B, P⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ', ⟨σ₂', g₁', q, V \ B, P⟩) u' m' := by
  obtain ⟨s, zm, hsD, hGs, hsρ, hsp, hse, hsf, hsm, hzms, -, -, hFm, hρg, hz1, hspl, hVD, hPD⟩ :=
    LibJoinF.ctx hN h hF
  have hb := h.base.base
  have hBs : ∀ b ∈ B, b ∉ s := fun b hbB hbs => by
    by_cases hbV : b ∈ V
    · exact Finset.disjoint_left.1 hsf hbs hbV
    · exact Finset.disjoint_left.1 hd (Finset.mem_sdiff.2 ⟨hbB, hbV⟩)
        (Finset.mem_union_left _ (hsD hbs))
  have hBz : Disjoint B (s ∪ supp zm.1) := Finset.disjoint_left.2 fun b hb' hm =>
    (Finset.mem_union.1 hm).elim (hBs b hb') (fun h' => hBs b hb' (part_fst_supp hzms h'))
  obtain ⟨m', N', hstm, hR', hpool, hout, htok, hdom⟩ := BStep.proof_mergeLib hW hM hst hl0 (LibMg.mgRel hb.mg)
    hb.old.1 hb.old.2 hb.libProd hprod' hmv hfit hFm hρg
    (hBz.mono_right Finset.subset_union_right) (h.loose zm hFm)
  have hT : (sys M sem E).step (s, m, q) (s ∪ N' ∪ supp zm.1, m', q) := EStep.mk hFm hstm hBz
  -- the names after
  have hgiven : l.given ⊆ s := hmv.given_subset hsρ
  obtain ⟨hσ', hl'⟩ := hst.supports hW hM hI hsp
  have hBN : B ⊆ N := hst.made_subset hW
  have hsB : s ∪ B ∪ l.given ⊆ s ∪ B :=
    Finset.union_subset subset_rfl (hgiven.trans Finset.subset_union_left)
  have hnames : l.names ⊆ s ∪ B := (MvLbl.supports_iff.1 hl').trans hsB
  obtain ⟨hids, htokd⟩ := BStep.proof_ids_sub hst hl0
  obtain ⟨hlk, hth⟩ := BStep.proof_tbl_eq hst
  have hloose' : ∀ z' : Part 𝔸 W Fml, FitsAt sem m' (E.part q) z' → ∀ (a : 𝔸) (Q : Fml),
      z'.2.2.2.val a = some ⟨Q⟩ → a ∉ P → ρ'.th.val a = none →
      ∀ p ∈ sem Q, stripTok P p = p := by
    intro z' hz' a Q hza haP hth' p hp
    have hm'th : m'.th.val a = none := by rw [hR'.tbl.th_of haP]; exact hth'
    rcases Step.runs hstm hFm hz'.prod a ⟨Q⟩ hza hm'th with ⟨h0, h0th⟩ | hemp
    · exact h.loose zm hFm a Q h0 haP (by rw [← (LibMg.mgRel hb.mg).tbl.th_of haP]; exact h0th) p hp
    · rw [hemp p hp]; exact stripTok_emp' _
  have hold1 : σ₂'.lk.dom ∪ σ₂'.th.dom ⊆ P := by rw [hlk, hth]; exact hb.old.1
  obtain ⟨π', u', hT', hJ⟩ := LibJoinF.of_step hW hE hsem hN
    (v' := (D ∪ N ∪ supp z.1, ρ', ⟨σ₂', g₁', q, V \ B, P⟩)) h hGs hsm hse hT rfl
    ⟨MgRel.libMg (o := ⟨σ₂', g₁', q, V \ B, P⟩) hR', hfit, hprod', hKS',
      ⟨hold1, hb.old.2.mono_right hdom⟩,
      ⟨s ∪ B, Finset.union_subset (hsD.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)) (hBN.trans (Finset.subset_union_right.trans
          Finset.subset_union_left)),
        hGs.trans Finset.subset_union_left,
        hmv.supports (hsρ.mono (Finset.coe_subset.2 Finset.subset_union_left)) hnames,
        hσ'.mono (Finset.coe_subset.2 hsB),
        hse.mono (Finset.coe_subset.2 Finset.subset_union_left),
        Finset.disjoint_union_left.2 ⟨hsf.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩⟩,
      by rw [hpool, hout]; exact h.base.privIds, hloose',
      ⟨by rw [htok]; exact h.tokApart.1.mono_right hids,
        by rw [hpool, hout]; exact h.tokApart.2.mono_left htokd⟩⟩
  exact ⟨π', u', m', hT', hJ⟩

end

end SSA.Ve4af7af9.SC.Pool
