module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSwap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSwap.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

theorem proof_bigJoin_move2 {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {x y a b : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) (hy : Join (f i) (f j) y) (hab : Join a b y) :
    BigJoin (Function.update (Function.update f j b) i a) s x := by
  obtain ⟨e, E, he, hje, -, hiE⟩ := BigJoin.take2 hi hj hij hx
  obtain ⟨y₀, hy₀, hy₀e⟩ := join_assoc' hiE hje
  obtain rfl := join_func hy hy₀
  obtain ⟨E', hE', haE'⟩ := join_assoc hab hy₀e
  exact BigJoin.keep2 hi hj hij he hE' haE'

theorem proof_empThr_carries {a : 𝔸} {ca : Tree (thrSigF 𝔸 Fml S).R X} {px : Part 𝔸 W Fml} :
    Carries (EmpThr (S := S) (X := X) a ca px) (fun s => s ≠ a) where
  tbl := @fun σ τ T h => ⟨by rw [h.1]; rfl, h.2⟩
  setThr := @fun σ τ s c p h hs => ⟨by
    rw [h.1]
    exact Cfg.setThr_comm σ hs.symm ca c emp p,
    (FMap.val_insert_of_ne _ hs.symm _).trans h.2⟩
  dropThr := @fun σ τ s h hs => ⟨by
    rw [h.1]
    exact congrArg (fun pl => (⟨σ.toTbl, pl, σ.tok, σ.out, σ.rest⟩ : Cfg 𝔸 S W Fml X))
      (fmap_erase_insert_comm σ.pool hs.symm _),
    (FMap.val_erase_of_ne _ hs.symm).trans h.2⟩
  putOut := @fun σ τ s x p h _ => ⟨by rw [h.1]; rfl, h.2⟩
  dropOut := @fun σ τ s h _ => ⟨by rw [h.1]; rfl, h.2⟩
  setTok := @fun σ τ s Q h _ => ⟨by rw [h.1]; rfl, h.2⟩
  dropTok := @fun σ τ s h _ => ⟨by rw [h.1]; rfl, h.2⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Emp

variable {τ τ' τ₀' : Cfg 𝔸 S W Fml X} {g gx px : Part 𝔸 W Fml} {t a : 𝔸} {B N : Finset 𝔸}
  {ca : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.proof_prod_emp_thr (hta : t ≠ a) (ha : τ.pool.val a = some (ca, px)) (hgx : Join g px gx)
    (e : Part 𝔸 W Fml) :
    BigJoin (τ.part g) (τ.slots.erase (.thr t)) e ↔
      BigJoin ((τ.setThr a ca emp).part gx) ((τ.setThr a ca emp).slots.erase (.thr t)) e := by
  have ham : Slot.thr a ∈ τ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ha)
  have h1 : Slot.thr a ∈ τ.slots.erase (.thr t) :=
    Finset.mem_erase.2 ⟨fun e => hta (Slot.thr.inj e).symm, ham⟩
  have h2 : Slot.env ∈ τ.slots.erase (.thr t) := Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩
  have h3 : Slot.env ≠ Slot.thr a := by simp
  rw [Cfg.slots_setThr, Finset.insert_eq_of_mem ham,
    Cfg.part_env (σ := τ.setThr a ca emp) (g := g) gx, Cfg.part_setThr]
  constructor
  · intro he
    exact proof_bigJoin_move2 h2 h1 h3 he
      (show Join (τ.part g .env) (τ.part g (.thr a)) gx by
        rw [Cfg.part_thr_of ha]
        exact hgx) (join_emp gx)
  · intro he
    have h4 := proof_bigJoin_move2 (a := g) (b := px) h2 h1 h3 he
      (show Join (Function.update (Function.update (τ.part g) (.thr a) emp) .env gx .env)
          (Function.update (Function.update (τ.part g) (.thr a) emp) .env gx (.thr a)) gx by
        rw [Function.update_self, Function.update_of_ne h3.symm, Function.update_self]
        exact join_emp gx) hgx
    refine h4.congr fun i _ => ?_
    by_cases hi : i = .env
    · subst hi
      rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne hi]
      by_cases hi' : i = .thr a
      · subst hi'
        rw [Function.update_self, Cfg.part_thr_of ha]
      · rw [Function.update_of_ne hi', Function.update_of_ne hi, Function.update_of_ne hi']

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_emp_thr (hs : Step M sem τ g t B N τ') (hta : t ≠ a)
    (ha : τ.pool.val a = some (ca, px)) (hgx : Join g px gx) :
    ∃ τ₀', Step M sem (τ.setThr a ca emp) gx t B N τ₀' ∧ EmpThr a ca px τ' τ₀' := by
  have ham : a ∈ τ.pool.dom := FMap.mem_dom_of_eq_some ha
  refine Step.carry proof_empThr_carries hs ⟨rfl, ha⟩ hta rfl (FMap.val_insert_of_ne _ hta _) rfl
    (fun e he => (Cfg.proof_prod_emp_thr hta ha hgx e).1 he) (fun b z _ hbp hbo _ _ => ?_)
    (fun c p r' hc hr => ⟨r', hr, ?_, ?_⟩)
  · have hba : b ≠ a := fun e => hbp (e ▸ ham)
    refine ⟨fun hm => ?_, hbo, hba⟩
    have hm' : b ∈ (τ.pool.insert a (ca, emp)).dom := hm
    rw [FMap.dom_insert] at hm'
    exact (Finset.mem_insert.1 hm').elim hba hbp
  · exact congrArg (fun pl => (⟨τ.toTbl, pl, τ.tok, τ.out, r'⟩ : Cfg 𝔸 S W Fml X))
      (fmap_erase_insert_comm τ.pool (Ne.symm hta) _)
  · exact (FMap.val_erase_of_ne _ (Ne.symm hta)).trans ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_unemp_thr (hs : Step M sem (τ.setThr a ca emp) gx t B N τ₀') (hta : t ≠ a)
    (ha : τ.pool.val a = some (ca, px)) (hgx : Join g px gx) :
    ∃ τ', Step M sem τ g t B N τ' ∧ EmpThr a ca px τ' τ₀' := by
  have ham : a ∈ τ.pool.dom := FMap.mem_dom_of_eq_some ha
  refine Step.carry (R := fun τ₀ τ => EmpThr a ca px τ τ₀) proof_empThr_carries.flip hs ⟨rfl, ha⟩ hta
    rfl (FMap.val_insert_of_ne _ hta _).symm rfl
    (fun e he => (Cfg.proof_prod_emp_thr hta ha hgx e).2 he) (fun b z _ hbp hbo _ _ => ?_)
    (fun c p r' hc hr => ⟨r', hr, ?_, ?_⟩)
  · have hbp' : b ∉ (τ.pool.insert a (ca, emp)).dom := hbp
    rw [FMap.dom_insert] at hbp'
    exact ⟨fun hm => hbp' (Finset.mem_insert_of_mem hm), hbo,
      fun e => hbp' (e ▸ Finset.mem_insert_self _ _)⟩
  · exact congrArg (fun pl => (⟨τ.toTbl, pl, τ.tok, τ.out, r'⟩ : Cfg 𝔸 S W Fml X))
      (fmap_erase_insert_comm τ.pool (Ne.symm hta) _)
  · exact (FMap.val_erase_of_ne _ (Ne.symm hta)).trans ha

end Emp

section Par

variable {a t : 𝔸} {Q : Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}
  {pp pp' px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_setThr_right_t (h : FJ a t Q σ τ) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : FJ a t Q σ (τ.setThr t c p) :=
  ⟨h.tbl, h.na, h.no_a, fun b hbt hba => (FMap.val_insert_of_ne _ hbt _).trans (h.thr b hbt hba),
    h.tok_a, h.no_tok, h.tok, h.out, h.no_out, h.rest⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_of_setThr_right_t {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : FJ a t Q σ (τ.setThr t c p)) : FJ a t Q σ τ :=
  ⟨h.tbl, h.na, h.no_a,
    fun b hbt hba => (FMap.val_insert_of_ne _ hbt _).symm.trans (h.thr b hbt hba),
    h.tok_a, h.no_tok, h.tok, h.out, h.no_out, h.rest⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.proof_of_setThr_right_a {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : FJ a t Q σ (τ.setThr a c p)) : FJ a t Q σ τ :=
  ⟨h.tbl, h.na, h.no_a,
    fun b hbt hba => (FMap.val_insert_of_ne _ hba _).symm.trans (h.thr b hbt hba),
    h.tok_a, h.no_tok, h.tok, h.out, h.no_out, h.rest⟩

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.proof_merged (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) (hF : FitsAt sem τ g z')
    (c : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ psh gx, Join pp' px psh ∧ Join g px gx ∧ px.2.1.val a = none ∧
      FitsAt sem ((τ.setThr a ca emp).setThr t c pp') gx z' ∧
      FitsAt sem ((τ.setThr a ca emp).setThr t c psh) g z' ∧
      FJThr a t Q cs c ca ps psh emp ps σ ((τ.setThr a ca emp).setThr t c psh) := by
  have hta : t ≠ a := h.ne.symm
  have e₁ : (τ.setThr a ca emp).setThr a ca px = τ := by
    rw [Cfg.setThr_setThr, Cfg.setThr_self h.thr_a]
  have ha₀ : (τ.setThr a ca emp).pool.val a = some (ca, emp) := FMap.val_insert_self _ _ _
  obtain ⟨gx, hgx, hFE⟩ := FitsAt.unframe (σ := τ.setThr a ca emp) (c' := ca)
    (by rw [e₁]; exact hF) ha₀ (join_comm (join_emp px))
  have ht₀ : (τ.setThr a ca emp).pool.val t = some (ct, pp') :=
    (FMap.val_insert_of_ne _ hta _).trans h.thr_t
  have ht₁ : ((τ.setThr a ca emp).setThr t c pp').pool.val t = some (c, pp') :=
    FMap.val_insert_self _ _ _
  have e₂ : ((τ.setThr a ca emp).setThr t c pp').setThr t ct pp' = τ.setThr a ca emp := by
    rw [Cfg.setThr_setThr, Cfg.setThr_self ht₀]
  obtain ⟨gf, hgf, hFE'⟩ := FitsAt.unframe (σ := (τ.setThr a ca emp).setThr t c pp') (c' := ct)
    (by rw [e₂]; exact hFE) ht₁ (join_emp pp')
  obtain rfl := join_func (join_emp gx) hgf
  obtain ⟨psh, hpsh⟩ := hFE'.join_env hgx ht₁
  obtain ⟨x, hx, hxh⟩ := join_xchg h.hd hpsh
  obtain rfl := join_func (join_comm h.split) hx
  have hpxa : px.2.1.val a = none :=
    hdl_none_of_sub (Sub.of_join_left h.split) (not_mem_of_join_hdl hxh)
  have hFm := (fitsAt_thr_iff ht₁ hpsh hgx).2 hFE'
  rw [Cfg.setThr_setThr] at hFm
  exact ⟨psh, gx, hpsh, hgx, hpxa, hFE', hFm, (h.fj.setThr_right ca emp).proof_setThr_right_t c psh,
    h.thr_s, FMap.val_insert_self _ _ _, (FMap.val_insert_of_ne _ h.ne _).trans ha₀,
    join_comm (join_emp _), hxh, h.ne⟩

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {psh : Part 𝔸 W Fml} {υ υ' : Cfg 𝔸 S W Fml X}

theorem FJThr.proof_step_down_all (h : FJThr a t Q c c ca ps psh emp ps σ υ)
    (hF : FitsAt sem υ g z') (hs : Step M sem υ g t B N υ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ c ps) (hd : Disjoint B D₀)
    (hnr : ∀ v, c ≠ Tree.ret v) (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (c' : Tree (thrSigF 𝔸 Fml S).R X) (ps' psh' z : Part 𝔸 W Fml),
      FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g t B N σ' ∧
      FJThr a t Q c' c' ca ps' psh' emp ps' σ' υ' ∧ M.SafeDRev sem Qr Sp (D₀ ∪ N) c' ps' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.fits_down hF
  obtain ⟨υ₀, hυ₀⟩ : ∃ υ₀, υ₀ = υ.setThr t c ps := ⟨_, rfl⟩
  have ht₀ : υ₀.pool.val t = some (c, ps) := by
    rw [hυ₀]
    exact FMap.val_insert_self _ _ _
  have hυ : υ₀.setThr t c psh = υ := by
    rw [hυ₀, Cfg.setThr_setThr, Cfg.setThr_self h.thr_t]
  have htb : υ₀.toTbl = υ.toTbl := by rw [hυ₀]; rfl
  have hout : υ₀.out = υ.out := by rw [hυ₀]; rfl
  have ha₀ : υ₀.pool.val a = some (ca, emp) := by
    rw [hυ₀]
    exact (FMap.val_insert_of_ne _ h.ne _).trans h.thr_a
  obtain ⟨gf, hgf, hF₀⟩ := FitsAt.unframe (σ := υ₀) (c' := c) (by rw [hυ]; exact hF) ht₀ h.hd
  obtain ⟨υ₁, c', p', pf', hstep₀, ht₁, hpf', e₁, hsafe'⟩ :=
    Step.unframeRev (σ := υ₀) (by rw [hυ]; exact hs) ht₀ h.hd hgf hF₀ hsafe hd hnr hns
  have hA : FJL a t Q (fun u v w => v = u ∧ w = some (ca, emp)) σ υ₀ := by
    refine ⟨?_, ht₀.trans h.thr_s.symm, ha₀⟩
    rw [hυ₀]
    exact h.fj.proof_setThr_right_t _ _
  obtain ⟨σ', hstep, hA₁⟩ := Step.carry_ren
    (R := fun υ σ => FJL a t Q (fun u v w => v = u ∧ w = some (ca, emp)) σ υ)
    (g' := g) (s' := t) fjl_carries_down
    (fun c p hR => ⟨hR.1.setThr h.ne.symm c p,
      (FMap.val_insert_self _ _ _).trans (FMap.val_insert_self _ _ _).symm,
      (FMap.val_insert_of_ne _ h.ne _).trans hR.2.2⟩)
    hstep₀ hA
    (by
      show σ.toTbl = υ₀.toTbl.thDel a
      rw [htb, h.fj.tbl, Tbl.thDel_thIns_self, Tbl.thDel_of_none h.fj.na])
    haB
    (fun c₁ p₁ hc => by
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (ht₀.symm.trans hc))
      exact not_mem_of_join_hdl h.hd)
    (h.thr_s.trans ht₀.symm)
    (fun v p e => hnr v (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun κ p e => hns κ (Prod.mk.inj (Option.some.inj (ht₀.symm.trans e))).1)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hF₀.prod
      exact ⟨z, hFσ.prod, ez, fun b _ hb hb' => hb (by
        rw [er, FMap.dom_insert]
        exact Finset.mem_insert_of_mem hb')⟩)
    (fun b _ hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some ht₀)
      have hba : b ≠ a := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some ha₀)
      refine ⟨fun hm => hbp ?_, ?_, hbt, hba⟩
      · rw [hυ₀]
        show b ∈ (υ.pool.insert t _).dom
        rw [FMap.dom_insert]
        exact Finset.mem_insert_of_mem ((h.fj.mem_pool (FMap.mem_dom_of_eq_some h.thr_s)
          (FMap.mem_dom_of_eq_some h.thr_t) hba).2 hm)
      · rw [← h.fj.out, ← hout]
        exact hbo)
  refine ⟨σ', c', p', pf', z, hFσ, ez, hstep, ⟨?_, hA₁.2.1.symm.trans ht₁, ?_, ?_,
    join_comm (join_emp p'), hpf', h.ne⟩, hsafe'⟩
  · rw [e₁]
    exact hA₁.1.proof_setThr_right_t _ _
  · rw [e₁]
    exact FMap.val_insert_self _ _ _
  · rw [e₁]
    exact (FMap.val_insert_of_ne _ h.ne _).trans hA₁.2.2

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem FJThr.proof_step_up_all (h : FJThr a t Q c c ca ps psh emp ps σ υ)
    (hF : FitsAt sem υ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    (hnr : ∀ v, c ≠ Tree.ret v) (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (υ' : Cfg 𝔸 S W Fml X) (c' : Tree (thrSigF 𝔸 Fml S).R X) (ps' psh' : Part 𝔸 W Fml),
      Step M sem υ g t B N υ' ∧ FJThr a t Q c' c' ca ps' psh' emp ps' σ' υ' := by
  obtain ⟨z, hFσ, ez, er, -⟩ := h.fits_down hF
  obtain ⟨υ₀, hυ₀⟩ : ∃ υ₀, υ₀ = υ.setThr t c ps := ⟨_, rfl⟩
  have ht₀ : υ₀.pool.val t = some (c, ps) := by
    rw [hυ₀]
    exact FMap.val_insert_self _ _ _
  have hυ : υ₀.setThr t c psh = υ := by
    rw [hυ₀, Cfg.setThr_setThr, Cfg.setThr_self h.thr_t]
  have htb : υ₀.toTbl = υ.toTbl := by rw [hυ₀]; rfl
  have hout : υ₀.out = υ.out := by rw [hυ₀]; rfl
  have ha₀ : υ₀.pool.val a = some (ca, emp) := by
    rw [hυ₀]
    exact (FMap.val_insert_of_ne _ h.ne _).trans h.thr_a
  obtain ⟨gf, hgf, hF₀⟩ := FitsAt.unframe (σ := υ₀) (c' := c) (by rw [hυ]; exact hF) ht₀ h.hd
  have hA : FJL a t Q (fun u v w => v = u ∧ w = some (ca, emp)) σ υ₀ := by
    refine ⟨?_, ht₀.trans h.thr_s.symm, ha₀⟩
    rw [hυ₀]
    exact h.fj.proof_setThr_right_t _ _
  obtain ⟨υ₁, hstep₀, hA₁⟩ := Step.carry_ren
    (R := FJL a t Q (fun u v w => v = u ∧ w = some (ca, emp)))
    (g' := gf) (s' := t) fjl_carries_up
    (fun c p hR => ⟨hR.1.setThr h.ne.symm c p,
      (FMap.val_insert_self _ _ _).trans (FMap.val_insert_self _ _ _).symm,
      (FMap.val_insert_of_ne _ h.ne _).trans hR.2.2⟩)
    hs hA
    (by
      show υ₀.toTbl = σ.toTbl.thIns a (Q, .running)
      rw [htb]
      exact h.fj.tbl)
    haB
    (fun c₁ p₁ hc => by
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (h.thr_s.symm.trans hc))
      exact not_mem_of_join_hdl h.hd)
    (ht₀.trans h.thr_s.symm)
    (fun v p e => hnr v (Prod.mk.inj (Option.some.inj (h.thr_s.symm.trans e))).1)
    (fun κ p e => hns κ (Prod.mk.inj (Option.some.inj (h.thr_s.symm.trans e))).1)
    (fun z₁ hz₁ => by
      obtain rfl := hz₁.func hFσ.prod
      refine ⟨z', hF₀.prod, ez.symm, fun b hbB hb hb' => ?_⟩
      rw [er, FMap.dom_insert] at hb'
      rcases Finset.mem_insert.1 hb' with e | hb'
      · exact haB (e ▸ hbB)
      · exact hb hb')
    (fun b hb hbp hbo => by
      have hbt : b ≠ t := fun e => hbp (e ▸ FMap.mem_dom_of_eq_some h.thr_s)
      have hba : b ≠ a := fun e => haB (by rw [hb, e]; exact Finset.mem_singleton_self a)
      refine ⟨fun hm => ?_, ?_, hbt, hba⟩
      · rw [hυ₀] at hm
        have hm' : b ∈ (υ.pool.insert t (c, ps)).dom := hm
        rw [FMap.dom_insert] at hm'
        rcases Finset.mem_insert.1 hm' with e | hm'
        · exact hbt e
        · exact hbp ((h.fj.mem_pool (FMap.mem_dom_of_eq_some h.thr_s)
            (FMap.mem_dom_of_eq_some h.thr_t) hba).1 hm')
      · rw [hout, h.fj.out]
        exact hbo)
  obtain ⟨c', p', pf', ht₁, hpf', hstep₁⟩ := hstep₀.frame_of_fits ⟨z', hF₀⟩ ht₀ h.hd hgf
    hnr hns
  rw [hυ] at hstep₁
  exact ⟨_, c', p', pf', hstep₁, hA₁.1.proof_setThr_right_t _ _, hA₁.2.1.symm.trans ht₁,
    FMap.val_insert_self _ _ _, (FMap.val_insert_of_ne _ h.ne _).trans hA₁.2.2,
    join_comm (join_emp p'), hpf', h.ne⟩

variable {Z : Type u} {x : Tree (thrSigF 𝔸 Fml S).R Z} {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}

theorem FJThr.proof_step_par_down
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g t B N τ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (Tree.bind x k) ps) (hd : Disjoint B D₀) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        M.SafeDRev sem Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k) ps₁ := by
  have hta : t ≠ a := h.ne.symm
  have hnrb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) v, Tree.bind x k₀ ≠ Tree.ret v :=
    fun k₀ => Tree.bind_ne_ret_of_ne hnr
  have hnsb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) κ,
      Tree.bind x k₀ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ := fun k₀ κ e => by
    obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node hnr e
    exact hns κ₁ e₁
  -- the step, with the other continuation
  obtain ⟨α, κ, b, p₁, hxe, ht₁, hstep₁⟩ := hs.cont (k' := k) h.thr_t hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  obtain ⟨psh, gx, hpsh, hgx, hpxa, hFE, hFm, hM⟩ := h.proof_merged hF (Tree.bind x k)
  -- the part of the child goes to the environment, and then to the parent
  have ha₁ : (τ.setThr t (Tree.bind x k) pp').pool.val a = some (ca, px) :=
    (FMap.val_insert_of_ne _ h.ne _).trans h.thr_a
  obtain ⟨τ₀', hstep₂, rfl, ha₂⟩ := hstep₁.proof_emp_thr hta ha₁ hgx
  rw [Cfg.setThr_comm τ hta] at hstep₂
  obtain ⟨c', p', pf', ht₃, hpf', hstep₃⟩ := hstep₂.frame_of_fits ⟨z', hFE⟩
    (FMap.val_insert_self _ _ _) hpsh hgx (hnrb k) (hnsb k)
  rw [Cfg.setThr_setThr] at hstep₃
  have ht₃' : ((τ'.setThr t (Tree.bind (κ b) k) p₁).setThr a ca emp).pool.val t =
      some (Tree.bind (κ b) k, p₁) :=
    (FMap.val_insert_of_ne _ hta _).trans (FMap.val_insert_self _ _ _)
  obtain ⟨hc', hp'⟩ := Prod.mk.inj (Option.some.inj (ht₃.symm.trans ht₃'))
  subst hc'
  subst hp'
  -- the handle is taken from the part
  obtain ⟨σ', c'', ps', psh', z, hFσ, ez, hstepσ, hM', hsafe'⟩ :=
    hM.proof_step_down_all hFm hstep₃ haB hsafe hd (hnrb k) (hnsb k)
  obtain ⟨hc'', hpsh'⟩ := Prod.mk.inj (Option.some.inj
    (hM'.thr_t.symm.trans (FMap.val_insert_self _ _ _)))
  subst hc''
  subst hpsh'
  obtain ⟨pp₁, h1, h2⟩ := join_hdl_left hpf' hM'.hd hpxa
  refine ⟨σ', α, κ, b, pp₁, _, _, z, hxe, hFσ, ez, hstepσ,
    ⟨hM'.fj.proof_of_setThr_right_t.proof_of_setThr_right_a.proof_of_setThr_right_t, hM'.thr_s, ht₁, ?_,
      join_comm h2, h1, h.ne⟩, hsafe'⟩
  exact (FMap.val_insert_of_ne _ h.ne _).symm.trans ha₂

theorem FJThr.proof_step_par_up
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (Tree.bind x k') pp') (hd : Disjoint B D₀) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g t B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        M.SafeDRev sem Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k') pp₁' := by
  have hta : t ≠ a := h.ne.symm
  have hnrb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) v, Tree.bind x k₀ ≠ Tree.ret v :=
    fun k₀ => Tree.bind_ne_ret_of_ne hnr
  have hnsb : ∀ (k₀ : Z → Tree (thrSigF 𝔸 Fml S).R X) κ,
      Tree.bind x k₀ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ := fun k₀ κ e => by
    obtain ⟨κ₁, e₁, -⟩ := Tree.bind_eq_node hnr e
    exact hns κ₁ e₁
  obtain ⟨psh, gx, hpsh, hgx, hpxa, -, hFm, hM⟩ := h.proof_merged hF (Tree.bind x k)
  -- the step, with the handle in the part
  obtain ⟨υ', c', ps', psh', hstep₁, hM'⟩ := hM.proof_step_up_all hFm hs haB (hnrb k) (hnsb k)
  -- the other continuation
  obtain ⟨α, κ, b, p₁, hxe, ht₁, hstep₂⟩ := hstep₁.cont (k' := k') (FMap.val_insert_self _ _ _)
    hnr hns
    (fun P Q' κ e => ((e ▸ hx : Tree.ChildStops (Tree.node ⟨.inr .fork, (P, Q')⟩ κ)).child).bind_eq
      _ _)
  rw [Cfg.setThr_setThr] at hstep₂
  obtain ⟨hc', hpsh'⟩ := Prod.mk.inj (Option.some.inj (hM'.thr_t.symm.trans ht₁))
  subst hc'
  subst hpsh'
  -- the part of the child is taken from the part, and goes to the child
  obtain ⟨psh₂, gx₂, hpsh₂, hgx₂, -, hFE', -, -⟩ := h.proof_merged hF (Tree.bind x k')
  obtain rfl := join_func hpsh hpsh₂
  obtain rfl := join_func hgx hgx₂
  obtain ⟨τ₀', c₂, p₂, pf₂, hstep₃, ht₃, hpf₂, e₃, hsafe'⟩ :=
    Step.unframeRev (σ := (τ.setThr a ca emp).setThr t (Tree.bind x k') pp')
      (by rw [Cfg.setThr_setThr]; exact hstep₂) (FMap.val_insert_self _ _ _) hpsh hgx hFE' hsafe hd
      (hnrb k') (hnsb k')
  have e₄ := congrArg (fun ρ : Cfg 𝔸 S W Fml X => ρ.pool.val t) e₃
  obtain ⟨hc₂, hp₂⟩ := Prod.mk.inj (Option.some.inj
    ((FMap.val_insert_self _ _ _).symm.trans (e₄.trans (FMap.val_insert_self _ _ _))))
  subst hc₂
  subst hp₂
  rw [← Cfg.setThr_comm τ hta, Cfg.setThr_self h.thr_t] at hstep₃
  obtain ⟨τ', hstep₄, rfl, ha₄⟩ := hstep₃.proof_unemp_thr hta h.thr_a hgx
  obtain ⟨pp₁, h1, h2⟩ := join_hdl_left hpf₂ hM'.hd hpxa
  have hfj : FJ a t Q σ' τ' := by
    have h3 := hM'.fj.proof_setThr_right_t (Tree.bind (κ b) k') psh'
    rw [e₃] at h3
    exact h3.proof_of_setThr_right_t.proof_of_setThr_right_a
  exact ⟨τ', α, κ, b, pp₁, _, _, hxe, hstep₄, ⟨hfj, hM'.thr_s,
    (FMap.val_insert_of_ne _ hta _).symm.trans ht₃, ha₄, join_comm h2, h1, h.ne⟩, hsafe'⟩

end Par

end Pool

end SSA
