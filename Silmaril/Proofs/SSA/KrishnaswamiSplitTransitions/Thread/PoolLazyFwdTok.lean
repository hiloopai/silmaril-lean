module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInv.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackHeap.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInvA.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackCase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdTok.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V30ccd958.SC.Pool (fwdHeapInv)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

private theorem tk_bigJoin_sub {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} {T : Finset 𝔸} (h : BigJoin f s x) (hf : ∀ i ∈ s, tkn (f i) ⊆ T) :
    tkn x ⊆ T := by
  induction h with
  | empty => rw [tkn_emp]; exact Finset.empty_subset _
  | @insert i s r x hi _ hj ih =>
    rw [tkn_join hj]
    exact Finset.union_subset (hf i (Finset.mem_insert_self i s))
      (ih fun j hj' => hf j (Finset.mem_insert_of_mem hj'))

private theorem tk_slot_sub {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} {i : ι} (h : BigJoin f s x) (hi : i ∈ s) : tkn (f i) ⊆ tkn x :=
  tkn_mono (sub_of_slot h hi)

private theorem tk_libPart_smul (θ : FinPerm 𝔸) (o : LibSt 𝔸 S W Fml Y E.Q) :
    (SSA.SC.Pool.Env.liberal M sem E F).part (θ • o) = θ • (SSA.SC.Pool.Env.liberal M sem E F).part o := by
  show stripTok (o.priv.map θ.toEmbedding) (θ • o.prod) = θ • stripTok o.priv o.prod
  rw [SSA.SC.Pool.stripTok_smul]

private theorem FwdAtW.tk_prodR {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    BigJoin ((θ • r.2.2.1).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) (θ • r.2.2.1).slots
      (θ • r.2.2.2.1) := by
  have h1 := Cfg.prod_smul θ h.prodR
  have e : θ • (SSA.SC.Pool.Env.liberal M sem E F).part r.2.2.2.2 = (SSA.SC.Pool.Env.liberal M sem E F).part x.env := by
    rw [h.env]; exact (tk_libPart_smul θ _).symm
  rw [← Cfg.slots_smul, e] at h1
  exact h1

end

private theorem tk_cfg_ext
    {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] {σ τ : Cfg 𝔸 S W Fml X}
    (h1 : σ.toTbl = τ.toTbl) (h2 : σ.pool = τ.pool)
    (h3 : σ.tok = τ.tok) (h4 : σ.out = τ.out) (h5 : σ.rest = τ.rest) : σ = τ := by
  obtain ⟨T, pl, tk, o, r⟩ := σ
  obtain ⟨T', pl', tk', o', r'⟩ := τ
  cases h1; cases h2; cases h3; cases h4; cases h5; rfl

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

private theorem tk_cfg0_smul {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) :
    π • (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) =
      ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ := by
  refine tk_cfg_ext ?_ ?_ ?_ ?_ ?_
  · rw [Cfg.smul_toTbl]; exact Tbl.smul_nil π
  · rw [Cfg.smul_pool, FMap.smul_empty]
  · rw [Cfg.smul_tok, FMap.smul_empty]
  · rw [Cfg.smul_out, FMap.smul_empty]
  · show π • (emp : Part 𝔸 W Fml) = emp
    exact NomSepAlg.smul_emp π

private theorem FwdAtW.tk_rest0 {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {g : Part 𝔸 W Fml} {sn : Finset 𝔸}
    (hx : x = LzSt.start S Y g x.env sn) :
    r.2.2.1 = ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ := by
  have hθ : ∀ ρ : Cfg 𝔸 S W Fml Y,
      θ • ρ = ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ →
      ρ = ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ := by
    intro ρ h
    have := congrArg (fun c => θ⁻¹ • c) h
    simp only [inv_smul_smul] at this
    rw [this, tk_cfg0_smul]
  apply hθ
  have hP := hat.rest
  rw [hx] at hP
  obtain ⟨hpool, htok, hout, r₀, ph, hj1, hj2, hj3⟩ := hP
  have hj1' : Join r₀ (emp : Part 𝔸 W Fml) emp := hj1
  have hr₀ : r₀ = emp := join_func (join_emp r₀) hj1'
  have hph : ph = emp := by
    have hemp : ∀ (P : 𝔸 → Prop) [DecidablePred P],
        ((LzSt.start S Y g x.env sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)).pool.th.dom.filter
          P) = ∅ := by
      intro P _; simp [LzSt.start, Tbl.nil, FMap.empty]
    rw [hemp] at hj2
    exact BigJoin.func hj2 BigJoin.empty
  rw [hr₀, hph, NomSepAlg.smul_emp] at hj3
  refine tk_cfg_ext ?_ ?_ ?_ ?_ ?_
  · rw [Cfg.smul_toTbl, hat.restTbl, Tbl.smul_nil]
  · rw [hpool]; simp [LzSt.start]
  · rw [htok]; simp [LzSt.start]
  · rw [hout]; simp [LzSt.start]
  · exact join_func hj3 (join_emp _)

private theorem FwdAtW.tk_prod0 {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {g : Part 𝔸 W Fml} {sn : Finset 𝔸}
    (hx : x = LzSt.start S Y g x.env sn) :
    θ • r.2.2.2.1 = (SSA.SC.Pool.Env.liberal M sem E F).part x.env := by
  have h1 := hat.tk_prodR
  rw [FwdAtW.tk_rest0 hat hx, tk_cfg0_smul] at h1
  have h2 : BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).part
      ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots
      ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) := by
    have hs : (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots =
        insert .rest (insert .env ∅) := by
      simp [Cfg.slots, Tbl.nil, FMap.empty]
    rw [hs]
    have h3 : BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
        Cfg 𝔸 S W Fml Y).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) (insert Slot.env ∅)
        ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) :=
      BigJoin.insert (r := emp) (Finset.notMem_empty _) BigJoin.empty (join_emp _)
    exact BigJoin.insert (r := (SSA.SC.Pool.Env.liberal M sem E F).part x.env) (by simp) h3
      (join_comm (join_emp _))
  exact BigJoin.func h1 h2

theorem FwdAtW.proof_tkn_real_sub {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    tkn (θ • r.2.2.2.1) ⊆ tkn x.prod := by
  rcases h.phase with ⟨-, g, sn, hx, hg, -⟩ | ⟨-, -, hI⟩
  · rw [FwdAtW.tk_prod0 h hx, ← hg]
    have e : x.prod = g := congrArg SSA.V2a3fbcd1.SC.Pool.LzSt.prod hx
    rw [e]
  · have hpOk : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
      hI.prodOk
    have hfix : ∀ a ∈ tkn x.prod, bdPerm pre a = a := fun a ha =>
      h.proph.fix (tkn_subset_of_supports hI.seenProd ha) (Finset.disjoint_left.1 hI.tkWait ha)
    have hmapT : ∀ T ⊆ tkn x.prod, T.map (bdPerm pre).toEmbedding ⊆ tkn x.prod := by
      intro T hT v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
      show bdPerm pre a ∈ tkn x.prod
      rw [hfix a (hT ha)]; exact hT ha
    have hP := Cfg.prod_smul (bdPerm pre) hpOk
    rw [← Cfg.slots_smul] at hP
    have hπslot : ∀ i ∈ (bdPerm pre • x.pool).slots,
        tkn ((bdPerm pre • x.pool).part (bdPerm pre • (SSA.SC.Pool.Env.liberal M sem E F).part x.env) i) ⊆
          tkn x.prod := by
      intro i hi
      have := tk_slot_sub hP hi
      rw [tkn_smul] at this
      exact this.trans (hmapT _ subset_rfl)
    obtain ⟨hpool, htok, hout, r₀, ph, hr₀, hph, hrest⟩ := h.rest
    have hrt : (θ • r.2.2.1).toTbl = Tbl.nil := by
      rw [Cfg.smul_toTbl, h.restTbl, Tbl.smul_nil]
    refine tk_bigJoin_sub h.tk_prodR fun i hi => ?_
    cases i with
    | thr t =>
      have hi' : Slot.thr t ∈ (bdPerm pre • x.pool).slots := by
        rw [Cfg.thr_mem_slots] at hi ⊢; rw [← hpool]; exact hi
      have e : (θ • r.2.2.1).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.thr t) =
          (bdPerm pre • x.pool).part (bdPerm pre • (SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.thr t) := by
        simp only [Cfg.part, hpool]
      rw [e]; exact hπslot _ hi'
    | tok t =>
      have hi' : Slot.tok t ∈ (bdPerm pre • x.pool).slots := by
        rw [Cfg.tok_mem_slots] at hi ⊢; rw [← htok]; exact hi
      have e : (θ • r.2.2.1).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.tok t) =
          (bdPerm pre • x.pool).part (bdPerm pre • (SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.tok t) := by
        simp only [Cfg.part, Cfg.tokPart, htok]
      rw [e]; exact hπslot _ hi'
    | out t =>
      have hi' : Slot.out t ∈ (bdPerm pre • x.pool).slots := by
        rw [Cfg.out_mem_slots] at hi ⊢; rw [← hout]; exact hi
      have e : (θ • r.2.2.1).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.out t) =
          (bdPerm pre • x.pool).part (bdPerm pre • (SSA.SC.Pool.Env.liberal M sem E F).part x.env) (.out t) := by
        simp only [Cfg.part, hout]
      rw [e]; exact hπslot _ hi'
    | lock ℓ =>
      exfalso
      rw [Cfg.lock_mem_slots] at hi
      have e : (θ • r.2.2.1).lk = Tbl.nil.lk := congrArg Tbl.lk hrt
      rw [e] at hi
      simp [Tbl.nil, FMap.empty] at hi
    | ent a =>
      exfalso
      rw [Cfg.ent_mem_slots] at hi
      have e : (θ • r.2.2.1).th = Tbl.nil.th := congrArg Tbl.th hrt
      rw [e] at hi
      simp [Tbl.nil, FMap.empty] at hi
    | rest =>
      show tkn (θ • r.2.2.1).rest ⊆ _
      rw [tkn_join hrest, tkn_smul, tkn_smul]
      refine Finset.union_subset (hmapT _ ?_) (hmapT _ ?_)
      · exact (tkn_subset_of_join hr₀).trans (tk_slot_sub (i := Slot.rest) hpOk Cfg.rest_mem_slots)
      · refine tk_bigJoin_sub hph fun a ha => ?_
        have ha' : a ∈ x.pool.th.dom := (Finset.mem_filter.1 ha).1
        have hs := tk_slot_sub (f := x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
          (i := Slot.ent a) hpOk (Cfg.ent_mem_slots.2 ha')
        exact hs
    | env =>
      have hs := tk_slot_sub (f := x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
        (i := Slot.env) hpOk Cfg.env_mem_slots
      exact hs

private def TkEntTok : SSA.Pool.Lbl 𝔸 W Fml → Part 𝔸 W Fml → Prop
  | .stop a _, g => ∃ g₁ Q, Join g₁ (runTok W a Q) g
  | .join a _, g => ∃ p₀ Q, Join p₀ (hdl W a Q) g
  | .detach a, g => ∃ p₀ Q, Join p₀ (hdl W a Q) g
  | .acquire ℓ _, g => ∃ p₀ cl, Join p₀ (cell W ℓ cl) g
  | .destroy ℓ _, g => ∃ p₀ cl, Join p₀ (cell W ℓ cl) g
  | .release ℓ _, g => ∃ p₀ cl, cl.held = true ∧ Join p₀ (cell W ℓ cl) g
  | _, _ => True

private theorem _root_.SSA.Pool.EAct.tk_entTok {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {lb : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g lb T' g') : TkEntTok lb g := by
  cases h with
  | fork a Q hact hj => trivial
  | stop a Q pq hj ht hact => exact ⟨_, Q, hj⟩
  | gone a Q pq hj ht hq => exact ⟨_, Q, hj⟩
  | node hpl hact =>
    cases hact with
    | fork => exact hpl.elim
    | stop => exact hpl.elim
    | join a Q pq hj ht hj' => exact ⟨_, Q, hj⟩
    | detach a Q e hj hemp ht he => exact ⟨_, Q, hj⟩
    | newlock ℓ R pR hP hn hR hj hj' => trivial
    | acquire ℓ cl r hheld hj ht hj₁ hj' => exact ⟨_, cl, hj⟩
    | release ℓ cl pR hheld hj ht hR hj₁ hj' => exact ⟨_, cl, hheld, hj⟩
    | destroy ℓ R r hj ht hj' => exact ⟨_, _, hj⟩

private theorem TkEntTok.mem {g : Part 𝔸 W Fml} {lb : SSA.Pool.Lbl 𝔸 W Fml} (h : TkEntTok lb g)
    (hm : lb.made = ∅) : (SSA.V292a0645.SC.Pool.Lbl.ent lb) ∈ tkn g := by
  cases lb with
  | fork a Q => simp [Lbl.made] at hm
  | newlock ℓ R r => simp [Lbl.made] at hm
  | stop a p =>
    obtain ⟨g₁, Q, hj⟩ := h; exact SSA.SC.Pool.tk_subset_right hj (by simp; rfl)
  | join a p =>
    obtain ⟨g₁, Q, hj⟩ := h; exact SSA.SC.Pool.tk_subset_right hj (by simp; rfl)
  | detach a =>
    obtain ⟨g₁, Q, hj⟩ := h; exact SSA.SC.Pool.tk_subset_right hj (by simp; rfl)
  | acquire ℓ r =>
    obtain ⟨g₁, Q, hj⟩ := h; exact SSA.SC.Pool.tk_subset_right hj (by simp; rfl)
  | destroy ℓ r =>
    obtain ⟨g₁, Q, hj⟩ := h; exact SSA.SC.Pool.tk_subset_right hj (by simp; rfl)
  | release ℓ r =>
    obtain ⟨g₁, Q, -, hj⟩ := h; exact SSA.SC.Pool.tk_subset_right hj (by simp; rfl)

theorem FwdAtW.proof_tkFreeR {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint (tkn (θ • r.2.2.2.1)) x.env.free :=
  Finset.disjoint_of_subset_left h.proof_tkn_real_sub h.tkFree

theorem FwdAtW.proof_node_notFree {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {lb : SSA.Pool.Lbl 𝔸 W Fml}
    {σr' : Cfg 𝔸 S W Fml Zr} {g' : Part 𝔸 W Fml}
    (hmv : Move sem r.2.1 r.2.2.2.1 (.node lb) σr' g') (hmade : lb.made = ∅) :
    θ (SSA.V292a0645.SC.Pool.Lbl.ent lb) ∉ x.env.free := by
  have hmem : (SSA.V292a0645.SC.Pool.Lbl.ent lb) ∈ tkn r.2.2.2.1 := by
    cases hmv with
    | node hact _ => exact TkEntTok.mem (EAct.tk_entTok hact) hmade
  have h2 : θ (SSA.V292a0645.SC.Pool.Lbl.ent lb) ∈ tkn (θ • r.2.2.2.1) := by
    rw [tkn_smul]; exact Finset.mem_map_of_mem _ hmem
  exact Finset.disjoint_left.1 h.proof_tkFreeR h2

theorem FwdAtW.proof_heapRel
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    HeapRel (θ • r.2.1) (θ • r.2.2.2.1) l.2.1 (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
  have hrt : (θ • r.2.2.1).toTbl = Tbl.nil := by
    rw [Cfg.smul_toTbl, h.restTbl, Tbl.smul_nil]
  rcases h.phase with ⟨-, g, sn, hx, hg, -⟩ | ⟨-, -, hI⟩
  · have hpre : pre = [] := by
      cases pre with
      | nil => rfl
      | cons b L =>
        exfalso
        have hw := h.proph.wait b List.mem_cons_self
        rw [hx] at hw
        simp [LzSt.start] at hw
    subst hpre
    have hga : θ • r.2.2.2.1 = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
      rw [FwdAtW.tk_prod0 h hx, ← hg]
      have e : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) = (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y g x.env sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) := congrArg SSA.Ve2a996fe.SC.Pool.LzSt.shown hx
      rw [e, SSA.Ve2a996fe.SC.Pool.LzSt.shown_start]
    have htb := h.tbl
    rw [hx] at htb
    obtain ⟨hlk0, hth0⟩ := htb
    have hb : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
    have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
    have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
    have hlk : (θ • r.2.1).lk = l.2.1.lk := by
      refine FMap.ext_val (funext fun ℓ => ?_)
      have := hlk0 ℓ
      simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he1,
        Finset.notMem_empty, or_false, ite_false] at this
      exact this
    have hth : (θ • r.2.1).th = l.2.1.th := by
      refine FMap.ext_val (funext fun a => ?_)
      have := hth0 a
      simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he2,
        Finset.notMem_empty, or_false, ite_false] at this
      exact this
    have hR := h.round
    have hpd : (θ • r.2.1).pool.dom = l.2.1.pool.dom := by
      ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]
      cases (θ • r.2.1).pool.val t <;> simp
    have hod : (θ • r.2.1).out.dom = l.2.1.out.dom := by
      ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]
      cases (θ • r.2.1).out.val t <;> simp
    have hsl : (θ • r.2.1).slots = l.2.1.slots := by
      unfold Cfg.slots; rw [hpd, hod, hlk, hth, hR.tok]
    intro A _ er el her hel hh z hj
    rw [hsl] at her
    have hee : er = el := BigJoin.func (her.congr fun i hi => by
      have hi' : slotTblEnv i = true := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
      cases i with
      | thr t => simp [slotTblEnv] at hi'
      | tok t => simp [slotTblEnv] at hi'
      | lock ℓ => simp only [Cfg.part, hlk]
      | ent a => simp only [Cfg.part, hth]
      | out t => simp [slotTblEnv] at hi'
      | rest => simp [slotTblEnv] at hi'
      | env => exact hga) hel
    exact ⟨z, hee ▸ hj⟩
  · have H' := H.back
    exact fwdHeapInv E own G F H'.valSwap H'.ownEq H'.ownSupp pre gh l.1 x
      (θ • r.2.1) l.2.1 (θ • r.2.2.1) (θ • r.2.2.2.1) h.proph h.rest h.tbl hrt hI h.tk_prodR

end

end SSA.Vf590ad4c.SC.Pool
