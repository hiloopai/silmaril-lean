module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdThr.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStepNew.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStepSkel.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrForkA.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftf_fork_prod
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t a : 𝔸}
    {e c₁ c₂ : Tree (thrSigF 𝔸 Fml S).R X} {p pc pp pp' : Part 𝔸 W Fml} {Q : Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (e, p))
    (hsplit : Join pc pp p) (hap : a ∉ σ.pool.dom) (hth : σ.th.val a = none)
    (hjh : Join pp (hdl W a Q) pp') (hzh : a ∉ z.2.1.dom) (hzr : a ∉ z.2.2.2.dom) :
    BigJoin (((((σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t c₂
        pp').setTok a Q).part g)
      ((((σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t c₂ pp').setTok a
        Q).slots
      ((z.1, z.2.1.insert a ⟨Q⟩, z.2.2.1, z.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have has : Slot.thr a ∉ σ.slots := fun h => hap (Cfg.thr_mem_slots.1 h)
  have hta : t ≠ a := fun e => hap (e ▸ htm)
  have hes : Slot.ent a ∉ σ.slots := fun h =>
    (FMap.not_mem_dom_iff.2 hth) (Cfg.ent_mem_slots.1 h)
  have hks : Slot.tok a ∉ σ.slots := fun hm => by
    have hm' : a ∈ σ.tok.dom := Cfg.tok_mem_slots.1 hm
    obtain ⟨Q', hQ'⟩ := FMap.mem_dom_iff.1 hm'
    obtain ⟨r, -, hr⟩ := hz.take hm
    rw [Cfg.part_tok_of hQ'] at hr
    exact hzr (FMap.mem_dom_of_eq_some (runTok_sub ⟨r, join_comm hr⟩))
  obtain ⟨E, hE, hpE⟩ := hz.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨E', hE', hpp⟩ := join_assoc (join_comm hsplit) hpE
  obtain ⟨y, hy, hyE⟩ := join_xchg hpp (join_hdl_of_not_mem Q hzh)
  obtain rfl := join_func hjh hy
  -- the child
  have h1 := BigJoin.put (f := σ.part g) (i := Slot.thr a) (y := pc)
    (fun h => has (Finset.mem_of_mem_erase h)) hE hE'
  -- the entry of the child
  have h2 := BigJoin.put (i := Slot.ent a) (y := ((Q, .running) : Fml × ThrE (Part 𝔸 W Fml)).2.part)
    (by
      rw [Finset.mem_insert, not_or]
      exact ⟨(fun h => by cases h), fun h => hes (Finset.mem_of_mem_erase h)⟩)
    h1 (join_comm (join_emp E'))
  -- the parent, with the handle
  have hts₃ : Slot.thr t ∈ insert (Slot.ent a) (insert (Slot.thr a) σ.slots) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hts)
  have he₃ : (insert (Slot.ent a) (insert (Slot.thr a) σ.slots)).erase (Slot.thr t) =
      insert (Slot.ent a) (insert (Slot.thr a) (σ.slots.erase (Slot.thr t))) := by
    rw [Finset.erase_insert_of_ne (fun h => by cases h),
      Finset.erase_insert_of_ne (fun h => hta (by cases h; rfl))]
  have h3 := BigJoin.replace (i := Slot.thr t) (y := pp') hts₃ (by rw [he₃]; exact h2) hyE
  -- the run token of the child
  have hks₃ : Slot.tok a ∉ insert (Slot.ent a) (insert (Slot.thr a) σ.slots) := by
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨(fun h => by cases h), (fun h => by cases h), hks⟩
  have h4 := BigJoin.put (i := Slot.tok a) (y := runTok W a Q) hks₃ h3
    (join_comm (join_runTok_of_not_mem Q hzr))
  have e1 : (σ.setThr a c₁ pc).withTbl (σ.toTbl.thIns a (Q, .running)) =
      (σ.setThr a c₁ pc).withTbl ((σ.setThr a c₁ pc).toTbl.thIns a (Q, .running)) := rfl
  rw [e1, Cfg.part_setTok, Cfg.slots_setTok, Cfg.part_setThr, Cfg.slots_setThr, Cfg.part_thIns,
    Cfg.slots_thIns, Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem hts₃]
  exact h4

theorem proof_ftf_strip_fork {z : Part 𝔸 W Fml} {P : Finset 𝔸} {a : 𝔸} {h r : Excl Fml}
    (ha : a ∉ tkn z) :
    stripTok (P ∪ {a}) ((z.1, z.2.1.insert a h, z.2.2.1, z.2.2.2.insert a r) : Part 𝔸 W Fml) =
      stripTok P z := by
  have hm : a ∈ P ∪ {a} := Finset.mem_union_right _ (Finset.mem_singleton_self a)
  have e1 : stripTok (P ∪ {a}) ((z.1, z.2.1.insert a h, z.2.2.1, z.2.2.2.insert a r) :
      Part 𝔸 W Fml) = stripTok (P ∪ {a}) z := by
    simp only [stripTok]
    rw [FMap.without_insert _ hm, FMap.without_insert _ hm]
  rw [e1]
  exact stripTok_union_fresh (Finset.disjoint_singleton_right.2 ha)

theorem proof_ftf_shown_eq
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {B : Finset 𝔸}
    (hlk : x'.pool.lk = x.pool.lk) (hpriv : x'.priv = x.priv ∪ B)
    (hB : Disjoint B x.pool.lk.dom)
    (hst : stripTok x'.priv x'.prod = stripTok x.priv x.prod) : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
  simp only [SSA.Ve2a996fe.SC.Pool.LzSt.shown]
  rw [hst, hlk]
  congr 1
  rw [hpriv]
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun h => h2 (Or.inl h)⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun h => h.elim h2 (fun hb => Finset.disjoint_left.1 hB hb h1)⟩, h3⟩

theorem proof_ftf_lazy_own_move {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl B N : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {acc : Bool} {zl : Part 𝔸 W Fml}
    (hmv : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs x B N .quiet x')
    (hacc : acc = true → F x.env.env) (hN : N ⊆ x'.seen)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x)) (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') := by
  refine EMove.mk (l := (.quiet : MvLbl 𝔸 W Fml Z)) (B := B) ?_ ?_ (Move.quiet ?_) ?_ hd
  · exact hFl
  · show (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move x B N .quiet acc x'
    exact ⟨Or.inl ⟨hmv, hacc, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, hN, fun a p h => by cases h⟩
  · show (SSA.Ve2a996fe.SC.Pool.LzSt.shown x').2 = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x).2
    rw [hsh]
  · show Fits sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x')
    rw [hsh]
    exact ⟨zl, hFl⟩

theorem proof_ftf_backTbl_update_at
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {Pc : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x x₁ : LzSt 𝔸 S W Fml Y Q}
    {σ' σ'' : Cfg 𝔸 S W Fml Y} {ℓ : 𝔸}
    (h : BackTbl ρ Pc σ x σ') (hℓ : ρ ℓ = ℓ)
    (hlk : ∀ n, n ≠ ℓ → x₁.pool.lk.val n = x.pool.lk.val n)
    (hth : ∀ n, n ≠ ℓ → x₁.pool.th.val n = x.pool.th.val n)
    (hpr : ∀ n, n ≠ ℓ → (n ∈ x₁.priv ↔ n ∈ x.priv))
    (hpl : ∀ n, n ≠ ℓ → (n ∈ x₁.park.2.2.1.dom ↔ n ∈ x.park.2.2.1.dom))
    (hph : ∀ n, n ≠ ℓ → (n ∈ x₁.park.2.1.dom ↔ n ∈ x.park.2.1.dom))
    (hlk' : ∀ n, n ≠ ℓ → σ''.lk.val n = σ'.lk.val n)
    (hth' : ∀ n, n ≠ ℓ → σ''.th.val n = σ'.th.val n)
    (hatl : σ''.lk.val ℓ =
      match (ρ • x₁.pool).lk.val ℓ with
      | some e => if ℓ ∈ x₁.priv ∨ e.2.isHeld = false then some e else σ.lk.val ℓ
      | none => if ℓ ∈ Pc ∨ ℓ ∈ x₁.park.2.2.1.dom then none else σ.lk.val ℓ)
    (hatt : σ''.th.val ℓ =
      if ℓ ∈ (ρ • x₁.pool).th.dom then
        (if ℓ ∈ x₁.priv ∨ ℓ ∈ σ.th.dom then (ρ • x₁.pool).th.val ℓ else none)
      else if ℓ ∈ Pc ∨ ℓ ∈ x₁.park.2.1.dom then none else σ.th.val ℓ) :
    BackTbl ρ Pc σ x₁ σ'' := by
  have key : ∀ n, n ≠ ℓ → ρ⁻¹ n ≠ ℓ := fun n hn e => hn (by
    have : ρ (ρ⁻¹ n) = ρ ℓ := by rw [e]
    rwa [FinPerm.apply_inv_self, hℓ] at this)
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases hn : n = ℓ
    · subst hn; exact hatl
    have e1 : (ρ • x₁.pool).lk.val n = (ρ • x.pool).lk.val n := by
      show (ρ • x₁.pool.lk).val n = (ρ • x.pool.lk).val n
      rw [FMap.smul_val, FMap.smul_val, hlk _ (key n hn)]
    rw [hlk' n hn, h.lk n, e1]
    cases (ρ • x.pool).lk.val n with
    | some e => simp only [hpr n hn]
    | none => simp only [hpl n hn]
  · by_cases hn : n = ℓ
    · subst hn; exact hatt
    have e1 : (ρ • x₁.pool).th.val n = (ρ • x.pool).th.val n := by
      show (ρ • x₁.pool.th).val n = (ρ • x.pool.th).val n
      rw [FMap.smul_val, FMap.smul_val, hth _ (key n hn)]
    have e2 : n ∈ (ρ • x₁.pool).th.dom ↔ n ∈ (ρ • x.pool).th.dom := by
      rw [FMap.hdom, FMap.hdom, e1]
    rw [hth' n hn, h.th n]
    simp only [e1, e2, hpr n hn, hph n hn]

theorem proof_ftf_fwdAt_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s₁ : 𝔸}
    {B' N' : Finset 𝔸}
    (hat : SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr q.2.1 z)
    (hrm : (Env.goOn M sem E F d).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hF : Fits sem σr' q'.2.1)
    (hB : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (hFl : FitsAt sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) zl)
    (hkind : OwnKind x.pool x.priv s₁ T₁ k₀)
    (hst : Step M sem (x.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) s₁ B' N' σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      x.pool.pool.val s₁ ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join x.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
      (σ₂'.setRest r').slots g₁')
    (hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₀)
    (hx' : x' = ⟨σ₂'.setRest r', g₁', x.env, x.wait, x.priv ∪ B', x.bound, x.seen ∪ B', k'⟩)
    (hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x') = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x))
    (hacc : acc = true → F x.env.env) (hN' : N' ⊆ x.seen ∪ B')
    (hd : Disjoint B' (Dl ∪ supp (𝔸 := 𝔸) zl.1))
    (hpool : q.1.pool ≠ FMap.empty) (hpool' : q'.1.pool ≠ FMap.empty)
    (hout' : σr'.out = FMap.empty) (hrestOut : q'.1.out = FMap.empty)
    (henv : q'.2.2 = q.2.2)
    (s' : Finset 𝔸) (hs'D : s' ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1)
    (hs'σ : Supports (↑s' : Set 𝔸) σr') (hs'q : Supports (↑s' : Set 𝔸) q')
    (hs'θ : ∀ a ∈ s', θ a ∈ Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ • σr') σl)
    (hproph : Proph pre x')
    (hrest : BackPool (bdPerm pre) σl x' (θ • q'.1))
    (htbl : BackTbl (bdPerm pre) ∅ σl x' ((θ • q'.1).withTbl (θ • σr').toTbl))
    (hrestTbl : q'.1.toTbl = Tbl.nil)
    (hdirty : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x'.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x'.priv ∧
        x'.pool.lk.val ℓ' = some (R', .free p')) ∨
      ¬ Disjoint (tkn p) (tkn x'.park))
    (hdirtyTh : ∀ (a : 𝔸) (Q : Fml) (p : Part 𝔸 W Fml),
      x'.pool.th.val a = some (Q, .stopped p) → a ∉ x'.priv →
      ¬ Disjoint (MvLbl.node (.stop a p) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free))
    (hprodR : BigJoin (q'.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part q'.2.2)) q'.1.slots q'.2.1)
    (htk : Disjoint (tkn g₁') x.env.free) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move (Dl, σl, Sum.inl x) acc
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') ∧
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x' (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q')
      (Dl ∪ N' ∪ supp (𝔸 := 𝔸) zl.1, σl, Sum.inl x') := by
  subst hx'
  have hmove := proof_ftf_lazy_own_move (M := M) (G := G) (Rs := Rs) (F := F) (Dl := Dl) (σl := σl)
    (LzThr.own hkind hst hna hj hjk hprod (congrArg Prod.snd hsh) hsup) hacc hN' hsh hFl hd
  obtain ⟨s, hsD, hsσ, hsq, hsθ⟩ := hat.names
  have hDD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hDl : Dl ⊆ Dl ∪ N' ∪ supp zl.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hxs : Supports (↑Dl : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hat.knownL.state
  have hrmv : (sys M sem (Env.goOn M sem E F d)).move (D, σr, q) acc
      (D ∪ N ∪ supp z.1, σr', q') := EMove.mk hfit hrm hMv hF hB
  refine ⟨hmove, ?_⟩
  exact
    { fixG := hat.fixG
      names := ⟨s ∪ s', Finset.union_subset (hsD.trans hDD) hs'D,
        hs'σ.mono (Finset.coe_subset.2 Finset.subset_union_right),
        hs'q.mono (Finset.coe_subset.2 Finset.subset_union_right),
        fun a ha => (Finset.mem_union.1 ha).elim (fun h => hDl (hsθ a h)) (hs'θ a)⟩
      restOut := hrestOut
      gKnown := hat.gKnown.trans hDD
      st := rfl
      env := by
        show x.env = θ • q'.2.2
        rw [henv]
        exact hat.env
      round := hround
      proph := hproph
      every := hat.every
      rest := hrest
      tbl := htbl
      restTbl := hrestTbl
      dirty := hdirty
      dirtyTh := hdirtyTh
      prodR := hprodR
      phase := by
        rcases hat.phase with ⟨hp, -⟩ | ⟨-, ho, hI⟩
        · exact absurd hp hpool
        refine Or.inr ⟨hpool', hout', ?_⟩
        have hσo : σl.out = FMap.empty := (RoundPool.out_empty hat.round) ho
        exact SSA.V30ccd958.SC.Pool.backInv_thr_own (F := F) (y := (LzSt.noFree x)) H.back hkind hst hna hj hjk hprod
          (congrArg Prod.snd hsh) hsup hI hat.knownL.pool (supports_noFree hxs) hFl
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (Move.quiet (congrArg Prod.snd hsh)) hd hσo hσo rfl rfl
      libFree := hat.libFree
      tkFree := htk
      gFree := hat.gFree
      knownL := Known.move hat.knownL hmove
      knownR := Known.move hat.knownR hrmv
      fitL := by
        show Fits sem σl (SSA.Ve2a996fe.SC.Pool.LzSt.shown _)
        rw [hsh]
        exact ⟨zl, hFl⟩
      fitR := hF }

end SSA.Vf0941925.SC.Pool
