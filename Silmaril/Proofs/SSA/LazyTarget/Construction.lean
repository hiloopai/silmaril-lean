module

public import Silmaril.SSA.LazyTarget.Defs
import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyBackLem.Thms

/- Independent Silmaril proof (2026-12-17) for the initial target of (S6) in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15.
   SC/Thread/PoolLazyBack at 4648594c6300d96144a76f874f32d20dd76526cc.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4648594c.SC.Pool.Entry.Proofs

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (stripTok stripTok_empty markHeld_empty LibSt)
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X Y Z : Type u}

section Hidden

variable {β : Type u}

/-- At the old private keys take the unstripped cell, elsewhere take the new product. -/
def restore (P : Finset 𝔸) (old joined : FMap 𝔸 β) : FMap 𝔸 β :=
  ⟨(old.dom ∩ P) ∪ (joined.dom \ P), fun a => if a ∈ P then old.val a else joined.val a,
    fun a => by by_cases h : a ∈ P <;> simp [h, FMap.hdom]⟩

variable [Infinite 𝔸]

theorem restore_join [NomCell 𝔸 β] {P : Finset 𝔸} {old more z : FMap 𝔸 β}
    (h : Join (old.without P) more z) (ha : Disjoint more.dom P) :
    Join old more (restore P old z) ∧ (restore P old z).without P = z := by
  have absent : ∀ a ∈ P, more.val a = none := by
    intro a hh
    by_contra e
    exact Finset.disjoint_left.mp ha ((more.hdom a).mpr e) hh
  constructor
  · refine FMap.join_iff.mpr fun a => ?_
    by_cases e : a ∈ P
    · simpa only [restore, ite_eq_left e, absent a e] using OJoin.none_right (old.val a)
    · simpa only [restore, FMap.without, ite_eq_right e] using FMap.join_iff.mp h a
  · apply FMap.ext_val
    funext a
    by_cases e : a ∈ P
    · have hx := (FMap.join_iff.mp h a).eq_none_iff
      symm
      simpa [FMap.without, e, absent a e] using hx
    · simp only [FMap.without, restore, ite_eq_right e]

variable [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

theorem unstrip {P : Finset 𝔸} {old more z : Part 𝔸 W Fml}
    (h : Join (stripTok P old) more z) (ha : Disjoint (tkn more) P) :
    ∃ w, Join old more w ∧ stripTok P w = z := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := part_join_iff.mp h
  obtain ⟨⟨ha, hb⟩, hc⟩ := (by simpa only [tkn, Finset.disjoint_union_left] using ha :
    (Disjoint more.2.1.dom P ∧ Disjoint more.2.2.1.dom P) ∧ Disjoint more.2.2.2.dom P)
  obtain ⟨j, e⟩ := restore_join h₁ ha
  obtain ⟨k, f⟩ := restore_join h₂ hb
  obtain ⟨l, g⟩ := restore_join h₃ hc
  refine ⟨(z.1, restore P old.2.1 z.2.1, restore P old.2.2.1 z.2.2.1, restore P old.2.2.2 z.2.2.2),
    part_join_iff.mpr ⟨h₀, j, k, l⟩, ?_⟩
  simp only [stripTok, e, f, g, Prod.mk.eta]

end Hidden

/-! The thread and run-token slots move with the peers. Tables stay where
they were. The only outbox that can carry results is the old observer's. -/

section Slots

def moving (σ : Cfg 𝔸 S W Fml X) : Finset (Slot 𝔸) :=
  σ.pool.dom.image .thr ∪ σ.tok.dom.image .tok

def fixed (σ : Cfg 𝔸 S W Fml X) : Finset (Slot 𝔸) :=
  σ.lk.dom.image .lock ∪ σ.th.dom.image .ent ∪ σ.out.dom.image .out

theorem apart (σ : Cfg 𝔸 S W Fml X) : Disjoint (moving σ) (fixed σ) := by
  refine Finset.disjoint_left.mpr fun i => ?_
  cases i <;> simp [moving, fixed]

theorem core_eq (σ : Cfg 𝔸 S W Fml X) : σ.core = moving σ ∪ fixed σ := by
  ext i
  cases i <;> simp [Cfg.core, moving, fixed]

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

def Peers (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) : Prop :=
  ∃ c, BigJoin (σ.part emp) (moving σ) c ∧ Join σ.rest c r

def Store (σ : Cfg 𝔸 S W Fml X) (t : Part 𝔸 W Fml) : Prop :=
  BigJoin (σ.part emp) (fixed σ) t

theorem core_part (σ : Cfg 𝔸 S W Fml X) (g g' : Part 𝔸 W Fml) (i : Slot 𝔸) (hi : i ∈ σ.core) :
    σ.part g i = σ.part g' i := by
  cases i <;> first | rfl | exact (Cfg.env_not_mem_core hi).elim

theorem components {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} :
    BigJoin (σ.part g) σ.slots z ↔
      ∃ r t w, Peers σ r ∧ Store σ t ∧ Join g r w ∧ Join w t z := by
  rw [Cfg.prod_iff]
  constructor
  · rintro ⟨x, y, hx, hr, hz⟩
    have hc := hx.congr (core_part σ g emp)
    rw [core_eq] at hc
    obtain ⟨a, t, ha, ht, hat⟩ := BigJoin.split (apart σ) hc
    obtain ⟨r, hrc, hrt⟩ := join_assoc' hr hat
    obtain ⟨w, hgr, hwt⟩ := join_assoc' hz hrt
    exact ⟨r, t, w, ⟨a, ha, hrc⟩, ht, hgr, hwt⟩
  · rintro ⟨r, t, w, ⟨a, ha, hra⟩, ht, hgr, hwt⟩
    obtain ⟨y, hrt, hz⟩ := join_assoc hgr hwt
    obtain ⟨x, hax, hr⟩ := join_assoc hra hrt
    have hc := BigJoin.union (apart σ) ha ht hax
    rw [← core_eq] at hc
    exact ⟨x, y, hc.congr (core_part σ emp g), hr, hz⟩

theorem Peers.withTbl {σ : Cfg 𝔸 S W Fml X} {r : Part 𝔸 W Fml} (h : Peers σ r)
    (T : Tbl 𝔸 W Fml) : Peers (σ.withTbl T) r := by
  obtain ⟨a, ha, hr⟩ := h
  refine ⟨a, ha.congr fun i hi => ?_, hr⟩
  cases i <;> first | rfl | simp [moving] at hi

theorem Store.transfer {σ : Cfg 𝔸 S W Fml X} {τ : Cfg 𝔸 S W Fml Y} {r : Part 𝔸 W Fml}
    (h : Store σ r) (hout : σ.out = FMap.empty) (hnew : τ.out = FMap.empty)
    (he : τ.toTbl = σ.toTbl) : Store τ r := by
  have hl : τ.lk = σ.lk := congrArg Tbl.lk he
  have ht : τ.th = σ.th := congrArg Tbl.th he
  have hf : fixed τ = fixed σ := by simp [fixed, hl, ht, hnew, hout]
  unfold Store at h ⊢
  rw [hf]
  refine h.congr fun i hi => ?_
  cases i <;> simp [fixed, hout] at hi <;> simp [Cfg.part, hl, ht]

theorem Store.empty {σ : Cfg 𝔸 S W Fml X} (ht : σ.toTbl = Tbl.nil) (ho : σ.out = FMap.empty) :
    Store σ emp := by
  have hl : σ.lk = FMap.empty := congrArg Tbl.lk ht
  have hh : σ.th = FMap.empty := congrArg Tbl.th ht
  simp only [Store, fixed, hl, hh, ho]
  simpa using (BigJoin.empty (f := σ.part emp))

theorem withoutTable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (ht : σ.toTbl = Tbl.nil) (ho : σ.out = FMap.empty)
    (hp : BigJoin (σ.part g) σ.slots z) : ∃ r, Peers σ r ∧ Join g r z := by
  obtain ⟨r, t, w, hr, hta, hw, hz⟩ := components.mp hp
  obtain rfl := BigJoin.func hta (Store.empty ht ho)
  exact ⟨r, hr, (join_func (join_emp w) hz) ▸ hw⟩

end Slots

section Combine

def overlay {α β : Type u} (l : FMap 𝔸 α) (r : FMap 𝔸 β) (f : β → α) : FMap 𝔸 α :=
  ⟨l.dom ∪ r.dom, fun a => (l.val a).orElse fun _ => (r.val a).map f, fun a => by
    rw [Finset.mem_union, l.hdom, r.hdom]
    cases l.val a <;> cases r.val a <;> simp⟩

theorem overlay_left {α β : Type u} (l : FMap 𝔸 α) (r : FMap 𝔸 β) (f : β → α)
    {a : 𝔸} (h : a ∈ l.dom) : (overlay l r f).val a = l.val a := by
  obtain ⟨x, e⟩ := FMap.mem_dom_iff.mp h
  simp [overlay, e]

theorem overlay_right {α β : Type u} (l : FMap 𝔸 α) (r : FMap 𝔸 β) (f : β → α)
    (hd : Disjoint l.dom r.dom) {a : 𝔸} (h : a ∈ r.dom) : (overlay l r f).val a = (r.val a).map f := by
  have he : l.val a = none := by
    by_contra he
    exact Finset.disjoint_left.mp hd ((l.hdom a).mpr he) h
  simp [overlay, he]

def merge (fz : Z → Y) (o : Cfg 𝔸 S W Fml Y) (σ : Cfg 𝔸 S W Fml Z) (r : Part 𝔸 W Fml) :
    Cfg 𝔸 S W Fml Y :=
  { o with
    pool := overlay o.pool σ.pool (fun e => (Tree.bind e.1 fun z => Tree.ret (fz z), e.2))
    tok := overlay o.tok σ.tok id
    rest := r }

variable {fz : Z → Y} {o : Cfg 𝔸 S W Fml Y} {σ : Cfg 𝔸 S W Fml Z} {r : Part 𝔸 W Fml}

theorem moving_merge : moving (merge fz o σ r) = moving o ∪ moving σ := by
  ext i
  cases i <;> simp [moving, merge, overlay]

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

theorem Peers.tokens {p : Part 𝔸 W Fml} (h : Peers σ p) : σ.tok.dom ⊆ p.2.2.2.dom := by
  obtain ⟨c, hc, hr⟩ := h
  intro a ha
  obtain ⟨Q, hQ⟩ := FMap.mem_dom_iff.mp ha
  obtain ⟨w, _, hj⟩ := hc.take (show Slot.tok a ∈ moving σ by simp [moving, ha])
  rw [FMap.join_dom (part_join_iff.mp hr).2.2.2, FMap.join_dom (part_join_iff.mp hj).2.2.2]
  apply Finset.mem_union_right
  apply Finset.mem_union_left
  simp [Cfg.part, Cfg.tokPart_of hQ, runTok]

theorem Peers.merge {p q z : Part 𝔸 W Fml} (ho : Peers o p) (hs : Peers σ q)
    (hd : Disjoint o.pool.dom σ.pool.dom) (hj : Join p q z) (fz : Z → Y) :
    ∃ r, Join o.rest σ.rest r ∧ Peers (Proofs.merge fz o σ r) z := by
  have ht := (FMap.join_excl_disjoint (part_join_iff.mp hj).2.2.2).mono ho.tokens hs.tokens
  obtain ⟨a, ha, hA⟩ := ho
  obtain ⟨b, hb, hB⟩ := hs
  obtain ⟨r, c, hr, hc, hz⟩ := join_inter hA hB hj
  have hh : Disjoint (moving o) (moving σ) := by
    refine Finset.disjoint_left.mpr fun i => ?_
    cases i <;> simp [moving]
    · exact fun x => Finset.disjoint_left.mp hd x
    · exact fun x => Finset.disjoint_left.mp ht x
  refine ⟨r, hr, c, ?_, hz⟩
  rw [moving_merge]
  refine BigJoin.union hh (ha.congr fun i hi => ?_) (hb.congr fun i hi => ?_) hc
  · cases i <;> simp [moving] at hi
    · simp [Proofs.merge, Cfg.part, overlay_left _ _ _ hi]
    · simp [Proofs.merge, Cfg.part, Cfg.tokPart, overlay_left _ _ _ hi]
  · cases i <;> simp [moving] at hi
    · obtain ⟨e, he⟩ := FMap.mem_dom_iff.mp hi
      simp [Proofs.merge, Cfg.part, overlay_right _ _ _ hd hi, he]
    · simp [Proofs.merge, Cfg.part, Cfg.tokPart, overlay_right _ _ _ ht hi]

theorem merge_product {g p q z : Part 𝔸 W Fml} (ho : BigJoin (o.part g) o.slots p)
    (hs : Peers σ q) (hd : Disjoint o.pool.dom σ.pool.dom) (hj : Join p q z) (fz : Z → Y) :
    ∃ r, Join o.rest σ.rest r ∧ BigJoin ((merge fz o σ r).part g) (merge fz o σ r).slots z := by
  obtain ⟨a, t, w, ha, ht, hga, hwt⟩ := components.mp ho
  obtain ⟨e, hqw, het⟩ := join_assoc' (join_comm hj) hwt
  obtain ⟨c, hac, hgc⟩ := join_assoc hga (join_comm hqw)
  obtain ⟨r, hr, hc⟩ := ha.merge hs hd hac fz
  refine ⟨r, hr, components.mpr ⟨c, t, e, hc, ?_, hgc, het⟩⟩
  refine ht.congr fun i hi => ?_
  cases i <;> first | rfl | simp [fixed] at hi

theorem keys_join {a b c : Part 𝔸 W Fml} {P : Finset 𝔸} (h : Join a b c)
    (ha : Disjoint (tkn a) P) (hb : Disjoint (tkn b) P) : Disjoint (tkn c) P := by
  obtain ⟨_, j, k, l⟩ := part_join_iff.mp h
  simp only [tkn, FMap.join_dom j, FMap.join_dom k, FMap.join_dom l, Finset.disjoint_union_left] at *
  exact ⟨⟨⟨ha.1.1, hb.1.1⟩, ⟨ha.1.2, hb.1.2⟩⟩, ha.2, hb.2⟩

theorem keys_product {ι : Type u} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {A : Finset ι}
    {z : Part 𝔸 W Fml} {P : Finset 𝔸} (h : BigJoin f A z) (ha : ∀ i ∈ A, Disjoint (tkn (f i)) P) :
    Disjoint (tkn z) P := by
  induction h with
  | empty => change Disjoint (∅ ∪ ∅ ∪ ∅ : Finset 𝔸) P; simp
  | @insert i s r x hi _ hj ih =>
    exact keys_join hj (ha i (Finset.mem_insert_self ..))
      (ih fun j hm => ha _ (Finset.mem_insert_of_mem hm))

theorem Peers.keys {p : Part 𝔸 W Fml} {P : Finset 𝔸} (h : Peers σ p)
    (hh : ∀ s c r, σ.pool.val s = some (c, r) → Disjoint (tkn r) P)
    (ht : Disjoint σ.tok.dom P) (hr : Disjoint (tkn σ.rest) P) : Disjoint (tkn p) P := by
  obtain ⟨a, ha, hj⟩ := h
  apply keys_join hj hr
  refine keys_product ha fun i hi => ?_
  cases i <;> simp [moving] at hi
  · obtain ⟨⟨c, r⟩, e⟩ := FMap.mem_dom_iff.mp hi
    simpa only [Cfg.part_thr_of e] using hh _ _ _ e
  · obtain ⟨Q, e⟩ := FMap.mem_dom_iff.mp hi
    simpa [Cfg.part, Cfg.tokPart_of e, tkn, runTok] using Finset.disjoint_left.mp ht hi

end Combine

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

theorem liberal {Q : Type u} (fz : Z → Y) (U D : Finset 𝔸)
    {o : LibSt 𝔸 S W Fml Y Q} {σ : Cfg 𝔸 S W Fml Z} {g p z : Part 𝔸 W Fml}
    (ho : BigJoin (o.pool.part g) o.pool.slots o.prod)
    (hs : Peers σ p) (hd : Disjoint o.pool.pool.dom σ.pool.dom)
    (hj : Join (stripTok o.priv o.prod) p z) (hp : Disjoint (tkn p) o.priv) :
    ∃ x', BackLib fz U ∅ D σ o g x' ∧ stripTok x'.priv x'.prod = z := by
  obtain ⟨v, h, e⟩ := unstrip hj hp
  obtain ⟨r, hr, hprod⟩ := merge_product ho hs hd h fz
  refine ⟨⟨merge fz o.pool σ r, v, o.env, o.free ∪ (U \ D), o.priv⟩, ?_, e⟩
  exact { pool := fun _ => rfl
          tok := by intro i; simp [merge, overlay]
          out := rfl
          rest := hr
          lk := by intro i; simp [merge]
          th := by intro i; simp [merge]
          prod := hprod
          env := rfl
          free := ⟨Finset.subset_union_left, subset_rfl, Finset.subset_union_right⟩
          priv := by simp }

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {σ : Cfg 𝔸 S W Fml Z} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

theorem tables (π : FinPerm 𝔸) (ht : x.pool.toTbl = Tbl.nil) (ho : x.pool.out = FMap.empty)
    (hp : x.park = emp) (σ : Cfg 𝔸 S W Fml Z) :
    let τ := (π • x.pool).withTbl σ.toTbl
    (π • x.pool).toTbl = Tbl.nil ∧ (π • x.pool).out = FMap.empty ∧
      BackPool π σ x τ ∧ BackTbl π ∅ σ x τ := by
  have nl : (π • x.pool).toTbl = Tbl.nil := by
    rw [Cfg.smul_toTbl, ht]
    change (⟨π • FMap.empty, π • FMap.empty⟩ : Tbl 𝔸 W Fml) = Tbl.nil
    simp [Tbl.nil]
  have hl : (π • x.pool).lk = FMap.empty := congrArg Tbl.lk nl
  have hh : (π • x.pool).th = FMap.empty := congrArg Tbl.th nl
  have hh' : x.pool.th = FMap.empty := congrArg Tbl.th ht
  refine ⟨nl, by simp [ho], ⟨rfl, rfl, rfl, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨x.pool.rest, emp, by rw [hp]; exact join_emp _, ?_, ?_⟩
    · rw [hh']
      simpa using (BigJoin.empty (f := fun _ : 𝔸 => (emp : Part 𝔸 W Fml)))
    · change Join (π • x.pool.rest) (π • emp) (π • x.pool.rest)
      rw [NomSepAlg.smul_emp]
      exact join_emp _
  · intro a
    have he : x.park.2.2.1.dom = ∅ := by rw [hp]; rfl
    rw [hl, he]; simp [Cfg.withTbl]
  · intro a
    have he : x.park.2.1.dom = ∅ := by rw [hp]; rfl
    rw [hh, he]; simp [Cfg.withTbl]

/-- With an empty ghost, construct the initial target of the backward
relation for any predicted list. The source table and the fitting whole
are unchanged. The old liberal observer takes the source peers. -/
theorem target (fz : Z → Y) (D : Finset 𝔸) {bs : List (𝔸 × 𝔸)} {z : Part 𝔸 W Fml}
    (hx : AtEntry x) (hσ : σ.out = FMap.empty) (hf : FitsAt sem σ x.shown z)
    (hold : BigJoin (x.env.pool.part (E.part x.env.env)) x.env.pool.slots x.env.prod)
    (hd : Disjoint x.env.pool.pool.dom σ.pool.dom)
    (ha : ∀ s c r, σ.pool.val s = some (c, r) → Disjoint (tkn r) x.env.priv)
    (hj : Disjoint σ.tok.dom x.env.priv) (hr : Disjoint (tkn σ.rest) x.env.priv)
    (hm : PrAt bs x) :
    let U := (bs.map Prod.snd).toFinset
    let τ := (bdPerm bs • x.pool).withTbl σ.toTbl
    ∃ y, LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ U) τ y ∧
      FitsAt sem τ (stripTok y.priv y.prod) z ∧ y.free = x.env.free ∪ (U \ D) := by
  obtain ⟨ht, ho, hp, hv, hb, hrest, hg, he⟩ := hx
  obtain ⟨pre, eb, hP⟩ := hm
  rw [hb, List.append_nil] at eb
  subst pre
  let π := bdPerm bs
  have hdw : Disjoint (x.seen \ x.wait) x.wait := Finset.sdiff_disjoint
  have hprod := hP.fix_smul hg Finset.sdiff_subset hdw
  have hlib := hP.fix_smul he Finset.sdiff_subset hdw
  have hshown : x.shown = x.prod := by
    have hl : x.pool.lk = FMap.empty := congrArg Tbl.lk ht
    simp [LzSt.shown, hl, hv, markHeld_empty, stripTok_empty]
  obtain ⟨nt, no, hpool, htbl⟩ := tables π ht ho hp σ
  have hn := Cfg.prod_smul π hrest
  rw [← Cfg.slots_smul, hprod, hlib] at hn
  obtain ⟨a, ha', hoa⟩ := withoutTable nt no hn
  obtain ⟨b, t, w, hb', hst, hxb, hwt⟩ := components.mp hf.prod
  rw [hshown] at hxb
  obtain ⟨v, hv', hva⟩ := join_assoc (join_comm hoa) hxb
  let U := (bs.map Prod.snd).toFinset
  let τ := (π • x.pool).withTbl σ.toTbl
  obtain ⟨y, hy, hy'⟩ := liberal fz U D hold hb' hd hv' (hb'.keys ha hj hr)
  have hτ : τ.out = FMap.empty := no
  have fit : FitsAt sem τ (stripTok y.priv y.prod) z := by
    refine ⟨?_, hf.agree, hf.good, by simp [hτ]⟩
    rw [hy']
    exact components.mpr ⟨a, t, w, ha'.withTbl σ.toTbl, hst.transfer hσ hτ rfl, join_comm hva, hwt⟩
  refine ⟨y, ⟨bs, by rw [hb, List.append_nil], hP, hpool, htbl, hy, ?_, subset_rfl, z, fit⟩,
    fit, Finset.Subset.antisymm hy.free.2.1 (Finset.union_subset hy.free.1 hy.free.2.2)⟩
  have hh : π • x.prod.1 = x.prod.1 := congrArg Prod.fst hprod
  rw [hh, hshown]
  exact fun _ z j => ⟨z, j⟩

end SSA.V4648594c.SC.Pool.Entry.Proofs
