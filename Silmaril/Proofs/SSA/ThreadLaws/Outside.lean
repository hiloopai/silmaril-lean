module

public import Silmaril.Proofs.SSA.ThreadLaws.Split

/-! Preserve the private entry across every other thread and every environment move. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {Q : Fml} {c : Option (Tree (thrSigF 𝔸 Fml S).R X)}
  {d e : Tree (thrSigF 𝔸 Fml S).R X} {pc pp p g z : Part 𝔸 W Fml}
  {s : 𝔸} {B N : Finset 𝔸}
local notation "PoolCfg" => Cfg 𝔸 S W Fml X
local notation "SlotValue" => Option (Fml × ThrE (Part 𝔸 W Fml))
local notation "U" => sys M sem E

theorem smaller_step (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hk : Known E (D.erase a) σ q) (hs : Step M sem σ (E.part q) s B N τ) (ha : a ∉ B) :
    Known E ((D ∪ N).erase a) τ q := by
  have hn : a ∉ N := by
    cases hs with
    | @base _ _ _ _ _ z₀ _ _ _ _ ht he hj hx _ =>
      have hz := BigJoin.of_take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)) he
        (by rw [Cfg.part_thr_of ht]; exact hj)
      have hw := Cfg.supports_prod hk.pool (supports_iff_supp.2 (hk.env.supp_part subset_rfl hk.state)) hz
      have hw' := supp_subset (show Supports (↑(D.erase a) : Set 𝔸) _ from
        fun π hπ => congrArg (fun x : Resource => x.1) (hw π hπ))
      intro hm
      have e := base_names hI (arg_known hk ht) hw' hx
      have h := Finset.mem_union_left (supp z₀.1) (Finset.mem_union_right (D.erase a) hm)
      rw [e] at h
      simp [ha] at h
    | join _ h =>
      obtain ⟨_, _, _, ht, _⟩ := h.join_inv
      exact fun hm => Finset.notMem_erase _ _
        (ThrE.supp_of_stopped (Tbl.supports_th (Cfg.supports_tbl hk.pool) ht).2.2 hm)
    | acquire _ h =>
      obtain ⟨_, _, _, _, _, ht, _⟩ := h.acquire_inv
      exact fun hm => Finset.notMem_erase _ _
        (LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hk.pool) ht).2.2 hm)
    | destroy _ h =>
      obtain ⟨_, _, _, ht, _⟩ := h.destroy_inv
      exact fun hm => Finset.notMem_erase _ _
        (LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hk.pool) ht).2.2 hm)
    | _ => exact ha
  have h : D.erase a ∪ N ⊆ (D ∪ N).erase a := by
    intro b hb; simp only [Finset.mem_erase, Finset.mem_union] at hb ⊢; grind
  have hd := Finset.subset_union_left.trans h
  exact ⟨hk.env.mono hd, (hs.supports hW hk.pool).mono (Finset.coe_subset.mpr h),
    hk.state.mono (Finset.coe_subset.mpr hd)⟩

theorem smaller_move {q' : E.Q} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (hk : Known E (D.erase a) σ q) (he : E.move q B N l acc q')
    (hm : Move sem σ (E.part q) l τ (E.part q')) (ha : a ∉ B) :
    Known E ((D ∪ N).erase a) τ q' := by
  obtain ⟨hq, hl⟩ := hk.env.made _ _ _ _ _ _ _ subset_rfl hk.state he
  have hB := hk.env.known _ _ _ _ _ _ he
  have hd : D.erase a ⊆ (D ∪ N).erase a := Finset.erase_subset_erase _ Finset.subset_union_left
  have hb : B ⊆ (D ∪ N).erase a := fun x hx => Finset.mem_erase.mpr
    ⟨fun e => ha (e ▸ hx), Finset.mem_union_right _ (hB hx)⟩
  have hh := Finset.union_subset (Finset.union_subset hd hb) ((hm.given_subset hk.pool).trans hd)
  exact ⟨hk.env.mono hd, hm.supports (hk.pool.mono (Finset.coe_subset.mpr hd))
    ((MvLbl.supports_iff.mp hl).trans hh), hq.mono (Finset.coe_subset.mpr hh)⟩

/-- Fixed serial and parallel frontiers, with no constraint on the other threads. -/
def Layout (t a : 𝔸) (Q : Fml) (c : Option Thread) (d e : Thread) (pc pp p : Resource)
    (σ τ : PoolCfg) : Prop :=
  σ.pool.val t = some (e, p) ∧ τ = extend σ t a Q c d pc pp

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem carry_layout :
    CarriesTh (Layout t a Q c d e pc pp p) (fun s => s ≠ a ∧ s ≠ t) a (some (Q, entry c pc)) := by
  cases c with
  | some _ => exact park_carry e d
  | none =>
    constructor
    · rintro σ _ T ⟨ht, rfl⟩ _; exact ⟨ht, rfl⟩
    · rintro σ _ s x y ⟨ht, rfl⟩ ⟨_, hs⟩
      refine ⟨(FMap.val_insert_of_ne _ hs.symm _).trans ht, ?_⟩
      simp only [extend, Cfg.setThr, Cfg.withTbl, fmap_insert_comm _ hs.symm]
    · rintro σ _ s ⟨ht, rfl⟩ ⟨_, hs⟩
      refine ⟨(FMap.val_erase_of_ne _ hs.symm).trans ht, ?_⟩
      simp only [extend, Cfg.setThr, Cfg.withTbl, Cfg.dropThr, fmap_erase_insert_comm _ hs.symm]
    · rintro σ _ s x y ⟨ht, rfl⟩ _; exact ⟨ht, rfl⟩
    · rintro σ _ s R ⟨ht, rfl⟩ _; exact ⟨ht, rfl⟩
    · rintro σ _ s ⟨ht, rfl⟩ _; exact ⟨ht, rfl⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem carry_back :
    CarriesTh (fun τ σ => Layout t a Q c d e pc pp p σ τ) (fun s => s ≠ a ∧ s ≠ t) a none := by
  have h := carry_layout (t := t) (a := a) (Q := Q) (c := c) (d := d) (e := e)
    (pc := pc) (pp := pp) (p := p)
  refine ⟨?_, fun x y => h.setThr x y, h.dropThr, fun x y => h.putOut x y,
    fun R => h.setTok R, h.dropTok⟩
  rintro _ σ T ⟨ht, rfl⟩ he
  have hT : T.th.val a = some (Q, entry c pc) := by
    rw [table_extend] at he
    exact he.trans (FMap.val_insert_self _ _ _)
  have eq : (T.thDel a).thIns a (Q, entry c pc) = T := by
    rw [Tbl.thIns_thDel, Tbl.thIns_self hT]
  refine ⟨ht, ?_⟩
  change _ = extend (σ.withTbl (T.thDel a)) _ _ _ _ _ _ _
  cases c <;> simp only [extend, park, Cfg.setThr, Cfg.withTbl, Cfg.setTok, entry,
    Option.isSome, Bool.false_eq_true, ↓reduceIte] at eq ⊢ <;> rw [eq]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem layout_else (h : Layout t a Q c d e pc pp p σ τ) (hs : s ≠ a ∧ s ≠ t) :
    τ.pool.val s = σ.pool.val s ∧ τ.tok.val s = σ.tok.val s := by
  obtain ⟨_, rfl⟩ := h
  cases c <;> simp [extend, park, Cfg.withTbl, Cfg.setThr, Cfg.setTok, hs.1, hs.2]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem layout_rest (h : Layout t a Q c d e pc pp p σ τ) (y : Resource) :
    Layout t a Q c d e pc pp p (σ.setRest y) (τ.setRest y) := by
  obtain ⟨ht, rfl⟩ := h
  cases c <;> exact ⟨ht, rfl⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem table_cancel {T : Tbl 𝔸 W Fml} (ha : T.th.val a = none) (x : Fml × ThrE Resource) :
    (T.thIns a x).thDel a = T := by
  rw [Tbl.thDel_thIns_self]
  have eq : T.th.erase a = T.th :=
    FMap.ext_val (funext fun b => by by_cases hb : b = a <;> simp [hb, ha])
  simp only [Tbl.thDel, eq]

/-- A synchronized pair with the same forbidden names. The serial pool and environment
are supported without the private name, even if a move adds it redundantly to its names. -/
structure Pair (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t a : 𝔸) (Q : Fml) (c : Option Thread) (d e : Thread)
    (pc pp p : Resource) (D : Finset 𝔸) (σ τ : PoolCfg) (q : E.Q) : Prop where
  layout : Layout t a Q c d e pc pp p σ τ
  span : Span pp pc p (hdl W a Q)
  name : a ∈ D
  small : Known E (D.erase a) σ q
  large : Known E D τ q
  left : Good M sem D σ (E.part q)
  right : Good M sem D τ (E.part q)

variable (h : Pair M sem E t a Q c d e pc pp p D σ τ q)

include h in
theorem Pair.known : Known E D σ q := h.small.mono (Finset.erase_subset _ _)

include h in
theorem Pair.parent : τ.pool.val t = some (d, pp) := by
  rw [h.layout.2]
  cases c <;> exact FMap.val_insert_self _ _ _

include h in
theorem Pair.tid : t ∈ D.erase a := (Cfg.supports_thr h.small.pool h.layout.1).1

include h in
theorem Pair.stopped (he : c = none) : pc ∈ sem Q := by
  obtain ⟨_, hf⟩ := h.right.fits
  apply hf.good.stopped a Q pc
  rw [h.layout.2, table_extend, he]
  exact FMap.val_insert_self _ _ _

include h in
theorem Pair.fits (hf : FitsAt sem σ (E.part q) z) : FitsAt sem τ (E.part q) (extra z a Q c) := by
  rw [h.layout.2]
  exact fits_extend h.small (Finset.notMem_erase _ _) h.layout.1 h.span h.stopped hf

include h in
theorem Pair.table : τ.toTbl = σ.toTbl.thIns a (Q, entry c pc) := by rw [h.layout.2, table_extend]

include h in
theorem Pair.back : σ.toTbl = τ.toTbl.thDel a := by
  rw [h.table, table_cancel (fresh_tbl h.small (Finset.notMem_erase _ _))]

theorem by_of_step {u : PoolCfg} (hk : Known E D σ q) (hf : Fits sem σ (E.part q))
    (hs : Step M sem σ (E.part q) s B N u) (hd : Disjoint B D) :
    By M sem E s (D, σ, q) (D ∪ N, u, q) := by
  obtain ⟨z, hz⟩ := hf
  have hw := hk.supp_whole hz
  have h := By.mk hz hs (hd.mono_right (Finset.union_subset subset_rfl hw))
  rwa [Finset.union_right_comm, Finset.union_eq_left.mpr hw] at h

theorem by_inv {u : State} (hk : Known E D σ q) (hs : By M sem E s (D, σ, q) u) :
    ∃ B N τ, Step M sem σ (E.part q) s B N τ ∧ Disjoint B D ∧ u = (D ∪ N, τ, q) := by
  cases hs with
  | mk hf hs hd =>
    refine ⟨_, _, _, hs, hd.mono_right Finset.subset_union_left, ?_⟩
    rw [Finset.union_right_comm, Finset.union_eq_left.mpr (hk.supp_whole hf)]

variable {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {o : Option (Fml × ThrE (Part 𝔸 W Fml))}

theorem other_step {u : PoolCfg} {w : Resource} (hc : CarriesTh R (fun s => s ≠ a ∧ s ≠ t) a o)
    (hk : Known E D τ q) (hf : FitsAt sem σ (E.part q) z) (hf' : FitsAt sem τ (E.part q) w)
    (he : w.1 = z.1) (hr : R σ τ) (hT : τ.toTbl = σ.toTbl.thSet a o)
    (hs : Step M sem σ (E.part q) s B N u) (hd : Disjoint B D) (ha : a ∈ D) (ht : t ∈ D)
    (hok : s ≠ a ∧ s ≠ t) (hv : τ.pool.val s = σ.pool.val s ∧ τ.tok.val s = σ.tok.val s)
    (hn : ∀ b y, σ.pool.val s = some (b, y) → y.2.1.val a = none)
    (hrest : τ.rest = σ.rest) (hr' : ∀ σ τ y, R σ τ → R (σ.setRest y) (τ.setRest y)) :
    ∃ v, Step M sem τ (E.part q) s B N v ∧ R u v := by
  have hab := Finset.disjoint_right.mp hd ha
  refine hs.carry_th hc hr hok hT hok.1 hab hn hv.1 hv.2 ?_ ?_ ?_
  · intro x hx; rw [hx.func hf.prod]
    exact ⟨w, hf'.prod, he, fun b hb _ => fresh_run hk hf' (Finset.disjoint_left.mp hd hb)⟩
  · intro b hb _ _
    have hb' := Finset.disjoint_singleton_left.mp (hb ▸ hd)
    obtain ⟨h₁, h₂, _⟩ := absent hk hb'
    exact ⟨h₁, h₂, fun e => hb' (e ▸ ha), fun e => hb' (e ▸ ht)⟩
  · intro _ _ y _ hy; rw [hrest]; exact ⟨y, hy, hr' _ _ _ (hc.dropThr hr hok)⟩

variable (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) {u v : Cfg 𝔸 S W Fml X}

include h hW hI in
theorem Pair.advance {b : 𝔸} {c' : Option Thread} {d' e' : Thread} {pc' pp' p' : Resource}
    (hs : Step M sem σ (E.part q) s B N u) (hs' : Step M sem τ (E.part q) b B N v)
    (hd : Disjoint B D) (hl : Layout t a Q c' d' e' pc' pp' p' u v)
    (hj : Span pp' pc' p' (hdl W a Q)) :
    Pair M sem E t a Q c' d' e' pc' pp' p' (D ∪ N) u v q := by
  exact ⟨hl, hj, Finset.mem_union_left _ h.name, smaller_step hW hI h.small hs
    (Finset.disjoint_right.mp hd h.name), Known.step hW h.large (by_of_step h.large h.right.fits hs' hd).step,
    h.left.step hs hd, h.right.step hs' hd⟩

include h in
theorem Pair.no_handle {b : Thread} {y : Resource} (hs : σ.pool.val s = some (b, y)) :
    y.2.1.val a = none := FMap.val_eq_none fun hm =>
  Finset.notMem_erase _ _ (handle_dom (Cfg.supports_thr h.small.pool hs).2.2 hm)

include h in
theorem Pair.common : τ.out = σ.out ∧ τ.rest = σ.rest := by
  rw [h.layout.2]; cases c <;> exact ⟨rfl, rfl⟩

include h hW hI in
theorem Pair.other_up (hs : Step M sem σ (E.part q) s B N u)
    (hd : Disjoint B D) (hok : s ≠ a ∧ s ≠ t) :
    ∃ v, Step M sem τ (E.part q) s B N v ∧ Pair M sem E t a Q c d e pc pp p (D ∪ N) u v q := by
  obtain ⟨_, hf⟩ := h.left.fits
  obtain ⟨v, hv, hl⟩ := other_step carry_layout h.large hf (h.fits hf) rfl h.layout h.table hs hd
    h.name (Finset.mem_of_mem_erase h.tid) hok (layout_else h.layout hok)
    (fun _ _ => h.no_handle) h.common.2 (fun _ _ y hr => layout_rest hr y)
  exact ⟨v, hv, h.advance hW hI hs hv hd hl h.span⟩

include h hW hI in
theorem Pair.other_down (hs : Step M sem τ (E.part q) s B N v)
    (hd : Disjoint B D) (hok : s ≠ a ∧ s ≠ t) :
    ∃ u, Step M sem σ (E.part q) s B N u ∧ Pair M sem E t a Q c d e pc pp p (D ∪ N) u v q := by
  obtain ⟨_, hf⟩ := h.left.fits
  obtain ⟨hx, hy⟩ := layout_else h.layout hok
  obtain ⟨u, hu, hl⟩ := other_step carry_back h.known (h.fits hf) hf rfl h.layout h.back hs hd
    h.name (Finset.mem_of_mem_erase h.tid) hok ⟨hx.symm, hy.symm⟩
    (fun _ _ hh => h.no_handle (hx.symm.trans hh)) h.common.2.symm (fun _ _ y hr => layout_rest hr y)
  exact ⟨u, hu, h.advance hW hI hu hs hd hl h.span⟩

end SSA.Pool.ThreadLaws
