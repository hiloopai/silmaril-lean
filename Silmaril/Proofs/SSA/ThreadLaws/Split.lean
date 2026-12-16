module

public import Silmaril.Proofs.SSA.ThreadLaws.Past

/-! Account for a private child, its handle and its running or stopped entry. -/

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

/-- The two workers and their respective frames have the same product. -/
def Span {L : Type} [SepAlg L] (p f v g : L) : Prop :=
  ∃ x, Join p f x ∧ Join v g x

theorem Span.symm {L : Type} [SepAlg L] {p f v g : L} (h : Span p f v g) :
    Span v g p f := by obtain ⟨x, h₁, h₂⟩ := h; exact ⟨x, h₂, h₁⟩

theorem Span.swap {L : Type} [SepAlg L] {p f v g : L} (h : Span p f v g) :
    Span f p v g := by obtain ⟨x, h₁, h₂⟩ := h; exact ⟨x, join_comm h₁, h₂⟩

/-- A running child carries its own part. After stop the very same part is in the table. -/
def entry (c : Option Thread) (pc : Resource) : ThrE Resource :=
  if c.isSome then .running else .stopped pc

def extend (σ : Cfg 𝔸 S W Fml X) (t a : 𝔸) (Q : Fml)
    (c : Option Thread) (d : Thread) (pc pp : Resource) : Cfg 𝔸 S W Fml X :=
  match c with
  | some b => park σ t a Q b d pc pp
  | none => (σ.withTbl (σ.toTbl.thIns a (Q, .stopped pc))).setThr t d pp

variable {Q : Fml} {c : Option (Tree (thrSigF 𝔸 Fml S).R X)}
  {d e : Tree (thrSigF 𝔸 Fml S).R X} {pc pp p g z : Part 𝔸 W Fml}

private theorem insert_iff {L A : Type} [SepAlg L] [DecidableEq A] {f : A → L}
    {s : Finset A} {i : A} {x z : L} (hi : i ∉ s) :
    BigJoin (Function.update f i x) (insert i s) z ↔ ∃ y, BigJoin f s y ∧ Join y x z := by
  constructor
  · intro h
    obtain ⟨r, hr, hj⟩ := h.take (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hi] at hr
    rw [Function.update_self] at hj
    exact ⟨r, hr.congr fun j hm => Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hm)) _ _, join_comm hj⟩
  · rintro ⟨y, hy, hj⟩; exact BigJoin.put hi hy (join_comm hj)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem prod_extend (ht : t ∈ σ.pool.dom) (ha : a ∉ σ.pool.dom)
    (he : a ∉ σ.th.dom) (hk : a ∉ σ.tok.dom) :
    BigJoin ((extend σ t a Q c d pc pp).part g) (extend σ t a Q c d pc pp).slots z ↔
    ∃ w x, BigJoin ((σ.setThr t d pp).part g) (σ.setThr t d pp).slots w ∧
      Join w pc x ∧ Join x (if c.isSome then runTok W a Q else emp) z := by
  have hta : a ≠ t := fun h => ha (h ▸ ht)
  let τ := σ.setThr t d pp
  have ht' : Slot.thr a ∉ τ.slots := by simpa [τ, Cfg.slots_setThr, hta, Cfg.thr_mem_slots] using ha
  have he' : Slot.ent a ∉ τ.slots := by simpa [τ, Cfg.slots_setThr, Cfg.ent_mem_slots] using he
  have hk' : Slot.tok a ∉ τ.slots := by simpa [τ, Cfg.slots_setThr, Cfg.tok_mem_slots] using hk
  cases c with
  | none =>
    change BigJoin ((τ.withTbl (τ.toTbl.thIns a (Q, .stopped pc))).part g)
      (τ.withTbl (τ.toTbl.thIns a (Q, .stopped pc))).slots z ↔ _
    rw [Cfg.slots_thIns, Cfg.part_thIns, insert_iff he']
    constructor
    · rintro ⟨w, hw, hj⟩; exact ⟨w, z, hw, hj, join_emp _⟩
    · rintro ⟨w, x, hw, hx, hj⟩
      obtain rfl := join_func hj (join_emp x)
      exact ⟨w, hw, hx⟩
  | some b =>
    let υ := τ.setThr a b pc
    let ξ := υ.withTbl (υ.toTbl.thIns a (Q, .running))
    have eq : extend σ t a Q (some b) d pc pp = ξ.setTok a Q := by
      simp only [extend, park, τ, υ, ξ, Cfg.setThr, Cfg.withTbl, Cfg.setTok]
      rw [FMap.insert_comm _ hta]
    have he'' : Slot.ent a ∉ υ.slots := by simpa [υ, Cfg.slots_setThr] using he'
    have hk'' : Slot.tok a ∉ ξ.slots := by simpa [ξ, υ, Cfg.slots_setThr, Cfg.slots_thIns] using hk'
    rw [eq, Cfg.slots_setTok, Cfg.part_setTok, insert_iff hk'']
    simp only [ξ, Cfg.slots_thIns, Cfg.part_thIns, insert_iff he'']
    conv_lhs => simp only [υ, Cfg.slots_setThr, Cfg.part_setThr, insert_iff ht']
    constructor
    · rintro ⟨x, ⟨u, ⟨w, hw, hu⟩, hx⟩, hz⟩
      obtain rfl := join_func hx (join_emp u)
      exact ⟨w, _, hw, hu, hz⟩
    · rintro ⟨w, x, hw, hx, hz⟩
      exact ⟨x, ⟨x, ⟨w, hw, hx⟩, join_emp x⟩, hz⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem prod_span {f h : Resource} (ht : σ.pool.val t = some (e, p)) (hj : Span p f pp h)
    {u : Resource} (hz : BigJoin (σ.part g) σ.slots z) (hu : Join z f u) (d : Thread) :
    ∃ w, BigJoin ((σ.setThr t d pp).part g) (σ.setThr t d pp).slots w ∧ Join w h u := by
  have hi := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
  obtain ⟨r, hr, hp⟩ := hz.take hi
  rw [Cfg.part_thr_of ht] at hp
  obtain ⟨x, hx, hy⟩ := hj
  obtain ⟨x', hx', hr'⟩ := join_xchg hp hu
  obtain rfl := join_func hx' hx
  obtain ⟨w, hw, hh⟩ := join_xchg hy hr'
  refine ⟨w, ?_, hh⟩
  rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hi, Cfg.part_setThr]
  exact BigJoin.replace hi hr hw

def extra (z : Resource) (a : 𝔸) (Q : Fml) (c : Option Thread) : Resource :=
  (z.1, z.2.1.insert a ⟨Q⟩, z.2.2.1, if c.isSome then z.2.2.2.insert a ⟨Q⟩ else z.2.2.2)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem table_extend : (extend σ t a Q c d pc pp).toTbl = σ.toTbl.thIns a (Q, entry c pc) := by
  cases c <;> rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem agree_extra {T : Tbl 𝔸 W Fml} (hh : a ∉ z.2.1.dom) (hr : a ∉ z.2.2.2.dom)
    (ht : T.th.val a = none) :
    (T.thIns a (Q, entry c pc)).Agree (extra z a Q c) ↔ T.Agree z := by
  have h : ∀ b ≠ a, (extra z a Q c).2.2.2.val b = z.2.2.2.val b := by
    intro b hb
    cases c with
    | none => rfl
    | some _ => exact FMap.val_insert_of_ne _ hb _
  constructor
  · intro hf
    refine ⟨?_, hf.cells, ?_, ?_⟩
    · intro b
      by_cases hb : b = a
      · subst b; simp [ht, FMap.val_eq_none hh]
      · simpa [extra, Tbl.thIns, hb] using hf.hdls b
    · intro b R he
      have hb : b ≠ a := by rintro rfl; rw [ht] at he; cases he
      rw [← h b hb]
      exact hf.runs b R ((FMap.val_insert_of_ne _ hb _).trans he)
    · intro b R x he
      have hb : b ≠ a := by rintro rfl; rw [ht] at he; cases he
      rw [← h b hb]
      exact hf.stopped b R x ((FMap.val_insert_of_ne _ hb _).trans he)
  · intro hf
    cases c with
    | some _ => exact hf.thIns a Q
    | none =>
      refine ⟨?_, hf.cells, ?_, ?_⟩
      · intro b
        by_cases hb : b = a <;> simp [extra, Tbl.thIns, hb, hf.hdls]
      · intro b R he
        by_cases hb : b = a
        · simp [Tbl.thIns, entry, hb] at he
        · exact hf.runs b R (by simpa [Tbl.thIns, hb] using he)
      · intro b R x he
        by_cases hb : b = a
        · subst b; exact FMap.val_eq_none hr
        · exact hf.stopped b R x (by simpa [Tbl.thIns, hb] using he)

theorem absent (hk : Known E D σ q) (ha : a ∉ D) :
    a ∉ σ.pool.dom ∧ a ∉ σ.out.dom ∧ a ∉ σ.th.dom ∧ a ∉ σ.tok.dom := by
  refine ⟨fun h => ha (Cfg.ids_subset hk.pool (Finset.mem_union_left _ h)),
    fun h => ha (Cfg.ids_subset hk.pool (Finset.mem_union_right _ h)),
    fun h => ha (FMap.dom_subset_of_supports (Tbl.supports_iff.mp (Cfg.supports_tbl hk.pool)).2 h),
    fun h => ha (FMap.dom_subset_of_supports ?_ h)⟩
  exact fun π hπ => congrArg Cfg.tok (hk.pool π hπ)

theorem extra_prod (hk : Known E D σ q) (ha : a ∉ D) (hz : BigJoin (σ.part (E.part q)) σ.slots z) :
    a ∉ z.2.1.dom ∧ a ∉ z.2.2.2.dom ∧
      ∃ y, Join z (hdl W a Q) y ∧ Join y (if c.isSome then runTok W a Q else emp) (extra z a Q c) := by
  have hs := Cfg.supports_prod hk.pool (supports_iff_supp.2 (hk.env.supp_part subset_rfl hk.state)) hz
  have hh : a ∉ z.2.1.dom := fun h => ha (handle_dom (supp_subset hs) h)
  have hr : a ∉ z.2.2.2.dom := fun h => ha (FMap.dom_subset_of_supports
    (fun π hπ => congrArg (fun x : Resource => x.2.2.2) (hs π hπ)) h)
  refine ⟨hh, hr, _, join_hdl_of_not_mem Q hh, ?_⟩
  cases c with
  | none => exact join_emp _
  | some _ => exact join_runTok_of_not_mem Q hr

theorem fits_extend (hk : Known E D σ q) (ha : a ∉ D) (ht : σ.pool.val t = some (e, p))
    (hj : Span pp pc p (hdl W a Q)) (hc : c = none → pc ∈ sem Q)
    (hf : FitsAt sem σ (E.part q) z) :
    FitsAt sem (extend σ t a Q c d pc pp) (E.part q) (extra z a Q c) := by
  obtain ⟨hp, ho, he, htok⟩ := absent hk ha
  obtain ⟨hh, hr, x, hx, hx'⟩ := extra_prod (Q := Q) (c := c) hk ha hf.prod
  obtain ⟨w, hw, hpc⟩ := prod_span ht hj.symm hf.prod hx d
  have hm := FMap.mem_dom_of_eq_some ht
  refine ⟨(prod_extend hm hp he htok).2 ⟨w, x, hw, hpc, hx'⟩, ?_, ?_, ?_⟩
  · rw [table_extend]; exact (agree_extra hh hr (FMap.val_eq_none he)).2 hf.agree
  · rw [table_extend]
    apply hf.good.thIns
    cases c with
    | some _ => intro x h; cases h
    | none => intro x h; cases h; exact hc rfl
  · cases c <;> simp [extend, park, Cfg.setThr, Cfg.withTbl, Cfg.setTok, hf.out, ho,
      Finset.disjoint_left.mp hf.out hm]

theorem fits_collapse (hk : Known E D σ q) (ha : a ∉ D) (ht : σ.pool.val t = some (e, p))
    (hj : Span pp pc p (hdl W a Q)) (hf : Fits sem (extend σ t a Q c d pc pp) (E.part q)) :
    Fits sem σ (E.part q) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨hp, _, he, htok⟩ := absent hk ha
  obtain ⟨w, x, hw, hpc, hx'⟩ := (prod_extend (FMap.mem_dom_of_eq_some ht) hp he htok).1 hz.prod
  obtain ⟨u, hu, hx⟩ := prod_span (σ := σ.setThr t d pp) (FMap.val_insert_self _ _ _) hj hw hpc e
  rw [Cfg.setThr_setThr, Cfg.setThr_self ht] at hu
  obtain ⟨hh, hr, x', hv, hv'⟩ := extra_prod (Q := Q) (c := c) hk ha hu
  obtain rfl := join_func hx hv
  obtain rfl := join_func hx' hv'
  have hag := hz.agree
  have hgood := hz.good
  rw [table_extend] at hag hgood
  refine ⟨u, hu, (agree_extra hh hr (FMap.val_eq_none he)).1 hag, ?_, ?_⟩
  · refine ⟨hgood.free, ?_, hgood.precise⟩
    intro b R y hy
    have hb : b ≠ a := fun h => he (h ▸ FMap.mem_dom_of_eq_some hy)
    exact hgood.stopped _ _ _ ((FMap.val_insert_of_ne _ hb _).trans hy)
  · have h := hz.out
    cases c <;> simp only [extend, park, Cfg.withTbl, Cfg.setTok, Cfg.setThr, FMap.dom_insert,
      Finset.disjoint_insert_left] at h
    · exact h.2
    · exact h.2.2

end SSA.Pool.ThreadLaws
