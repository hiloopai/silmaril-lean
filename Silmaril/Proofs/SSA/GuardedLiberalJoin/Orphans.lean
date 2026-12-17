module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/-! Origin of a run token with no thread-table entry.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

public section

universe u

namespace SSA.GuardedLiberalJoin.Proofs

open Pool Nom SepAlg
open V6807f849.SC.Pool
open SC.Pool (stripTok LibSt)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml} {l : Pool.Lbl 𝔸 W Fml} {g g' z z' : Part 𝔸 W Fml}
  {σ σ' : Cfg 𝔸 S W Fml X}

theorem orphan_node (act : TAct sem T g l T' g') (agree : T.Agree z)
    (o : Orphan T' (l.adj z) a Q) : Orphan T z a Q ∨ RunningEmpty sem T a Q := by
  obtain ⟨ha, hr⟩ := o
  -- Unfold the shared label operation without generating new simp equations for it.
  unfold Lbl.adj at hr
  cases act with
  | fork b _ _ _ | stop b _ _ _ _ _ =>
    have ne : a ≠ b := by rintro rfl; simp [Tbl.thIns] at ha
    left
    simpa [Orphan, Tbl.thIns, ne] using And.intro ha hr
  | join b _ _ _ entry _ =>
    have ne : a ≠ b := by rintro rfl; simp [agree.stopped _ _ _ entry] at hr
    left
    simpa [Orphan, Tbl.thDel, ne] using And.intro ha hr
  | detach b Q' e _ empty entry _ =>
    by_cases ne : a ≠ b
    · left
      simpa [Orphan, Tbl.thDel, ne] using And.intro ha hr
    have : a = b := not_ne_iff.mp ne
    subst b
    cases e with
    | stopped p => simp [agree.stopped _ _ _ entry] at hr
    | running =>
      have eq : Q' = Q := congrArg Excl.val (Option.some.inj ((agree.runs _ _ entry).symm.trans hr))
      subst Q'
      exact .inr ⟨entry, empty⟩
  | newlock | acquire | release | destroy => exact .inl ⟨ha, hr⟩

theorem orphan_move {lab : MvLbl 𝔸 W Fml X} (mv : Move sem σ g lab σ' g')
    (fit : FitsAt sem σ g z) (prod : BigJoin (σ'.part g') σ'.slots z')
    (o : Orphan σ'.toTbl z' a Q) : Orphan σ.toTbl z a Q ∨ RunningEmpty sem σ.toTbl a Q := by
  have runs := mv.whole_runs fit prod
  obtain ⟨ha, hr⟩ := o
  rw [runs] at hr
  cases mv with
  | quiet | cont => exact .inl ⟨ha, hr⟩
  | node act _ =>
    cases act with
    | fork _ _ h _ | stop _ _ _ _ _ h | node _ h =>
      exact orphan_node h fit.agree ⟨ha, hr⟩
    | gone b _ _ _ _ _ =>
      unfold Lbl.adj at hr
      have ne : a ≠ b := by rintro rfl; simp at hr
      exact .inl ⟨ha, by simpa [ne] using hr⟩

private theorem slot_run {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → Part 𝔸 W Fml}
    (prod : BigJoin f s z) (hr : z.2.2.2.val a = some ⟨Q⟩) :
    ∃ i ∈ s, (f i).2.2.2.val a = some ⟨Q⟩ := by
  induction prod with
  | empty => cases hr
  | @insert i s r x _ _ hj ih =>
    have hv : OJoin ((f i).2.2.2.val a) (r.2.2.2.val a) (x.2.2.2.val a) := hj.2.2.2 a
    cases eq : (f i).2.2.2.val a with
    | none =>
      rw [eq] at hv
      obtain ⟨j, hm, h⟩ := ih (hv.symm.trans hr)
      exact ⟨j, Finset.mem_insert_of_mem hm, h⟩
    | some v =>
      obtain ⟨V⟩ := v
      exact ⟨i, Finset.mem_insert_self _ _, eq.trans ((run_mono (Sub.of_join_left hj) eq).symm.trans hr)⟩

private theorem orphan_plain {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {t : 𝔸}
    (act : TAct sem σ.toTbl p l T' p') (plain : l.plain) (fit : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p))
    (prod : BigJoin (((σ.withTbl T').setThr t c' p').part g) ((σ.withTbl T').setThr t c' p').slots z')
    (o : Orphan T' z' a Q) : Orphan σ.toTbl z a Q ∨ RunningEmpty sem σ.toTbl a Q := by
  obtain ⟨w, h, _, runs⟩ := act.fitsAt_thr_fst plain fit ht c'
  rw [prod.func h.prod] at o
  exact orphan_node act fit.agree ⟨o.1, by rw [Pool.Lbl.adj_plain plain, ← runs]; exact o.2⟩

variable [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
theorem orphan_step {B N : Finset 𝔸} {t : 𝔸} (st : Step M sem σ g t B N σ')
    (fit : FitsAt sem σ g z) (prod : BigJoin (σ'.part g) σ'.slots z')
    (o : Orphan σ'.toTbl z' a Q) : Orphan σ.toTbl z a Q ∨ RunningEmpty sem σ.toTbl a Q := by
  cases st with
  | join ht act | detach ht act | newlock ht act | acquire ht act | release ht act | destroy ht act =>
    exact orphan_plain act trivial fit ht prod o
  | stop ht htq he _ =>
    have eq := prod.func (Cfg.prod_stop_own fit.prod ht he htq)
    rw [eq] at o
    have ne : a ≠ t := by rintro rfl; simpa using o.2
    left
    simpa [Orphan, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Tbl.thIns, ne] using o
  | stopRest ht htq _ _ hr =>
    obtain ⟨_, hj, hp⟩ := Cfg.prod_stopRest fit.prod ht htq
    rw [← join_func hr hj] at hp
    rw [prod.func hp] at o
    have ne : a ≠ t := by rintro rfl; simpa using o.2
    exact .inl ⟨o.1, by simpa [ne] using o.2⟩
  | ret ht =>
    have htm := FMap.mem_dom_of_eq_some ht
    have ht' := Cfg.thr_mem_slots.mpr htm
    have ho : Slot.out t ∉ σ.slots := fun h => Finset.disjoint_left.mp fit.out htm (Cfg.out_mem_slots.mp h)
    have hp := BigJoin.move ht' ho fit.prod
    rw [Cfg.part_thr_of ht] at hp
    rw [Cfg.part_putOut, Cfg.slots_putOut, Cfg.part_dropThr, Cfg.slots_dropThr] at prod
    exact .inl ⟨o.1, prod.func hp ▸ o.2⟩
  | base ht _ _ _ _ =>
    obtain ⟨i, hi, hr⟩ := slot_run prod o.2
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))] at hi
    rw [Cfg.part_setThr] at hr
    refine .inl ⟨o.1, run_mono (sub_of_slot fit.prod hi) ?_⟩
    by_cases e : i = .thr t
    · subst i; simpa [Cfg.part_thr_of ht] using hr
    · simpa [Function.update_of_ne e] using hr
  | @fork _ R κ p pc pp pp' _ b T' ht _ _ split _ _ act _ _ =>
    cases act with
    | fork _ _ _ hdl =>
      have ha : (σ.toTbl.thIns b (R, .running)).th.val a = none := o.1
      have ne : a ≠ b := by rintro rfl; simp [Tbl.thIns] at ha
      refine .inl ⟨by simpa [Tbl.thIns, ne] using ha, ?_⟩
      have ht' : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
      have sub := sub_of_slot fit.prod ht'
      rw [Cfg.part_thr_of ht] at sub
      obtain ⟨i, hi, hr⟩ := slot_run prod o.2
      erw [Cfg.part_setTok, Cfg.part_setThr, Cfg.part_thIns, Cfg.part_setThr] at hr
      erw [Cfg.slots_setTok, Cfg.slots_setThr, Cfg.slots_thIns, Cfg.slots_setThr] at hi
      by_cases h1 : i = .tok b
      · simp [h1, runTok, ne] at hr
      rw [Function.update_of_ne h1] at hr
      by_cases h2 : i = .thr t
      · rw [h2, Function.update_self] at hr
        have e : pp'.2.2.2 = pp.2.2.2 := join_func hdl.2.2.2 (join_emp _)
        exact run_mono ((Sub.of_join_right split).trans sub) (e ▸ hr)
      rw [Function.update_of_ne h2] at hr
      by_cases h3 : i = .ent b
      · rw [h3, Function.update_self] at hr; cases hr
      rw [Function.update_of_ne h3] at hr
      by_cases h4 : i = .thr b
      · rw [h4, Function.update_self] at hr
        exact run_mono ((Sub.of_join_left split).trans sub) hr
      rw [Function.update_of_ne h4] at hr
      exact run_mono (sub_of_slot fit.prod (by simpa [h1, h2, h3, h4] using hi)) hr

end SSA.GuardedLiberalJoin.Proofs
