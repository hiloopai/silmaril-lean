module

public import Silmaril.SSA.LazyStopOrigin.Defs

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg
universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W Fml X : Type u} {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' p p' : Part 𝔸 W Fml}

namespace Proofs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem before_insert {b : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)}
    (h : (T.thIns b e).th.val a = none) : a ≠ b ∧ T.th.val a = none := by
  have ne : a ≠ b := by rintro rfl; simp [Tbl.thIns] at h
  exact ⟨ne, by simpa [Tbl.thIns, ne] using h⟩

private theorem before_node {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p')
    (ag : T.Agree z) (tok : z.2.2.2.val a = some ⟨Q⟩) (hh : NontrivialOrphan sem T' z' a Q) :
    NontrivialOrphan sem T z a Q := by
  refine ⟨?_, tok, hh.nontrivial⟩
  have he := hh.missing
  cases h with
  | newlock | acquire | release | destroy => exact he
  | fork | stop => exact (before_insert he).2
  | join b R r _ e _ =>
    by_cases eq : a = b
    · subst b
      rw [ag.stopped a R r e] at tok
      cases tok
    · simpa [Tbl.thDel, eq] using he
  | detach b R e _ empty et _ =>
    by_cases eq : a = b
    · subst b
      cases e with
      | running =>
        have eqR : R = Q := by simpa [ag.runs a R et] using tok
        subst R
        obtain ⟨s, hs, ne⟩ := hh.nontrivial
        exact (ne (empty s hs)).elim
      | stopped r =>
        rw [ag.stopped a R r et] at tok
        cases tok
    · simpa [Tbl.thDel, eq] using he

private def Absent (a : 𝔸) (Q : Fml) (z : Part 𝔸 W Fml) : Prop :=
  z.2.2.2.val a ≠ some ⟨Q⟩

private theorem absent_join (j : Join p p' z) (hp : Absent a Q p) (hp' : Absent a Q p') :
    Absent a Q z := by
  have h := (part_join_iff.mp j).2.2.2
  by_cases mem : a ∈ p.2.2.2.dom
  · have e := FMap.not_mem_dom_iff.mp (Finset.disjoint_left.mp (FMap.join_excl_disjoint h) mem)
    simpa only [Absent, FMap.join_val_right_none h e] using hp
  · simpa only [Absent, FMap.join_val_left_none h (FMap.not_mem_dom_iff.mp mem)] using hp'

private theorem absent_emp : Absent a Q (emp : Part 𝔸 W Fml) := by
  intro e; cases e

private theorem absent_prod {f : Slot 𝔸 → Part 𝔸 W Fml} {s : Finset (Slot 𝔸)}
    (h : BigJoin f s z) (hh : ∀ i, Absent a Q (f i)) : Absent a Q z := by
  induction h with
  | empty => exact absent_emp
  | insert _ _ j ih => exact absent_join j (hh _) ih

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem absent_update {f : Slot 𝔸 → Part 𝔸 W Fml} {i : Slot 𝔸}
    (hf : ∀ j, Absent a Q (f j)) (hp : Absent a Q p) :
    ∀ j, Absent a Q (Function.update f i p j) := by
  intro j
  by_cases eq : j = i
  · subst j; simpa using hp
  · simpa [Function.update_of_ne eq] using hf j

private theorem absent_slots (hf : FitsAt sem σ g z) (h : Absent a Q z) :
    ∀ i, Absent a Q (σ.part g i) := by
  intro i
  by_cases mem : i ∈ σ.slots
  · obtain ⟨r, _, j⟩ := hf.prod.take mem
    exact fun e => h (run_mono (Sub.of_join_left j) e)
  · have empPart : σ.part g i = emp := by
      cases i <;> simp only [Cfg.thr_mem_slots, Cfg.tok_mem_slots, Cfg.lock_mem_slots,
        Cfg.ent_mem_slots, Cfg.out_mem_slots, Cfg.rest_mem_slots, Cfg.env_mem_slots,
        FMap.not_mem_dom_iff, not_true_eq_false] at mem
      all_goals simp [Cfg.part, Cfg.tokPart, mem]
    rw [empPart]
    exact absent_emp

private theorem absent_thr {t : 𝔸} {b : Tree (thrSigF 𝔸 Fml S).R X}
    (h : ∀ i, Absent a Q (σ.part g i)) (ht : σ.pool.val t = some (b, p)) :
    Absent a Q p := by simpa only [Cfg.part_thr_of ht] using h (.thr t)

private theorem absent_sub (j : Sub p z) (h : Absent a Q z) : Absent a Q p :=
  fun e => h (run_mono j e)

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem absent_run {b : 𝔸} (ne : a ≠ b) (R : Fml) :
    Absent a Q (runTok W b R) := by simp [Absent, runTok, ne]

private theorem before_thr {t : 𝔸} {b : Tree (thrSigF 𝔸 Fml S).R X}
    (b' : Tree (thrSigF 𝔸 Fml S).R X) {l : Lbl 𝔸 W Fml}
    (ht : σ.pool.val t = some (b, p)) (h : TAct sem σ.toTbl p l T' p') (hl : l.plain)
    (hf : FitsAt sem σ g z) (hf' : FitsAt sem ((σ.withTbl T').setThr t b' p') g z')
    (hh : NontrivialOrphan sem T' z' a Q) : NontrivialOrphan sem σ.toTbl z a Q := by
  obtain ⟨v, hv, _, e⟩ := h.fitsAt_thr_fst hl hf ht b'
  rw [hv.prod.func hf'.prod] at e
  exact before_node h hf.agree (by rw [← e]; exact hh.token) hh

theorem of_step [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hf : FitsAt sem σ g z) (hf' : FitsAt sem σ' g z')
    (hh : NontrivialOrphan sem σ'.toTbl z' a Q) : NontrivialOrphan sem σ.toTbl z a Q := by
  cases h with
  | join ht hn | detach ht hn | newlock ht hn | acquire ht hn | release ht hn | destroy ht hn =>
    exact before_thr _ ht hn trivial hf hf' hh
  | base ht _ _ _ _ =>
    refine ⟨hh.missing, ?_, hh.nontrivial⟩
    by_contra e
    have hp := absent_slots hf e
    refine absent_prod hf'.prod ?_ hh.token
    rw [Cfg.part_setThr]
    have hu := absent_thr hp ht
    exact absent_update hp hu
  | ret ht =>
    refine ⟨hh.missing, ?_, hh.nontrivial⟩
    by_contra e
    have hp := absent_slots hf e
    refine absent_prod hf'.prod ?_ hh.token
    rw [Cfg.part_putOut, Cfg.part_dropThr]
    exact absent_update (absent_update hp absent_emp) (absent_thr hp ht)
  | stopRest ht _ _ _ j =>
    refine ⟨hh.missing, ?_, hh.nontrivial⟩
    by_contra e
    have hp := absent_slots hf e
    refine absent_prod hf'.prod ?_ hh.token
    rw [Cfg.part_dropTok, Cfg.part_setRest, Cfg.part_dropThr]
    exact absent_update (absent_update (absent_update hp absent_emp)
      (absent_join j (absent_thr hp ht) (hp .rest))) absent_emp
  | stop ht _ _ _ =>
    refine ⟨(before_insert hh.missing).2, ?_, hh.nontrivial⟩
    by_contra e
    have hp := absent_slots hf e
    refine absent_prod hf'.prod ?_ hh.token
    rw [Cfg.part_dropTok, Cfg.part_dropThr, Cfg.part_thIns]
    exact absent_update (absent_update (absent_update hp (absent_thr hp ht)) absent_emp) absent_emp
  | @fork _ R _ _ _ _ _ _ b _ ht _ _ split _ _ node _ _ =>
    cases node with
    | fork _ _ _ j =>
      obtain ⟨ne, prev⟩ := before_insert hh.missing
      refine ⟨prev, ?_, hh.nontrivial⟩
      by_contra e
      have hp := absent_slots hf e
      have ht' := absent_thr hp ht
      have child := absent_sub (Sub.of_join_left split) ht'
      have parent := absent_join j (absent_sub (Sub.of_join_right split) ht')
        (show Absent a Q (hdl W b R) from absent_emp (W := W))
      refine absent_prod hf'.prod ?_ hh.token
      rw [Cfg.part_setTok, Cfg.part_setThr]
      erw [Cfg.part_thIns, Cfg.part_setThr]
      exact absent_update (absent_update (absent_update (absent_update hp child) absent_emp) parent)
        (absent_run ne R)

private theorem before_env {l : Lbl 𝔸 W Fml} (h : EAct sem σ.toTbl g l T' g')
    (hf : FitsAt sem σ g z) (hf' : FitsAt sem (σ.withTbl T') g' z')
    (hh : NontrivialOrphan sem T' z' a Q) : NontrivialOrphan sem σ.toTbl z a Q := by
  cases h with
  | node _ node =>
    obtain ⟨v, hv, _, e, _⟩ := node.fitsAt hf Cfg.env_mem_slots (by simp) (by simp) rfl
    rw [← Cfg.part_env] at hv
    rw [hv.func hf'.prod] at e
    exact before_node node hf.agree (by rw [← e]; exact hh.token) hh
  | gone b R pq j _ _ =>
    refine ⟨hh.missing, ?_, hh.nontrivial⟩
    by_contra e
    have hp := absent_slots hf e
    refine absent_prod hf'.prod ?_ hh.token
    change ∀ i, Absent a Q (σ.part g' i)
    rw [Cfg.part_env σ g g']
    exact absent_update hp (absent_sub (Sub.of_join_left j) (hp .env))
  | stop b R pq j _ node =>
    cases node with
    | stop _ _ _ _ _ k =>
      refine ⟨(before_insert hh.missing).2, ?_, hh.nontrivial⟩
      by_contra e
      have hp := absent_slots hf e
      have h₁ := absent_sub (Sub.of_join_left j) (hp .env)
      refine absent_prod hf'.prod ?_ hh.token
      rw [Cfg.part_thIns, Cfg.part_env σ g g']
      exact absent_update (absent_update hp (absent_sub (Sub.of_join_right k) h₁))
        (absent_sub (Sub.of_join_left k) h₁)
  | fork b R node j =>
    cases node with
    | fork _ _ _ k =>
      obtain ⟨ne, prev⟩ := before_insert hh.missing
      refine ⟨prev, ?_, hh.nontrivial⟩
      by_contra e
      have hp := absent_slots hf e
      have h₁ := absent_join k (hp .env) (show Absent a Q (hdl W b R) from absent_emp (W := W))
      refine absent_prod hf'.prod ?_ hh.token
      rw [Cfg.part_thIns, Cfg.part_env σ g g']
      exact absent_update (absent_update hp (absent_join j h₁ (absent_run ne R))) absent_emp

theorem of_move {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g')
    (hf : FitsAt sem σ g z) (hf' : FitsAt sem σ' g' z')
    (hh : NontrivialOrphan sem σ'.toTbl z' a Q) : NontrivialOrphan sem σ.toTbl z a Q := by
  cases h with
  | node hn _ => exact before_env hn hf hf' hh
  | quiet eq =>
    refine ⟨hh.missing, ?_, hh.nontrivial⟩
    by_contra e
    have hp := absent_slots hf e
    have env : Absent a Q g := hp .env
    refine absent_prod hf'.prod ?_ hh.token
    rw [Cfg.part_env σ g g']
    exact absent_update hp (by simpa [Absent, eq] using env)
  | @cont _ t x p _ ht j k =>
    refine ⟨hh.missing, ?_, hh.nontrivial⟩
    by_contra e
    have hp := absent_slots hf e
    have out : Absent a Q p := by simpa only [Cfg.part_out_of ht] using hp (.out t)
    have env := absent_join k (hp .env) (absent_join j out (hp (.tok t)))
    refine absent_prod hf'.prod ?_ hh.token
    rw [Cfg.part_dropTok, Cfg.part_dropOut, Cfg.part_env σ g g']
    exact absent_update (absent_update (absent_update hp env) absent_emp) absent_emp

end Proofs

end SSA.Pool.StopOrigin
