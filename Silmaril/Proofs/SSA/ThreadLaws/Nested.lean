module

public import Silmaril.SSA.ThreadLaws.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! New proofs for the raw fork-join field of Neel Krishnaswami's *SSA v2*. -/

public section

namespace Silmaril.Proofs.SSA.ThreadLaws.Nested

open _root_.SSA Nom SepAlg Silmaril.SSA.ThreadLaws.Nested
open scoped Pointwise ProdAlg

abbrev Share := Part ℤ (Heap ℤ) T.Fml
local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg
private abbrev Cfg := Pool.Cfg ℤ (Std.model ℤ).sig (Heap ℤ) (Std.Fml ℤ) Unit
private noncomputable abbrev M := (Std.model ℤ).Mt

private theorem subst_body (k : T.Tr Unit) : Tree.bind nestedBody (fun _ => k) = raw ⊥ k := by
  unfold nestedBody raw
  erw [Tree.bind_node]
  congr 1
  funext x
  cases x with
  | inl a => simp only [Sum.elim_inl, Ref.joinT, Tree.bind_node, Tree.bot_bind]
  | inr u => exact Tree.ret_bind _ _

private theorem para_eq : parallel = raw blocked (raw ⊥ Tree.stopT) := by
  change raw blocked (Tree.bind nestedBody fun _ => Tree.stopT) = _
  rw [subst_body]

private theorem ser_eq : serial = raw ⊥ blocked := subst_body blocked

private theorem perm_blocked (π : FinPerm ℤ) : π • blocked = blocked := by
  have he : π • impossible = impossible := Fam.ext (funext fun _ => Set.smul_set_empty)
  unfold blocked
  erw [Tree.smul_node_mk (S := thrSigF ℤ T.Fml (Std.model ℤ).sig)]
  change _root_.SSA.Tree.node (R := (thrSigF ℤ T.Fml (Std.model ℤ).sig).R)
    ⟨.inl (.inr (.inhale .zero)), π • impossible⟩ (fun _ => π • (⊥ : T.Tr Unit)) = _
  rw [he, Tree.smul_bot]

private theorem perm_join (π : FinPerm ℤ) (a : ℤ) (r : T.Tr Unit) :
    π • Ref.joinT T a r = Ref.joinT T (π a) (π • r) := by
  unfold Ref.joinT
  erw [Tree.smul_node_mk (S := thrSigF ℤ T.Fml (Std.model ℤ).sig)]
  rfl

private theorem perm_raw (π : FinPerm ℤ) (r c : T.Tr Unit) :
    π • raw r c = raw (π • r) (π • c) := by
  unfold raw
  erw [Tree.smul_node_mk (S := thrSigF ℤ T.Fml (Std.model ℤ).sig)]
  congr 1
  funext x
  cases x with
  | inl a =>
    change π • Ref.joinT T (π⁻¹ a) r = _
    rw [perm_join]
    simp
  | inr _ => rfl

variable {D : Finset ℤ} {Q : Finset ℤ → Set (Unit × Share)} {Sp : Finset ℤ → Set Share}

private theorem safe_blocked {p : Share} : M.SafeD T.sem Q Sp D blocked p := by
  refine Machine.safeD_base (fun π _ => perm_blocked π) ?_
  intro g w _
  refine ⟨?_, fun _ b => PEmpty.elim b⟩
  have he : M.step ⟨.inr (.inhale .zero), impossible⟩ w = some (inhaleSet impossible w) :=
    Machine.only_step_of (M := (Std.model ℤ).M) (a := ⟨.inr (.inhale .zero), impossible⟩) trivial w
  rw [he]
  exact Option.some_ne_none _

private theorem safe_raw {r c : T.Tr Unit}
    (hr : ∀ π : FinPerm ℤ, π • r = r) (hc : ∀ π : FinPerm ℤ, π • c = c)
    (sr : ∀ D p, M.SafeD T.sem Q Sp D r p)
    (sc : ∀ D, M.SafeD T.sem (fun _ => ∅) (fun _ => T.sem emptyF) D c emp) :
    M.SafeD T.sem Q Sp D (raw r c) emp := by
  have hs : Supports (↑D : Set ℤ) (raw r c) :=
    fun π _ => by rw [perm_raw, hr, hc]
  refine Machine.safeD_fork hs (Std.precise emptyF) (show emp ∈ T.sem emptyF from rfl)
    (join_emp emp) ?_
  intro a _
  refine ⟨sc _, fun _ hj => Machine.safeD_join ?_ hj (fun _ _ _ _ => sr _ _)⟩
  intro π hπ
  change π • Ref.joinT T a r = Ref.joinT T a r
  rw [perm_join, hr, hπ a (Finset.mem_insert_self _ _)]

theorem safe_parallel (D : Finset ℤ) : Pool.SafeRet (Std.model ℤ).Mt T.sem D parallel emp := by
  rw [para_eq]
  refine safe_raw perm_blocked (fun π => by rw [perm_raw, Tree.smul_bot, Tree.smul_stopT])
    (fun _ _ => safe_blocked) (fun _ => ?_)
  refine safe_raw Tree.smul_bot Tree.smul_stopT (Machine.safeD_bot _ _) (fun D₁ => ?_)
  have hs := Tree.supports_stopT (𝔸 := ℤ) (S := (Std.model ℤ).sig) (Fml := T.Fml) (X := Unit) D₁
  rw [Tree.stopT_eq] at hs ⊢
  exact Machine.safeD_stop hs rfl

theorem safe_serial (D : Finset ℤ) : Pool.SafeRet (Std.model ℤ).Mt T.sem D serial emp := by
  rw [ser_eq]
  exact safe_raw Tree.smul_bot perm_blocked (Machine.safeD_bot _ _) (fun _ => safe_blocked)

private theorem fork_step {σ : Cfg} {z : Share} {t : ℤ} {r c : T.Tr Unit}
    (hf : Pool.FitsAt T.sem σ emp z) (ht : σ.pool.val t = some (raw r c, emp)) :
    ∃ D' τ a, Pool.GStep M T.sem emp D σ {a} D' τ ∧ Pool.Fits T.sem τ emp ∧ a ≠ t ∧
      τ.pool.val a = some (c, emp) ∧ τ.pool.val t = some (Ref.joinT T a r, hdl (Heap ℤ) a emptyF) ∧
      τ.tok.val a = some emptyF ∧ τ.th.val a = some (emptyF, .running) := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    ((D ∪ supp z.1) ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom)
  simp only [Finset.mem_union, not_or] at ha
  obtain ⟨⟨⟨⟨hd, hp⟩, ho⟩, hr⟩, hz⟩ := ha
  have hat : a ≠ t := fun e => hp (e ▸ FMap.mem_dom_of_eq_some ht)
  let h := hdl (Heap ℤ) a emptyF
  let τ := (((σ.setThr a c emp).withTbl (σ.toTbl.thIns a (emptyF, .running))).setThr
    t (Ref.joinT T a r) h).setTok a emptyF
  have hs : Pool.Step M T.sem σ emp t {a} {a} τ :=
    .fork ht (Std.precise emptyF) (show emp ∈ T.sem emptyF from rfl) (join_emp emp) hp ho
      (.fork a emptyF (FMap.val_eq_none hr) (join_comm (join_emp h))) hf.prod hz
  refine ⟨_, τ, a, .mk hf hs ?_, hs.fits ⟨_, hf⟩, hat,
    (FMap.val_insert_of_ne _ hat _).trans (FMap.val_insert_self _ _ _),
    FMap.val_insert_self _ _ _, FMap.val_insert_self _ _ _, FMap.val_insert_self _ _ _⟩
  simpa only [Finset.disjoint_singleton_left, Finset.mem_union, not_or] using hd

theorem parallel_diverges (D : Finset ℤ) :
    Pool.DivAt (Std.model ℤ).Mt T.sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 parallel emp) () () := by
  rw [Pool.divAt_still_iff, para_eq]
  let σ : Cfg := Pool.Cfg.closed 0 (raw blocked (raw ⊥ Tree.stopT)) emp
  have ht : σ.pool.val 0 = some (raw blocked (raw ⊥ Tree.stopT), emp) := FMap.val_single_self _ _
  obtain ⟨D₁, τ, a, hs, ⟨_, hf⟩, _, hc, _⟩ := fork_step (D := D) (Pool.fitsAt_closed (join_emp emp)) ht
  obtain ⟨D₂, ξ, b, hs', ⟨_, hf'⟩, hba, hc', hp, htok, hr⟩ := fork_step (D := D₁) hf hc
  apply Pool.DivG.step hs
  apply Pool.DivG.step hs'
  rw [Tree.stopT_eq] at hc'
  let υ := ((ξ.withTbl (ξ.toTbl.thIns b (emptyF, .stopped emp))).dropThr b).dropTok b
  have st : Pool.Step M T.sem ξ emp b ∅ ∅ υ := .stop hc' htok hr rfl
  apply Pool.DivG.step (Pool.GStep.mk hf' st (Finset.disjoint_empty_left _))
  obtain ⟨_, hf''⟩ := st.fits ⟨_, hf'⟩
  have hu : υ.pool.val a = some (Ref.joinT T b ⊥, hdl (Heap ℤ) b emptyF) :=
    (FMap.val_erase_of_ne _ hba.symm).trans hp
  have sj : Pool.Step M T.sem υ emp a ∅ (supp (emp : Share))
      ((υ.withTbl (υ.toTbl.thDel b)).setThr a ⊥ emp) :=
    .join hu (.join b emptyF emp (join_comm (join_emp _)) (FMap.val_insert_self _ _ _) (join_emp emp))
  apply Pool.DivG.step (Pool.GStep.mk hf'' sj (Finset.disjoint_empty_left _))
  exact ⟨fun _ σ => σ.AtBot, ⟨a, _, FMap.val_insert_self _ _ _⟩, fun _ _ hb => .inl hb⟩

-- Inversion follows the action-disjointness argument in PoolLaw.
private theorem cannot_join {σ τ : Cfg} {a t : ℤ} {p : Share} {B N : Finset ℤ}
    (ht : σ.pool.val t = some (Ref.joinT T a ⊥, p))
    (hr : σ.th.val a = some (emptyF, .running)) (hs : Pool.Step M T.sem σ emp t B N τ) : False := by
  cases hs with
  | join h ha =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans ht))).1
    obtain ⟨_, _, _, he, _⟩ := ha.join_inv
    cases hr.symm.trans he
  | ret h => exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (h.symm.trans ht))).1
  | base h _ _ _ _ | fork h _ _ _ _ _ _ _ _ | stop h _ _ _ | stopRest h _ _ _ _
  | detach h _ | newlock h _ | acquire h _ | release h _ | destroy h _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans ht))).1

private theorem stalled {σ : Cfg} {a : ℤ}
    (hr : σ.th.val a = some (emptyF, .running))
    (ht : ∀ t ∈ σ.pool.dom, ∃ p, σ.pool.val t = some (Ref.joinT T a ⊥, p) ∨
      σ.pool.val t = some (blocked, p)) : ¬ Pool.DivG M T.sem emp D σ := by
  rintro ⟨I, hi, progress⟩
  rcases progress _ _ hi with ⟨t, p, hb⟩ | ⟨B, D', σ', hs, _⟩
  · obtain ⟨p', hn | hn⟩ := ht t (FMap.mem_dom_of_eq_some hb)
    all_goals exact Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj (hb.symm.trans hn)))
  · cases hs with
    | mk _ hs _ =>
      obtain ⟨p, hn | hn⟩ := ht _ hs.mem_pool
      · exact cannot_join hn hr hs
      · obtain ⟨_, _, b, _⟩ := hs.base_inv hn
        exact PEmpty.elim b

theorem serial_not_diverges (D : Finset ℤ) :
    ¬ Pool.DivAt (Std.model ℤ).Mt T.sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 serial emp) () () := by
  rw [Pool.divAt_still_iff, ser_eq]
  let σ : Cfg := Pool.Cfg.closed 0 (raw ⊥ blocked) emp
  have ht : σ.pool.val 0 = some (raw ⊥ blocked, emp) := FMap.val_single_self _ _
  have only : ∀ t ∈ σ.pool.dom, t = 0 := by simp [σ, Pool.Cfg.closed]
  rintro ⟨I, hi, progress⟩
  rcases progress _ _ hi with ⟨t, p, hb⟩ | ⟨B, D', τ, hs, hi'⟩
  · obtain rfl := only t (FMap.mem_dom_of_eq_some hb)
    exact Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj (hb.symm.trans ht)))
  · cases hs with
    | mk _ hs _ =>
      obtain rfl := only _ hs.mem_pool
      obtain ⟨pc, pp, pp', _, a, tbl, _, _, _, _, _, _, _, ha, _, _, rfl⟩ := hs.fork_inv ht
      obtain ⟨_, _, rfl⟩ := ha.fork_inv
      refine stalled (a := a) (FMap.val_insert_self _ _ _) ?_ ⟨I, hi', progress⟩
      intro t hm
      by_cases h0 : t = 0
      · subst t
        exact ⟨pp', .inl (FMap.val_insert_self _ _ _)⟩
      · have he : t = a := by
          simpa [Pool.Cfg.setThr, Pool.Cfg.setTok, Pool.Cfg.withTbl, Pool.Cfg.closed, h0] using hm
        subst t
        exact ⟨pc, .inr ((FMap.val_insert_of_ne _ h0 _).trans (FMap.val_insert_self _ _ _))⟩

theorem not_forkJoin : ¬ Ref.PoolEqT T parallel serial := by
  intro he
  let D : Finset ℤ := {0}
  have he' : supp (𝔸 := ℤ) (emp : Share) ⊆ D := by simp [NomSepAlg.supp_emp]
  have hs := (he D emp he' (safe_parallel D) (safe_serial D)).1.shows
  exact serial_not_diverges D (hs.divAt (Pool.Env.still Unit emp) D () 0 _ none
    (Finset.Subset.refl _) (Pool.start_still he' (Finset.mem_singleton_self _) he')
    (fun _ => rfl) ⟨_, Pool.fitsAt_closed (join_emp emp)⟩ () (parallel_diverges D))

end Silmaril.Proofs.SSA.ThreadLaws.Nested
