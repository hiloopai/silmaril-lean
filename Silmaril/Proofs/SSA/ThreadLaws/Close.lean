module

public import Silmaril.Proofs.SSA.ThreadLaws.Focus

/-! Stopping the private child and joining it remove exactly the private entries. -/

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

noncomputable abbrev awaitChild (a : 𝔸) (e : Thread) : Thread := thr .join a fun _ => e

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem step_not_bot (hs : Step M sem σ g t B N τ) (ht : σ.pool.val t = some (⊥, p)) : False := by
  cases hs with
  | ret hx => exact Tree.bot_ne_ret _ (congrArg Prod.fst (Option.some.inj (ht.symm.trans hx)))
  | base hx _ _ _ _ | fork hx _ _ _ _ _ _ _ _ | stop hx _ _ _ | stopRest hx _ _ _ _
  | join hx _ | detach hx _ | newlock hx _ | acquire hx _ | release hx _ | destroy hx _ =>
    exact Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj (ht.symm.trans hx)))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem stop_inv (hs : Step M sem σ g a B N τ) (ht : σ.pool.val a = some (Tree.stopT, pc))
    (he : σ.th.val a = some (Q, .running)) :
    N = ∅ ∧ τ = ((σ.withTbl (σ.toTbl.thIns a (Q, .stopped pc))).dropThr a).dropTok a := by
  rw [Tree.stopT_eq] at ht
  cases hs with
  | stop hx _ hq _ =>
    obtain rfl := (Prod.mk.inj (Option.some.inj (ht.symm.trans hx))).2
    obtain rfl := (Prod.mk.inj (Option.some.inj (he.symm.trans hq))).1
    exact ⟨rfl, rfl⟩
  | stopRest _ _ _ hn _ => rw [hn] at he; cases he
  | ret hx => exact (Tree.ret_ne_node _ _ _ (congrArg Prod.fst (Option.some.inj (hx.symm.trans ht)))).elim
  | base hx _ _ _ _ | fork hx _ _ _ _ _ _ _ _ | join hx _ | detach hx _
  | newlock hx _ | acquire hx _ | release hx _ | destroy hx _ =>
    cases Tree.node_act_inj (congrArg Prod.fst (Option.some.inj (ht.symm.trans hx)))

private theorem erase_absent {A C : Type} [DecidableEq A] (m : FMap A C) {a : A} (h : a ∉ m.dom) :
    m.erase a = m := FMap.ext_val (funext fun b => by by_cases hb : b = a <;> simp [hb, FMap.val_eq_none h])

variable {v : Cfg 𝔸 S W Fml X} {b : Tree (thrSigF 𝔸 Fml S).R X}

theorem Pair.child (h : Pair M sem E t a Q (some b) d e pc pp p D σ τ q) :
    τ.pool.val a = some (b, pc) :=
  Matched.active (f := .child d) h

theorem Pair.missing (h : Pair M sem E t a Q none d e pc pp p D σ τ q) : a ∉ τ.pool.dom := by
  rw [h.layout.2]
  simpa [extend, Cfg.setThr, Cfg.withTbl, (Finset.ne_of_mem_erase h.tid).symm]
    using (absent h.small (Finset.notMem_erase _ _)).1

theorem Pair.running (h : Pair M sem E t a Q (some b) d e pc pp p D σ τ q) :
    τ.th.val a = some (Q, .running) := by rw [h.table]; exact FMap.val_insert_self _ _ _

theorem Pair.wait (h : Pair M sem E t a Q (some b) (awaitChild a d) e pc pp p D σ τ q)
    (hs : Step M sem τ g t B N v) : False := by
  obtain ⟨_, _, _, _, _, hh, _⟩ := hs.join_inv h.parent
  obtain ⟨_, _, _, he, _⟩ := hh.join_inv
  cases h.running.symm.trans he

theorem Pair.stop_eq (h : Pair M sem E t a Q (some b) d e pc pp p D σ τ q) :
    ((τ.withTbl (τ.toTbl.thIns a (Q, .stopped pc))).dropThr a).dropTok a =
      extend σ t a Q none d pc pp := by
  obtain ⟨hp, _, _, hk⟩ := absent h.small (Finset.notMem_erase _ _)
  rw [h.layout.2]
  simp only [extend, park, Cfg.withTbl, Cfg.dropThr, Cfg.dropTok, Cfg.setThr, Cfg.setTok,
    Tbl.thIns, FMap.insert_insert, fmap_erase_insert_self, erase_absent _ hk,
    fmap_erase_insert_comm _ (Finset.ne_of_mem_erase h.tid), erase_absent _ hp]

theorem Pair.stop (h : Pair M sem E t a Q (some Tree.stopT) d e pc pp p D σ τ q)
    (hW : NomSepAlg.W1 𝔸 W) :
    let v := extend σ t a Q none d pc pp
    (U).step (D, τ, q) (D, v, q) ∧ Pair M sem E t a Q none d e pc pp p D σ v q := by
  have ht := h.child
  rw [Tree.stopT_eq] at ht
  have htok : τ.tok.val a = some Q := by rw [h.layout.2]; exact FMap.val_insert_self _ _ _
  obtain ⟨Q', ht', hp⟩ := (h.right.safe _ _ _ ht).unfold.stop _ rfl
  obtain rfl := Option.some.inj (htok.symm.trans ht')
  have hs := Step.stop (M := M) (g := E.part q) ht htok h.running hp
  rw [h.stop_eq] at hs
  have hb := (by_of_step h.large h.right.fits hs (Finset.disjoint_empty_left D)).step
  rw [Finset.union_empty] at hb
  exact ⟨hb, ⟨⟨h.layout.1, rfl⟩, h.span, h.name, h.small, Known.step hW h.large hb,
    h.left, EStep.good hb h.right⟩⟩

theorem Pair.remove (h : Pair M sem E t a Q none d e pc pp p D σ τ q) :
    (τ.withTbl (τ.toTbl.thDel a)).setThr t e p = σ := by
  rw [← h.back, h.layout.2]
  change (σ.setThr t d pp).setThr t e p = σ
  rw [Cfg.setThr_setThr, Cfg.setThr_self h.layout.1]

theorem Pair.give (h : Pair M sem E t a Q none (awaitChild a e) e pc pp p D σ τ q) :
    (U).step (D, τ, q) (D, σ, q) ∧
      ∀ B N v, Step M sem τ (E.part q) t B N v → D ∪ N = D ∧ v = σ := by
  have ht : τ.th.val a = some (Q, .stopped pc) := by rw [h.table]; exact FMap.val_insert_self _ _ _
  have hd := ThrE.supp_of_stopped (Tbl.supports_th (Cfg.supports_tbl h.large.pool) ht).2.2
  obtain ⟨R, y, hy, _⟩ := (h.right.safe _ _ _ h.parent).unfold.join a _ rfl
  obtain ⟨z, hpc, hh⟩ := h.span
  obtain rfl : R = Q := Excl.mk.inj (Option.some.inj
    ((hdl_sub (Sub.trans (Sub.of_join_right hy) (Sub.of_join_left hpc))).symm.trans
      (hdl_sub (Sub.of_join_right hh))))
  obtain ⟨w, hw, hw'⟩ := join_xchg hy hpc
  obtain rfl := join_cancel hw' hh
  have hs := Step.join (M := M) (sem := sem) (g := E.part q) h.parent (.join a _ pc hy ht hw)
  change Step M sem τ (E.part q) t ∅ (supp pc) ((τ.withTbl (τ.toTbl.thDel a)).setThr t e _) at hs
  rw [h.remove] at hs
  have he := Finset.union_eq_left.mpr hd
  have hb := (by_of_step h.large h.right.fits hs (Finset.disjoint_empty_left D)).step
  rw [he] at hb
  refine ⟨hb, fun B N v hv => ?_⟩
  obtain ⟨_, _, _, _, rfl, hh, rfl⟩ := hv.join_inv h.parent
  obtain ⟨_, _, hy', ht', hw', rfl⟩ := hh.join_inv
  cases ht.symm.trans ht'
  obtain rfl := join_cancel hy' hy
  obtain rfl := join_func hw' hw
  exact ⟨he, h.remove⟩

end SSA.Pool.ThreadLaws
