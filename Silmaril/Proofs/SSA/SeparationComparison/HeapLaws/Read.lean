module

public import Silmaril.SSA.SeparationComparison.HeapLaws.Defs
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Writes
import Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms
import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, parallel §§9.3, 9.6.
See `NOTICES/KrishnaswamiSSA` for the source attribution and revision. -/

public section
namespace SSA.SeparationComparison.HeapLaws.Proofs
open Nom Machine RA Silmaril.SSA.RARawTriples Silmaril.SSA.RAMovingFrame

variable {A : Type} [DecidableEq A] [Infinite A]
  {τ x : A} {h : WStore A (Val A)} {U : View A} {H : Hist A (Val A)}

variable {v : Val A}

omit [DecidableEq A] [Infinite A] in
private theorem lower_read (τ x : A) :
    lower τ (read x) = Tree.op (⟨.read, (τ, x)⟩ : (raSig A (Val A)).Act) :=
  Tree.mapSig_op _ _ _

private theorem read_required (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (ref : (raW A (Val A)).RefAt (lower τ (read x)) (Tree.ret v) h) : ExactRead x v U H := by
  intro t b P lt msg
  have ne : τ ≠ x := by rintro rfl; rw [key] at hist; cases hist
  let a : (raSig A (Val A)).Act := ⟨.read, (τ, x)⟩
  rw [lower_read] at ref
  let k := (h.val.put x (some (.hist H))).put τ (some (.view (U ⊔ P)))
  have out : Out τ x (readF x) h.val b k :=
    ⟨ne, _, _, _, _, key, hist, ⟨U, H, t, P, rfl, rfl, lt, msg, rfl, rfl⟩, rfl⟩
  have st : (raMachine A (Val A)).Step (Tree.op a) h.val ∅ (Tree.ret b) k :=
    step_op_iff.mpr ⟨_, b, relStep_some ⟨b, k, out⟩, ⟨b, k, out, rfl⟩,
      Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, rfl⟩
  obtain ⟨w, same, step⟩ := st.sub ra_keeps
  obtain ⟨val, keep⟩ := unchanged ref (Exits.step_empty step (.ret ..))
  rw [keep] at same
  have e := congrArg (fun w : Store A (Val A) => w.val τ) same
  rw [key, show k.val τ = _ from Store.put_val_self ..] at e
  have view := Cell.view.inj (Option.some.inj e)
  exact ⟨val, fun y => (le_max_right _ _).trans_eq (congrArg (fun V : View A => V.ts y) view.symm)⟩

private theorem singleton (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (good : ExactRead x v U H) :
    (raW A (Val A)).step ⟨.read, (τ, x)⟩ h = some {Res.mk ∅ (v, h)} := by
  have nonempty : ∃ b k, Out τ x (readF x) h.val b k :=
    relStep_ne_none.mp (read_ne_none_of_wf h.wf key hist)
  have unique (b k) (e : Out τ x (readF x) h.val b k) : b = v ∧ k = h.val := by
    obtain ⟨ne, _, _, _, _, ku, kh, ⟨T, K, t, P, rfl, rfl, lt, msg, rfl, rfl⟩, rfl⟩ := e
    cases key.symm.trans ku
    cases hist.symm.trans kh
    obtain ⟨val, bound⟩ := good _ _ _ lt msg
    have view : U ⊔ P = U := View.ext_ts (funext fun y => max_eq_left (bound y))
    rw [view]
    refine ⟨val, Store.ext_val (funext fun y => ?_)⟩
    by_cases et : y = τ
    · subst y; rw [Store.put_val_self, key]
    rw [Store.put_val_ne _ _ et]
    by_cases ex : y = x
    · subst y; rw [Store.put_val_self, hist]
    rw [Store.put_val_ne _ _ ex]
  have raw : (raMachine A (Val A)).step ⟨.read, (τ, x)⟩ h.val = some {Res.mk ∅ (v, h.val)} := by
    rw [RA.step_read, relStep_some nonempty]
    congr 1
    ext o
    constructor
    · rintro ⟨b, k, e, rfl⟩
      obtain ⟨rfl, rfl⟩ := unique b k e
      rfl
    · rintro rfl
      obtain ⟨b, k, e⟩ := nonempty
      obtain ⟨rfl, rfl⟩ := unique b k e
      exact ⟨_, _, e, rfl⟩
  refine (sub_step_some raw).trans (congrArg some ?_)
  ext o
  constructor
  · rintro ⟨B, b, k, rfl, e⟩
    exact (StInv.res_val _).mpr e
  · rintro rfl
    exact ⟨_, _, h, rfl, rfl⟩

theorem read_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) :
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ↔ ExactRead x v U H := by
  constructor
  · intro eq
    exact read_required key hist (out_eq_iff_refAt.mp (eq h rfl _ _ (SepAlg.join_emp h))).1
  · rintro good _ rfl g w j
    rw [lower_read]
    exact out_op_uniq raW_equivariant raW_noInvent
      (singleton (Store.join_val j key) (Store.join_val j hist) good)

private theorem read_good (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (good : ExactRead x v U H) : (raW A (Val A)).AgreeAlong (lower τ (read x)) (Tree.ret v) h := by
  rw [lower_read]
  exact agreeAlong_op_ret fun _ _ j => singleton (Store.join_val j key) (Store.join_val j hist) good

theorem read_nom_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (n : Finset A) (v : Val A) :
    (raW A (Val A)).AgreeNom n (lower τ (read x)) (Tree.ret v) h ↔ ExactRead x v U H := by
  constructor
  · intro agr
    apply read_required key hist
    rw [lower_read] at agr ⊢
    exact .inr ⟨fun f => (sub_step_ne_none.mpr (read_ne_none_of_wf h.wf key hist)) (faults_op_iff.mp f),
      fun _ e => agr.exitsTo raW_equivariant e, fun div => (not_diverges_op div).elim⟩
  · exact fun good => (read_good key hist good).agreeNom n

theorem read_along_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) :
    (raW A (Val A)).AgreeAlong (lower τ (read x)) (Tree.ret v) h ↔ ExactRead x v U H := by
  exact ⟨fun agr => (read_nom_iff key hist ∅ v).mp (agr.agreeNom ∅), read_good key hist⟩

theorem read_current_iff (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (last : H.Last (U.ts x)) {v : Val A} {P : View A} (msg : H.msg (U.ts x) = some (v, P)) :
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ↔ ∀ y, P.ts y ≤ U.ts y := by
  rw [read_iff key hist]
  refine ⟨fun good => (good _ _ _ le_rfl msg).2, fun bound t b T lt m => ?_⟩
  have eq := le_antisymm (last.2 t (by rw [m]; exact Option.some_ne_none _)) lt
  rw [eq, msg] at m
  cases m
  exact ⟨rfl, bound⟩

-- The message was published with information about a distinct location.
-- Well-formedness only checks coordinates with a history in the store.
theorem read_changes_current (τ x : A) (ne : τ ≠ x) (v : Val A) :
    ∃ h : WStore A (Val A), SC h.val τ (Heap.single x v).val ∧
      ¬ (raW A (Val A)).RefAt (lower τ (read x)) (Tree.ret v) h := by
  obtain ⟨y, fresh⟩ := Infinite.exists_notMem_finset ({τ, x} : Finset A)
  have xy : x ≠ y := fun e => fresh (by simp [← e])
  let Z : View A := View.zero
  let P := Z.set y 1
  let H := Hist.empty.add 0 (v, P)
  let w := (Store.empty.put x (some (.hist H))).put τ (some (.view Z))
  have key : w.val τ = some (.view Z) := Store.put_val_self ..
  have hx : w.val x = some (.hist H) := by simp [w, Store.put_val, ne.symm]
  have last : H.Last 0 := by
    refine ⟨by simp [H], fun t m => ?_⟩
    by_contra gt
    simp [H, Hist.empty, Hist.add_msg, show t ≠ 0 by omega] at m
  have sc : SC w τ (Heap.single x v).val := by
    refine ⟨Z, key, by simp [Heap.single_val, ne], fun j jt => ?_⟩
    by_cases e : j = x
    · subst j
      exact .inr ⟨v, H, P, by simp [Heap.single_val], hx, last, by simp [H, Z, View.zero]⟩
    · exact .inl ⟨by simp [Heap.single_val, e], by simp [w, Store.put_val, jt, e]⟩
  have wf : WF w := by
    intro i c T e hv j K hit
    have jx : j = x := by
      by_contra jx
      by_cases jt : j = τ
      · rw [jt, key] at hit; cases hit
      simp [w, Store.put_val, jt, jx] at hit
    subst j
    cases hx.symm.trans hit
    by_cases it : i = τ
    · rw [it, key] at e
      cases e
      rw [show T = Z from hv]
      exact last.1
    by_cases ix : i = x
    · rw [ix, hx] at e
      cases e
      obtain ⟨t, z, m⟩ := hv
      have eq := last.2 t (by rw [m]; exact Option.some_ne_none _)
      rw [Nat.eq_zero_of_le_zero eq] at m
      have te : T = P := (Prod.mk.inj (Option.some.inj m)).2.symm
      rw [te, show P.ts x = 0 by simp [P, View.set, Z, View.zero, xy]]
      exact last.1
    simp [w, Store.put_val, it, ix] at e
  refine ⟨⟨w, wf⟩, sc, fun ref => ?_⟩
  have impossible := (read_required key hx ref 0 v P le_rfl (by simp [H])).2 y
  simp [P, Z, View.zero] at impossible

end SSA.SeparationComparison.HeapLaws.Proofs
