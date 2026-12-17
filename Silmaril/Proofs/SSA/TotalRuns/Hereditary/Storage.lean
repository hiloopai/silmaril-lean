module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Layer

/-! Preservation of the ownership invariant by table and outbox operations.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] {S : ActSig.{u}}
  {σ : Cfg A S W F X} {i : A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}

variable {j : A} {f : F} {T : Tbl A W F} {live : Finset A} {tok : FMap A F}

namespace Stored
variable (h : Stored T live tok)
include h

theorem lock {e : LockE (Part A W F)} (ok : ∀ r, e = .free r → NoHeld r) :
    Stored (T.lkIns i (f, e)) live tok := by
  refine ⟨h.running, h.stopped, ?_⟩
  intro a q r ht
  change (T.lk.insert i _).val a = _ at ht
  by_cases eq : a = i
  · subst a
    rw [FMap.val_insert_self] at ht
    exact ok _ (Prod.mk.inj (Option.some.inj ht)).2
  rw [FMap.val_insert_of_ne _ eq] at ht
  exact h.free _ _ _ ht

theorem unlock : Stored (T.lkDel i) live tok := by
  refine ⟨h.running, h.stopped, ?_⟩
  intro a q r ht
  change (T.lk.erase i).val a = _ at ht
  rw [FMap.val_erase_of_ne _ (Finset.ne_of_mem_erase (FMap.mem_dom_of_eq_some ht))] at ht
  exact h.free _ _ _ ht

theorem forget : Stored (T.thDel i) live tok := by
  have sub (a) (x) (ht : (T.th.erase i).val a = some x) : T.th.val a = some x := by
    rwa [FMap.val_erase_of_ne _ (Finset.ne_of_mem_erase (FMap.mem_dom_of_eq_some ht))] at ht
  exact ⟨fun _ _ ht => h.running _ _ (sub _ _ ht), fun _ _ _ ht => h.stopped _ _ _ (sub _ _ ht), h.free⟩

theorem fork : Stored (T.thIns i (f, .running)) (insert i live) (tok.insert i f) := by
  refine ⟨?_, ?_, h.free⟩
  · intro a q ht
    change (T.th.insert i _).val a = _ at ht
    by_cases eq : a = i
    · subst a
      rw [FMap.val_insert_self] at ht
      obtain rfl := (Prod.mk.inj (Option.some.inj ht)).1
      exact ⟨Finset.mem_insert_self .., FMap.val_insert_self ..⟩
    rw [FMap.val_insert_of_ne _ eq] at ht ⊢
    obtain ⟨ha, ho⟩ := h.running _ _ ht
    exact ⟨Finset.mem_insert_of_mem ha, ho⟩
  intro a q r ht
  change (T.th.insert i _).val a = _ at ht
  by_cases eq : a = i
  · subst a
    rw [FMap.val_insert_self] at ht
    cases (Prod.mk.inj (Option.some.inj ht)).2
  rw [FMap.val_insert_of_ne _ eq] at ht
  exact h.stopped _ _ _ ht

theorem remove {tok' : FMap A F} (off : ∀ q, T.th.val i ≠ some (q, .running))
    (same : ∀ a, a ≠ i → tok'.val a = tok.val a) : Stored T (live.erase i) tok' := by
  refine ⟨?_, h.stopped, h.free⟩
  intro a q ht
  have ne : a ≠ i := fun eq => off _ (eq ▸ ht)
  obtain ⟨ha, hit⟩ := h.running _ _ ht
  exact ⟨Finset.mem_erase.mpr ⟨ne, ha⟩, (same _ ne).trans hit⟩

theorem stop (ok : NoHeld p) : Stored (T.thIns i (f, .stopped p)) (live.erase i) (tok.erase i) := by
  have table : Stored (T.thIns i (f, .stopped p)) live tok := by
    refine ⟨?_, ?_, h.free⟩
    · intro a q ht
      change (T.th.insert i _).val a = _ at ht
      by_cases eq : a = i
      · subst a
        rw [FMap.val_insert_self] at ht
        cases (Prod.mk.inj (Option.some.inj ht)).2
      rw [FMap.val_insert_of_ne _ eq] at ht
      exact h.running _ _ ht
    intro a q r ht
    change (T.th.insert i _).val a = _ at ht
    by_cases eq : a = i
    · subst a
      rw [FMap.val_insert_self] at ht
      exact ThrE.stopped.inj (Prod.mk.inj (Option.some.inj ht)).2 ▸ ok
    rw [FMap.val_insert_of_ne _ eq] at ht
    exact h.stopped _ _ _ ht
  apply table.remove _ (fun _ ne => FMap.val_erase_of_ne _ ne)
  intro q ht
  change (T.th.insert i _).val i = _ at ht
  rw [FMap.val_insert_self] at ht
  cases (Prod.mk.inj (Option.some.inj ht)).2

end Stored

namespace Owners
variable (h : Owners σ)
include h

theorem update (has : i ∈ σ.pool.dom) (table : Stored T σ.pool.dom σ.tok) :
    Owners ((σ.withTbl T).setThr i c p) := by
  refine ⟨?_, h.sent, h.rest⟩
  change Stored T (insert i σ.pool.dom) σ.tok
  rwa [Finset.insert_eq_of_mem has]

theorem returnOut {x : X} (tok : σ.tok.val i = none) (ok : NoHeld p) :
    Owners ((σ.dropThr i).putOut i x p) := by
  refine ⟨h.table.remove (fun q hit => ?_) (fun _ _ => rfl), ?_, h.rest⟩
  · have same := (h.table.running _ _ hit).2
    rw [tok] at same
    cases same
  intro a y r hit
  change (σ.out.insert i (x, p)).val a = _ at hit
  by_cases eq : a = i
  · subst a
    rw [FMap.val_insert_self] at hit
    exact (Prod.mk.inj (Option.some.inj hit)).2 ▸ ok
  rw [FMap.val_insert_of_ne _ eq] at hit
  exact h.sent _ _ _ hit

end Owners

end SSA.TotalRuns.Hereditary.Proofs
