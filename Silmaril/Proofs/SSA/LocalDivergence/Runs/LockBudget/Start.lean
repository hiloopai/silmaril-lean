module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Validity

/-!
# A fitting pool with a named observer

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

private theorem form_sup : Supports (↑names : Set ℕ) predicate := by
  intro π fix
  change (⟨.ptAny (π 1), 0⟩ : _root_.SSA.Std.Fml ℕ) = predicate
  rw [fix 1 (by simp [names])]
  rfl

private theorem token_sup (b : Bool) : Supports (↑names : Set ℕ) (share b) :=
  supports_cell (by simp [names]) (supp_subset form_sup)

private theorem data_sup (n : ℕ) : Supports (↑names : Set ℕ) (data (.num n)) := by
  intro π fix
  refine Prod.ext ?_ (NomSepAlg.smul_emp π)
  change π • Heap.single 1 (.num n) = _
  rw [Heap.smul_single, fix 1 (by simp [names])]
  rfl

private theorem label_sup {q l b r} (h : Event q l b r) : Supports (↑names : Set ℕ) l := by
  intro π fix
  cases h
  · rw [MvLbl.smul_node, Lbl.smul_acquire, fix 0 (by simp [names]), data_sup 1 π fix]
  · rfl
  · rw [MvLbl.smul_node, Lbl.smul_release, fix 0 (by simp [names]), data_sup 0 π fix]

theorem named : observer.Named names where
  part π fix q := by
    have lock := token_sup true π fix
    have aux : ∀ n, π • holding (.num n) = holding (.num n) :=
      fun n => by
        have a := congrArg Prod.fst (data_sup n π fix)
        have b := congrArg Prod.snd lock
        exact Prod.ext a b
    cases q
    · exact (token_sup false π fix).symm
    · exact (aux 1).symm
    · exact (aux 0).symm
  move π fix _ _ _ l _ _ h := by
    obtain ⟨rfl, rfl, ev⟩ := h
    rw [label_sup ev π fix]
    exact ⟨Finset.map_empty _, Finset.map_empty _, ev⟩
  known _ _ _ _ _ _ h := h.1.trans h.2.1.symm |>.subset
  made _ _ _ _ _ _ _ sub _ h :=
    ⟨fun _ _ => rfl, (label_sup h.2.2).mono (Finset.coe_subset.mpr
      ((sub.trans Finset.subset_union_left).trans Finset.subset_union_left))⟩
  fresh _ _ _ _ _ _ h := by cases h.2.2 <;> exact Finset.empty_subset _

theorem start : Start observer names table 2 (share false) none .wait := by
  have h : Start (Pool.Env.still Unit (share true)) names (heldTbl 0 predicate) 2 (share false) none PUnit.unit :=
    start_held (by simp [names]) (by simp [names]) (supp_subset form_sup)
  refine ⟨named, h.id, Tbl.supports_lkIns h.tbl (by simp [names]) ?_, h.part, h.tok, fun _ _ => rfl⟩
  intro π fix
  exact Prod.ext (form_sup π fix) (congrArg LockE.free (data_sup 0 π fix))

variable {T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml}

theorem acquire (v : Val ℕ) (e : T.lk.val 0 = some (predicate, .free (data v))) :
    TAct (thr ℕ).sem T (share false) (.acquire 0 (data v)) (T.lkIns 0 (predicate, .held)) (holding v) :=
  .acquire 0 (halfCell false predicate) _ rfl (join_comm (join_emp _)) e (join_comm (join_emp _)) (assemble v)

theorem release (v : Val ℕ) (e : T.lk.val 0 = some (predicate, .held)) :
    TAct (thr ℕ).sem T (holding v) (.release 0 (data v)) (T.lkIns 0 (predicate, .free (data v))) (share false) :=
  .release 0 (halfCell true predicate) _ rfl (join_comm (assemble v)) e (payload v)
    (join_emp _) (join_comm (join_emp _))

private theorem change_heap {σ : Config} {g z : Owned} (fit : FitsAt (thr ℕ).sem σ g z)
    (h : Heap ℕ) (ok : ∀ e, Join g.1 e z.1 → ∃ w, Join h e w) : Fits (thr ℕ).sem σ (h, g.2) := by
  obtain ⟨e, rest, j⟩ := Cfg.take_env fit.prod
  obtain ⟨w, hj⟩ := ok _ j.1
  have join : Join ((h, g.2) : Owned) e (w, z.2) := ⟨hj, j.2⟩
  have hprod := BigJoin.insert (Finset.notMem_erase _ _) (Cfg.env_others (g' := (h, g.2)) rest) join
  rw [Finset.insert_erase σ.env_mem_slots] at hprod
  obtain ⟨a, b, c, d⟩ := fit.agree
  exact ⟨_, hprod, ⟨a, b, c, d⟩, fit.good, fit.out⟩

theorem clear_fit {σ : Config} {z : Owned} (fit : FitsAt (thr ℕ).sem σ (holding (.num 1)) z) :
    Fits (thr ℕ).sem σ (holding (.num 0)) := by
  apply change_heap fit
  intro e j
  exact ⟨_, ⟨by simpa using j.1, rfl⟩⟩

theorem fits_payload (v : Val ℕ) (c : (thr ℕ).Tr Unit) :
    Fits (thr ℕ).sem (Cfg.one ((heldTbl 0 predicate).lkIns 0 (predicate, .free (data v)))
      2 c (share false) none) (share false) := by
  let σ := Cfg.one (heldTbl 0 predicate) 2 c (share false) none
  have f := fitsAt_held (W := Heap ℕ) (t := 2) (ℓ := 0) (_root_.SSA.Std.precise predicate) c
  have g : Fits (thr ℕ).sem σ (holding v) := by
    apply change_heap f
    intro e j
    have empty : e = emp := join_func (join_comm (join_emp e)) j
    rw [empty]
    exact ⟨_, join_emp _⟩
  obtain ⟨z, h⟩ := g
  have e : σ.lk.val 0 = some (predicate, .held) := FMap.val_single_self _ _
  exact (release v e).fitsAt_env trivial h

theorem fits : Fits (thr ℕ).sem initial (share false) :=
  fits_payload (.num 0) _

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
