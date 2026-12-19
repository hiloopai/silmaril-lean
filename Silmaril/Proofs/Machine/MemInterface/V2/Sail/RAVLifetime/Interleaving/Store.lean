module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Defs

/-! Identify the issuing thread and its clock from a real RAV step.
Other workers retain their own current parts. -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

variable {σ : Pool X} {w : Store} {κ : PUnit → Code X} {s z : Data} {q : Config X}

private theorem recover_step (node : Pending σ w κ) (h : Seen (config σ s) w.worker q) :
    ∃ z, Reply s w.event z ∧ q = config (σ.setTree (slot w.worker) (κ .unit)) z := by
  rcases s with ⟨V, m⟩
  rcases q with ⟨⟨τ, U⟩, n⟩
  obtain ⟨go, ne, diff⟩ := h
  generalize hb : (∅ : Finset Nat) = B at go
  cases go with
  | @base _ _ i k v κ' _ _ _ r U n act _ _ =>
    have same : slot w.worker = i := by
      by_contra d
      exact diff (Views.view_setView_of_ne _ d U).symm
    subst i
    have eq := Option.some.inj (n.symm.trans node)
    have ek : k = .write := Sum.inl.inj (SSA.Tree.node_kind_eq eq)
    subst k
    obtain ⟨rfl, rfl⟩ := SSA.Tree.node_mk_inj eq
    subst B
    cases r
    exact ⟨⟨_, _⟩, ⟨_, act, rfl⟩, rfl⟩
  | _ => exact (ne rfl).elim

private theorem changed (ans : Reply s w.event z) :
    s.mem ≠ z.mem ∧ s.view w.worker ≠ z.view w.worker := by
  obtain ⟨_, ⟨_, phase, hit, sub, _⟩, upd⟩ := ans
  obtain ⟨prev, entry, _⟩ := SSA.RAV.write_ne_none (phase.trans_ne (Option.some_ne_none _))
  obtain ⟨_, _, k, hk, gt, newer, rfl, out⟩ := SSA.RAV.write_mem entry phase hit sub
  constructor
  · intro e
    rw [e, out, SSA.RAV.wr_val_self] at entry
    have t := congrArg (fun h => h.val.lastTs) (Option.some.inj entry)
    rw [SSA.RAV.Hist.lastTs_one] at t
    exact newer.ne' t
  · intro e
    dsimp only [Data.view] at e
    rw [upd, Views.view_setView_self] at e
    have t := congrArg (fun h => h.ts w.cell.addr) e
    exact gt.ne (by simpa using t)

theorem seen_iff (node : Pending σ w κ) :
    Seen (config σ s) w.worker q ↔
      ∃ z, Reply s w.event z ∧ q = config (σ.setTree (slot w.worker) (κ .unit)) z := by
  refine ⟨recover_step node, ?_⟩
  rintro ⟨z, ans, rfl⟩
  refine ⟨?_, changed ans⟩
  obtain ⟨U, act, upd⟩ := ans
  unfold config
  rw [upd]
  exact .base node act (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)

theorem different {u v : Nat} (h : u ≠ v) : slot u ≠ slot v := by
  unfold slot Thr.main
  split <;> split <;> simp_all

/-- The original step determines its projection uniquely. -/
theorem unique_worker (node : Pending σ w κ) (h : Seen (config σ s) w.worker q)
    {j : Nat} (hj : Seen (config σ s) j q) : j = w.worker := by
  obtain ⟨u, ⟨U, _, eq⟩, rfl⟩ := (seen_iff node).1 h
  by_contra ne
  apply hj.2.2
  dsimp only [config]
  rw [eq, Views.view_setView_of_ne _ (different ne)]

theorem clock_iff {g : History} {v : Byte} (node : Pending σ w κ) (hold : Holds g s w.worker w.cell.addr v) :
    Seen (config σ s) w.worker q ↔
      ∃ k : Time, (s.view w.worker).ts w.cell.addr < k.val ∧
        q = config (σ.setTree (slot w.worker) (κ .unit)) (s.stamp w.worker w.cell.addr w.byte k) := by
  rw [seen_iff node]
  dsimp only [Store.event]
  simp only [write_iff hold]
  aesop

theorem insert_exchange {α : Type} (m : SSA.FMap Nat α) {a b : Nat} (ne : a ≠ b) (x y : α) :
    (m.insert a x).insert b y = (m.insert b y).insert a x := by
  apply SSA.FMap.ext_val
  funext z
  change (if z = b then some y else if z = a then some x else _) =
    (if z = a then some x else if z = b then some y else _)
  by_cases h : z = a <;> simp [h, ne]

theorem preserve {i a : Nat} {v : Byte} {g : History} (h : Holds g s i a v)
    (ne : i ≠ w.worker) (dis : a ≠ w.cell.addr) (k : Time) :
    Holds (wr g w.cell.addr k k.property (value w.byte) (s.view w.worker))
      (s.stamp w.worker w.cell.addr w.byte k) i a v := by
  obtain ⟨out, l, V, hm, hv⟩ := h
  refine ⟨?_, l, V, ?_, ?_⟩
  · change a ∉ insert w.cell.addr g.dom
    simp [dis, out]
  · dsimp only [Data.stamp]
    rw [hm]
    exact insert_exchange g dis _ _
  · dsimp only [Data.view, Data.stamp]
    rw [Views.view_setView_of_ne _ (different ne)]
    exact hv

theorem seen_payload (node : Pending σ w κ) (h : Seen (config σ s) w.worker q) :
    (SSA.RAV.erase q.2).val w.cell.addr = some (value w.byte) := by
  obtain ⟨z, ans, rfl⟩ := (seen_iff node).1 h
  obtain ⟨_, ⟨_, phase, hit, sub, _⟩, _⟩ := ans
  obtain ⟨_, entry, _⟩ := SSA.RAV.write_ne_none (phase.trans_ne (Option.some_ne_none _))
  obtain ⟨_, _, _, _, _, _, _, out⟩ := SSA.RAV.write_mem entry phase hit sub
  change (SSA.RAV.erase z.mem).val _ = _
  rw [out, SSA.RAV.erase_wr]
  exact ite_eq_left rfl

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Proofs
