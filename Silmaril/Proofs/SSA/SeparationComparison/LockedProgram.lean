module

public import Silmaril.SSA.MemoryDialects.Typed.Examples.Thms
public import Silmaril.SSA.RAModelBridge.Spin.Thms

/-! Transport both schedules of Neel Krishnaswami's `Std.prog2` from
MemoryDialects to the RA lock table and the private CAS implementation.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom RAModelBridge

variable {root : ℕ} {g : Heap ℕ} {x : Val ℕ} {B : Finset ℕ}

open Silmaril.SSA.MemoryDialects.Typed.Examples (prog2_returns locking_runs)

private theorem full {c : Tree (schedSig ℕ (Std.model ℕ).sig).R (Val ℕ)} {h : Heap ℕ}
    (hr : (Std.model ℕ).Mt.withSched.Exits c g B x h) :
    (Std.model ℕ).M.withSched.Exits c g B x h := by
  induction hr with
  | ret => exact .ret ..
  | step s _ ih => exact .step ((Std.model ℕ).mt_sub.withSched.step s) ih

theorem lock_returns {d : Config ℕ (Val ℕ)}
    (ex : Exits root (start root (Std.prog2.den PUnit.unit) g) B x d) :
    x = .num 0 ∨ x = .num 1 :=
  prog2_returns (full (exits_project (lock_total root g).certified ex))

private theorem witness (root : ℕ) (first : Bool) :
    ∃ B d, Exits root (start root (Std.prog2.den PUnit.unit) Heap.empty) B (.num first.toNat) d ∧
      d.mem.heap = Heap.empty := by
  let c := start root (Std.prog2.den PUnit.unit) Heap.empty
  have ht := lock_total root Heap.empty
  have nf : ¬ (Std.model ℕ).Mt.withSched.Faults (SSA.run c.pool) Heap.empty :=
    fun bad => ht.safe ((faults_iff (initial_wf _) (fun _ _ hr =>
      certified_current (run_certified ht.certified hr))).mpr bad)
  obtain ⟨_, _, _, _, _, _, _, _, _, hr⟩ := locking_runs first
  have h := (Std.model ℕ).mt_sub.withSched.exits_of hr nf
  obtain ⟨B, x, d, ex, eq⟩ := (exits_iff ht.certified _).mpr ⟨_, _, _, h, rfl⟩
  obtain ⟨π, ev, _⟩ := Res.mk_eq_mk.mp eq
  have val : Val.num first.toNat = x := congrArg Prod.fst ev
  have heap : Heap.empty = d.mem.heap := congrArg Prod.snd ev
  exact ⟨B, d, val.symm ▸ ex, heap.symm⟩

theorem lock_values (root : ℕ) (x : Val ℕ) :
    (∃ B d, Exits root (start root (Std.prog2.den PUnit.unit) Heap.empty) B x d ∧
      d.mem.heap = Heap.empty) ↔ x = .num 0 ∨ x = .num 1 := by
  constructor
  · rintro ⟨_, _, ex, _⟩
    exact lock_returns ex
  · rintro (rfl | rfl)
    · exact witness root false
    · exact witness root true

theorem spin_returns {d : Spin.State ℕ (Val ℕ)}
    (ex : Spin.Exits root (Spin.encode (start root (Std.prog2.den PUnit.unit) g)) B x d) :
    x = .num 0 ∨ x = .num 1 := by
  have h := Spin.exits_iff.mp ⟨d, ex, rfl⟩
  rw [Spin.decode_encode] at h
  exact lock_returns h

theorem spin_values (root : ℕ) (x : Val ℕ) :
    (∃ B d, Spin.Exits root (Spin.encode (start root (Std.prog2.den PUnit.unit) Heap.empty)) B x d ∧
      d.mem.heap = Heap.empty) ↔ x = .num 0 ∨ x = .num 1 := by
  constructor
  · rintro ⟨_, _, ex, _⟩
    exact spin_returns ex
  · intro hv
    obtain ⟨B, d, ex, emp⟩ := (lock_values root x).mpr hv
    rw [← Spin.decode_encode (start root (Std.prog2.den PUnit.unit) Heap.empty)] at ex
    obtain ⟨t, ht, rfl⟩ := Spin.exits_iff.mpr ex
    exact ⟨B, t, ht, emp⟩

end SSA.SeparationComparison.Proofs
