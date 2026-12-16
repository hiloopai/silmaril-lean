module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Schedule
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Protocol

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start)
open Silmaril.X86.MemoryModel.Tso (Mem)
open Silmaril.SSA.RangeCSL (In)
variable {γ : (model Nat).env Γ} {s : Start Nat} {m : Mem}

open Silmaril.X86.MemoryModel.Tso RaceUB
open InfiniteScheduler (raw)
open MixedScheduler (site)
variable {k t : Nat}

theorem runs (i : Input l j (k + 1) γ s m) (fits : Fits j (k + 1))
    (fresh : t ∉ (source l j (k + 1) γ s).known) :
    let x := initial l j (k + 1) γ s
    let c := source l j (k + 1) γ s
    let es := word j s.root t k
    let v := updated j (k + 1) m
    ∃ y o r B d, At s.root x.1 m o ∧ y.1.pool.Done .unit ∧ y.2.status t = .joined ∧
      Visible.Runs (Protocol.schedule (raw s.root)) x es y ∧
      (∀ b p, MixedScheduler.Checked b p s.root (label x o) (label y r) m es v) ∧
      MixedScheduler.Path s.root c es B d ∧ site d = y.1 ∧ SchedulerRA.agrees v d.mem.heap ∧
      RAModelBridge.Exits s.root c B .unit d ∧
      (model Nat).Mt.withSched.Exits (SSA.run c.pool) s.memory.heap B .unit d.mem.heap := by
  have ne : t ≠ s.root := fun eq => fresh (eq.symm ▸ Finset.mem_insert_self ..)
  obtain ⟨q, pool, done⟩ := issues i fresh
  obtain ⟨w, prot, joined⟩ := ready (l := l) (γ := γ) ne fits
  obtain ⟨u, mem⟩ := memory (t := t) i
  obtain ⟨o, inv⟩ := of_certified (total i).certified i.bytes
  obtain ⟨ctl, r, _, run⟩ := realize (x := initial l j (k + 1) γ s) (y := (q, w)) inv pool prot mem
  obtain ⟨_, B, d, out, _, path⟩ := raw_result (b := .sc) i ctl mem done
  change u = updated j (k + 1) m at out
  rw [out] at run
  exact ⟨(q, w), o, r, B, d, inv, done, joined, ctl, run, path⟩

-- readMem traverses the destination in ascending order, independently
-- of the order of load/store pairs in the program.
private theorem sequence {u v : Mem} {a b : Nat}
    (cells : ∀ k < n, ∃ z, u (a + k) = some z ∧ v (b + k) = some z) :
    ∃ bs, bs.length = n ∧ readMem u a n = some bs ∧ readMem v b n = some bs := by
  induction n generalizing a b with
  | zero => exact ⟨[], rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, gz⟩ := cells 0 (by omega)
    simp only [Nat.add_zero] at hz gz
    have more (k : Nat) (h : k < n) := cells (1 + k) (by omega)
    simp only [← Nat.add_assoc] at more
    obtain ⟨bs, len, hu, hv⟩ := ih more
    exact ⟨z :: bs, by simp [len], by simp [readMem, hz, hu], by simp [readMem, gz, hv]⟩

theorem readback (i : Input l j n γ s m) :
    ∃ bs, bs.length = n ∧ readMem m j.src n = some bs ∧
      readMem (updated j n m) j.dst n = some bs ∧ readMem (updated j n m) j.src n = some bs := by
  obtain ⟨sep, peer, _⟩ := separated i
  have orig (k : Nat) (hk : k < n) := input_byte i (.inl (show In j.src n (j.src + k) by unfold In; omega))
  obtain ⟨bs, len, src, dst⟩ := sequence (n := n) (u := m) (a := j.src) (v := updated j n m) (b := j.dst)
    (fun k hk => ⟨_, orig k hk, by simp [updated, In, hk, orig k hk]⟩)
  have kept (k : Nat) (hk : k < n) : updated j n m (j.src + k) = some (j.before (j.src + k)) := by
    have away : ¬ In j.dst n (j.src + k) := by unfold In; omega
    have diff : j.src + k ≠ j.peer := by unfold In at peer; omega
    simp [updated, away, diff, orig k hk]
  obtain ⟨cs, _, eq, keep⟩ := sequence (fun k hk => ⟨_, orig k hk, kept k hk⟩)
  exact ⟨bs, len, src, dst, keep.trans (eq.symm.trans src)⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
