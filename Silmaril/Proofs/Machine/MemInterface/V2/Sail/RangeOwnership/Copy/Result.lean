module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Domain
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Bytes
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Entry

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

open scoped Pointwise
open SchedulerRA (agrees value)
open RAModelBridge (Exits)
variable {d : MixedScheduler.Source PUnit} {B : Finset Nat} {z : PUnit}

-- A fresh child identifier cannot move a live address. Pull the
-- postcondition back along the renaming at each such address.
theorem ra_result (i : Input l j n γ s m) (exit : Exits s.root (source l j n γ s) B z d) :
    agrees (updated j n m) d.mem.heap := by
  obtain ⟨dom, fresh⟩ := domain i.layout exit.1
  obtain ⟨D, y, h', w, eq, _, _, frame, h, τ, ⟨O, hp⟩, sub⟩ := (total i).post _ _ _ exit
  obtain ⟨g, split, same⟩ := (post_iff i.layout _).mp hp
  have gh : h = g := congrArg (fun p => p.1.1) same
  subst g
  obtain ⟨π, renamed, fixed⟩ := Res.mk_eq_mk.mp eq
  have perm : π • d.mem.heap = w := congrArg Prod.snd renamed
  have inv : d.mem.heap = π⁻¹ • w := by rw [← perm, inv_smul_smul]
  intro x
  by_cases live : x ∈ s.memory.heap.dom
  · have support : x ∈ supp (𝔸 := Nat) (z, d.mem.heap) := by
      rw [supp_prod]
      exact Finset.mem_union_right _ (Heap.dom_subset_supp _ (dom.symm ▸ live))
    have fix := (fixed x support).1 (Finset.disjoint_right.mp fresh live)
    rw [inv, Heap.smul_val, inv_inv, fix, final_byte i split sub frame live]
    cases updated j n m x <;> rfl
  · rw [Heap.val_eq_none (dom.symm ▸ live), absent i live]; rfl

-- Numerically encoded heaps contain no private names even as stored values.
theorem standard_result {w : Heap Nat} (i : Input l j n γ s m)
    (exit : (model Nat).Mt.withSched.Exits (SSA.run (source l j n γ s).pool) s.memory.heap B z w) :
    agrees (updated j n m) w := by
  obtain ⟨D, y, c, he, eq⟩ := (RAModelBridge.exits_iff (total i).certified (Res.mk B (z, w))).mpr
    ⟨B, z, w, exit, rfl⟩
  have obs := ra_result i he
  obtain ⟨dom, fresh⟩ := domain i.layout he.1
  obtain ⟨π, renamed, fixed⟩ := Res.mk_eq_mk.mp eq.symm
  have perm : π • c.mem.heap = w := congrArg Prod.snd renamed
  have same : π • c.mem.heap = c.mem.heap := by
    apply Heap.smul_eq_self
    intro a ha
    rcases Finset.mem_union.mp ha with live | stored
    · have support : a ∈ supp (𝔸 := Nat) (y, c.mem.heap) := by
        rw [supp_prod]
        exact Finset.mem_union_right _ (Heap.dom_subset_supp _ live)
      exact (fixed a support).1 (Finset.disjoint_right.mp fresh (dom ▸ live))
    · obtain ⟨x, hx⟩ := Heap.mem_rng.mp stored
      rw [obs x] at hx
      cases u : updated j n m x <;> simp [u, value] at hx
  rwa [← perm, same]

open Silmaril.X86.MemoryModel.Tso (Execution)
open RaceUB
open InfiniteScheduler (RawState raw)
open MixedScheduler (site)
variable {y : RawState PUnit} {es : List (Action Nat)}
  {b : RaceLadder.Model} {v : Store b}

-- Start with an arbitrary raw path. Obtain one SC replay and actual
-- source exits. No supplied permission, race or live-address proof.
theorem raw_result (i : Input l j n γ s m)
    (sched : Visible.Runs (Protocol.schedule (raw s.root)) (initial l j n γ s) es y)
    (exec : Execution (RangeOwnership.step b) (origin b m) es v)
    (done : y.1.pool.Done .unit) :
    ∃ r B d, observe b r v = updated j n m ∧ At s.root y.1 (updated j n m) r ∧
      MixedScheduler.Path s.root (source l j n γ s) es B d ∧ site d = y.1 ∧
      agrees (updated j n m) d.mem.heap ∧ Exits s.root (source l j n γ s) B .unit d ∧
      (model Nat).Mt.withSched.Exits (SSA.run (source l j n γ s).pool) s.memory.heap B .unit d.mem.heap := by
  have hc := total i
  obtain ⟨o, start⟩ := of_certified hc.certified i.bytes
  obtain ⟨r, _, inv, ctl, mem⟩ := annotate_prefix (static i.layout) start sched exec
  obtain ⟨B, d, path, eq, bytes⟩ := MixedScheduler.replay (c := source l j n γ s)
    ctl mem rfl hc.certified.1 (Finset.subset_insert ..) i.bytes (.inr hc.safe)
  have pool : d.pool = y.1.pool := congrArg MixedScheduler.Site.pool eq
  obtain ⟨ra, std⟩ := MixedScheduler.exit path (pool.symm ▸ done)
  have out := ra_result i ra
  have same : observe b r v = updated j n m :=
    funext fun x => encode_inj ((bytes x).symm.trans (out x))
  exact ⟨r, B, d, same, same ▸ inv, path, eq, out, ra, std⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
