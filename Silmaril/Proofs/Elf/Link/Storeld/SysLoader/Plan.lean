module

public import Silmaril.Elf.Link.Storeld.SysLoader.Replay
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.MapNode
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.FinishNode
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Filesystem
import Silmaril.Proofs.Elf.Link.Storeld.SysLoader.Layout

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process (Memory addressLimit)
open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines
open Silmaril.X86.Ext

private def ImageLocal (c : Closure) (i : c.Index) (P : Memory → Prop) : Prop :=
  ∀ a b, (∀ addr, c.InSpan i addr → SameMemoryAt a b addr) → P a → P b

private def Mapped (c : Closure) (i : c.Index) (mem : Memory) : Prop :=
  ∀ p ∈ (c.node i).image.loads,
    SegmentPermissions mem (c.node i).base p ∧ SegmentBytes mem (c.node i).base (c.node i).file p

private theorem mapped_local (c : Closure) (i : c.Index) : ImageLocal c i (Mapped c i) := by
  intro a b same was p hp
  obtain ⟨perms, bytes⟩ := was p hp
  refine ⟨?_, ?_⟩
  · intro v lo hi
    have h := (same _ (span_of_load (i := i) hp lo hi)).2
    obtain ⟨r, w, x⟩ := perms v lo hi
    exact ⟨(h .read).trans r, (h .write).trans w, (h .execute).trans x⟩
  · intro v lo hi
    exact (same _ (span_of_load (i := i) hp lo hi)).1.trans (bytes v lo hi)

private theorem loaded_local (c : Closure) (i : c.Index) : ImageLocal c i (NodeLoaded c i) := by
  intro a b same was
  obtain ⟨⟨bounds, perms, code, relro⟩, data, slots⟩ := was
  refine ⟨⟨bounds, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp v lo hi
    have h := (same _ (span_of_load (i := i) hp lo hi)).2
    obtain ⟨r, w, x⟩ := perms p hp v lo hi
    exact ⟨(h .read).trans r, (h .write).trans w, (h .execute).trans x⟩
  · intro p hp flags v lo hi
    exact (same _ (span_of_load (i := i) hp lo hi)).1.trans (code p hp flags v lo hi)
  · intro p hp flags v lo hi locked outside
    exact (same _ (span_of_load (i := i) hp lo hi)).1.trans (relro p hp flags v lo hi locked outside)
  · intro p hp v lo hi writable
    exact (same _ (span_of_load (i := i) hp lo hi)).1.trans (data p hp v lo hi writable)
  · intro slot j h
    obtain ⟨bound, get⟩ := slots slot j h
    refine ⟨bound, fun k hk => ?_⟩
    obtain ⟨inSpan, r, w, value⟩ := get k hk
    have agree := same _ inSpan
    exact ⟨inSpan, (agree.2 .read).trans r, (agree.2 .write).trans w, agree.1.trans value⟩

private theorem finish_phase {digest : DigestFn} {c : Closure} {i : c.Index} {keep : Nat → Prop}
    {schedule : Schedule} {place : c.Index → Placement} {s out : State} {es : List SyscallEffect}
    (valid : c.Valid) (placement : PlanPlacement schedule c place keep)
    (mapped : Mapped c i s.mem) (trace : Run digest (finishNode c i) es s out) :
    Framed (cleared i keep) es ∧ NodeLoaded c i out.mem := by
  obtain ⟨within, loaded⟩ := finish_node valid mapped trace
  have bound := valid.bounded i
  refine ⟨fun e he => ⟨(within e he).linear bound, ?_⟩, loaded⟩
  intro a ha
  apply (within e he).frame bound
  rcases ha with hk | ⟨j, hne, hj⟩
  · have h := placement.image i a hk
    unfold Closure.InSpan at h
    omega
  · exact span_outside valid hne hj

private theorem walk {digest : DigestFn} {c : Closure} {keep : Nat → Prop}
    {ops : c.Index → List Op} {P Q : c.Index → Memory → Prop}
    (plocal : ∀ i, ImageLocal c i (P i)) (qlocal : ∀ i, ImageLocal c i (Q i))
    (step : ∀ {i s out es}, FilesPresent c s.model → P i s.mem → Run digest (ops i) es s out →
      Framed (cleared i keep) es ∧ Q i out.mem)
    {order : List c.Index} (nodup : order.Nodup)
    {s out : State} {es : List SyscallEffect}
    (files : FilesPresent c s.model) (ready : ∀ i ∈ order, P i s.mem)
    (trace : Run digest (order.flatMap ops) es s out) :
    Framed keep es ∧ (∀ i ∈ order, Q i out.mem) ∧
      ∀ i, i ∉ order → ∀ a, c.InSpan i a → SameMemoryAt s.mem out.mem a := by
  induction order generalizing s es with
  | nil => cases trace; exact ⟨by simp [Framed], by simp, fun _ _ a _ => SameMemoryAt.refl _ a⟩
  | cons i order ih =>
    have ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    simp only [List.flatMap_cons] at trace
    obtain ⟨firstEs, restEs, mid, rfl, first, rest⟩ := run_split _ trace
    obtain ⟨hf, hq⟩ := step files (ready i (by simp)) first
    have same (j : c.Index) (hne : j ≠ i) (a : Nat) (ha : c.InSpan j a) :
        SameMemoryAt s.mem mid.mem a := hf.same first (.inr ⟨j, hne, ha⟩)
    have nextFiles : FilesPresent c mid.model := by
      intro j
      rw [run_filesystem first]
      exact files j
    obtain ⟨hr, obs, unchanged⟩ := ih nodup nextFiles (fun j hj =>
      plocal j _ _ (same j (by rintro rfl; exact fresh hj)) (ready j (by simp [hj]))) rest
    refine ⟨(show Framed keep firstEs from fun e he =>
      ⟨(hf e he).1, fun a ha => (hf e he).2 a (.inl ha)⟩).append hr, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with eq | hj
      · subst j
        exact qlocal i _ _ (unchanged i fresh) hq
      · exact obs j hj
    · intro j hj a ha
      have ne : j ≠ i := by rintro rfl; exact hj (by simp)
      exact (same j ne a ha).trans (unchanged j (fun h => hj (by simp [h])) a ha)

private theorem plan_result {c : Closure} {digest : DigestFn} {effects : List SyscallEffect}
    {s out : State} {keep : Nat → Prop}
    (valid : c.Valid) (files : FilesPresent c s.model)
    (schedule : Schedule) (order : List c.Index) (place : c.Index → Placement)
    (placement : PlanPlacement schedule c place keep) (ordered : PlanOrder schedule c order)
    (trace : Run digest (plan schedule c order place) effects s out) :
    Framed keep effects ∧ ∀ i, NodeLoaded c i out.mem := by
  cases schedule with
  | topological =>
    obtain ⟨frame, result, _⟩ := walk (P := fun _ _ => True) (Q := NodeLoaded c)
      (fun _ _ _ _ h => h) (loaded_local c)
      (fun {i s out es} files _ both => by
        obtain ⟨mapEs, finishEs, mid, rfl, mapping, finishing⟩ := run_split (mapNode .topological (c.node i) (place i)) both
        obtain ⟨hf, mapped⟩ := map_node valid placement files mapping
        obtain ⟨hg, result⟩ := finish_phase valid placement mapped finishing
        exact ⟨hf.append hg, result⟩)
      (List.nodup_finRange _) files (fun _ _ => trivial) trace
    exact ⟨frame, fun i => result i (List.mem_finRange i)⟩
  | upstream =>
    have ⟨nodup, all⟩ := ordered rfl
    obtain ⟨mapEs, finishEs, mid, rfl, mapping, finishing⟩ :=
      run_split (order.flatMap fun i => mapNode .upstream (c.node i) (place i)) trace
    obtain ⟨hf, mapped, _⟩ := walk (P := fun _ _ => True) (Q := Mapped c)
      (fun _ _ _ _ h => h) (mapped_local c)
      (fun file _ run => map_node valid placement file run)
      nodup files (fun _ _ => trivial) mapping
    have nextFiles : FilesPresent c mid.model := by
      intro i
      rw [run_filesystem mapping]
      exact files i
    obtain ⟨hg, result, _⟩ := walk (P := Mapped c) (Q := NodeLoaded c)
      (mapped_local c) (loaded_local c)
      (fun _ mapped run => finish_phase valid placement mapped run) nodup nextFiles mapped finishing
    exact ⟨hf.append hg, fun i => result i (all i)⟩

theorem plan_effects {c : Closure} {digest : DigestFn} {effects : List SyscallEffect}
    {s out : State} {keep : Nat → Prop}
    (valid : c.Valid) (files : FilesPresent c s.model)
    (schedule : Schedule) (order : List c.Index) (place : c.Index → Placement)
    (placement : PlanPlacement schedule c place keep) (ordered : PlanOrder schedule c order)
    (trace : Run digest (plan schedule c order place) effects s out) :
    ∀ e ∈ effects, LinearEffect e ∧ ∀ a, keep a → MemoryEffectFrame e a :=
  (plan_result valid files schedule order place placement ordered trace).1

theorem plan_sound {c : Closure} {digest : DigestFn} {effects : List SyscallEffect}
    {s out : State} {keep : Nat → Prop} (core : Silmaril.X86.State)
    (valid : c.Valid) (files : FilesPresent c s.model)
    (schedule : Schedule) (order : List c.Index) (place : c.Index → Placement)
    (placement : PlanPlacement schedule c place keep) (ordered : PlanOrder schedule c order)
    (trace : Run digest (plan schedule c order place) effects s out) :
    StoreldLoaded c ⟨core, out.mem⟩ ∧
      (∀ a, keep a → SameMemoryAt s.mem out.mem a) ∧ out.model.fsys.image = s.model.fsys.image := by
  have combined := plan_result valid files schedule order place placement ordered trace
  obtain ⟨frame, result⟩ := combined
  refine ⟨⟨valid, ⟨fun i => (result i).resident, ?_, ?_⟩, fun i => (result i).data⟩,
    fun a ha => frame.same trace ha, run_filesystem trace⟩
  · intro i slot j h
    obtain ⟨bound, obs⟩ := (result i).slots slot j h
    show out.mem.readWith .read (c.slotAddress i slot).toNat 8 = _
    rw [← length_leBytes (c.node j).base 8]
    apply Memory.readWith_eq
    · rw [Memory.Permitted, Memory.checkSpan_iff, length_leBytes]
      exact ⟨by omega, bound, fun k hk => (obs k hk).2.1⟩
    · intro k hk
      have hk' : k < 8 := by simpa using hk
      rw [(obs k hk').2.2.2, List.getElem?_eq_getElem hk]
  · intro i slot j h k hk
    have see := ((result i).slots slot j h).2 k hk
    exact ⟨see.1, see.2.2.1⟩

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
