module

public import Silmaril.Elf.Link.Storeld.Compose.Defs
public import Silmaril.Elf.Link.Storeld.Loader.Thms

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Dyn.LibMod (LibModule KeepsR)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.X86
open Silmaril.Process (Memory)
open Silmaril.Machine.Execution (run run_add)

private theorem page_le (v : Nat) : v ≤ pageUp v := by
  unfold pageUp pageDown pageSize
  have h := Nat.mod_add_div (v + 4096 - 1) 4096
  have h' := Nat.mod_lt (v + 4096 - 1) (by decide : 0 < 4096)
  omega

private theorem load_max {im : Image} {p : Silmaril.Elf.Link.DynElf.Elf.Phdr} (h : p ∈ im.loads) :
    p.vaddr + p.memsz ≤ im.maxEnd := by
  have foldBound (ps : List Silmaril.Elf.Link.DynElf.Elf.Phdr) (n : Nat) :
      n ≤ ps.foldl (fun acc q => max acc (pageUp (q.vaddr + q.memsz))) n := by
    induction ps generalizing n with
    | nil => exact Nat.le_refl _
    | cons q qs ih => exact (Nat.le_max_left _ _).trans (ih _)
  have elemBound (ps : List Silmaril.Elf.Link.DynElf.Elf.Phdr) (n : Nat) (hp : p ∈ ps) :
      pageUp (p.vaddr + p.memsz) ≤
        ps.foldl (fun acc q => max acc (pageUp (q.vaddr + q.memsz))) n := by
    induction ps generalizing n with
    | nil => simp at hp
    | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact (Nat.le_max_right _ _).trans (foldBound qs _)
      · exact ih _ hmem
  exact (page_le _).trans (elemBound im.loads 0 h)

private theorem image_span {c : Closure} {i : c.Index} {p : Silmaril.Elf.Link.DynElf.Elf.Phdr} {v : Nat}
    (hp : p ∈ (c.node i).image.loads) (hv : v < p.vaddr + p.memsz) :
    c.InSpan i ((c.node i).base.toNat + v) :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (hv.trans_le (load_max hp)) _⟩

private theorem owns_span {c : Closure} {i : c.Index} {a : Nat}
    (h : (c.node i).image.owns (c.node i).base a) : c.InSpan i a := by
  obtain ⟨p, hp, v, _, hv, rfl, _⟩ := h
  exact image_span hp hv

private theorem spans_apart {c : Closure} (valid : c.Valid) {i j : c.Index} (hne : i ≠ j)
    {a : Nat} (hi : c.InSpan i a) (hj : c.InSpan j a) : False := by
  obtain ⟨hi₁, hi₂⟩ := hi
  obtain ⟨hj₁, hj₂⟩ := hj
  rcases valid.disjoint i j hne with h | h <;> omega

private theorem owns_writable {c : Closure} {m : MState} (resident : StoreldResident c m)
    {i : c.Index} {a : Nat} (h : (c.node i).image.owns (c.node i).base a) :
    m.memory.permits .write a = true := by
  obtain ⟨p, hp, v, hlo, hhi, rfl, hwrite⟩ := h
  exact ((resident.images i).permissions p hp v hlo hhi).2.1.trans hwrite

private theorem through_mono {c : Closure} {i j : c.Index} {scratch : Nat → Prop}
    (lt : i.val ≤ j.val) {a : Nat} (h : c.Through scratch i a) : c.Through scratch j a := by
  rcases h with hs | ⟨k, hk, hown⟩
  · exact Or.inl hs
  · exact Or.inr ⟨k, hk.trans lt, hown⟩

private theorem resident_frame {c : Closure} {s t : MState} {i : c.Index}
    {scratch : Nat → Prop} (hs : c.ScratchApart scratch) (resident : StoreldResident c s)
    (h : Memory.WritesWithin s.memory t.memory (c.Through scratch i)) :
    StoreldResident c t := by
  have frozen (j : c.Index) (a : Nat) (span : c.InSpan j a)
      (locked : s.memory.permits .write a = false) : ¬ c.Through scratch i a := by
    rintro (stk | ⟨k, _, own⟩)
    · exact hs a stk j span
    · exact Bool.noConfusion (locked.symm.trans (owns_writable resident own))
  constructor
  · intro j
    have hj := resident.images j
    refine ⟨hj.bounded, ?_, ?_, ?_⟩
    · intro p hp v lo hi
      simp only [h.permits]
      exact hj.permissions p hp v lo hi
    · intro p hp flag v lo hi
      have noWrite : s.memory.permits .write ((c.node j).base.toNat + v) = false := by
        simpa [Image.writable, flag] using (hj.permissions p hp v lo hi).2.1
      rw [h.2 _ (frozen j _ (image_span hp hi) noWrite)]
      exact hj.code p hp flag v lo hi
    · intro p hp flag v lo hi lock out
      have noWrite : s.memory.permits .write ((c.node j).base.toNat + v) = false := by
        simpa [Image.writable, lock] using (hj.permissions p hp v lo hi).2.1
      rw [h.2 _ (frozen j _ (image_span hp hi) noWrite)]
      exact hj.relro p hp flag v lo hi lock out
  · intro j slot k edge
    rw [h.readBytes (fun off ho =>
      let pair := resident.locked j slot k edge off ho
      frozen j _ pair.1 pair.2)]
    exact resident.slot j slot k edge
  · intro j slot k edge off ho
    rw [h.permits]
    exact resident.locked j slot k edge off ho

private theorem keeps_of_writes {P : Nat → Prop} {s t : Memory} {F : Nat → Prop}
    (h : Memory.WritesWithin s t F) (out : ∀ a, P a → ¬ F a) : KeepsR P s t :=
  fun a ha => ⟨fun _ => h.2 a (out a ha), fun acc => h.permits acc a⟩

private theorem local_invariants {c : Closure} {M : c.Components} {i : c.Index}
    {s t : PState} {scratch : Nat → Prop} (valid : c.Valid) (hs : c.ScratchApart scratch)
    (live : c.Invariants M s) (localInv : (M i).lib.Inv t)
    (frame : Memory.WritesWithin s.m.memory t.m.memory
      (fun a => scratch a ∨ (c.node i).image.owns (c.node i).base a))
    (ghost : t.g = s.g) (fs : t.m.core.fsBase = s.m.core.fsBase) : c.Invariants M t := by
  intro j
  by_cases eq : i = j
  · subst j
    exact localInv
  · have keeps := keeps_of_writes frame (P := (M j).lib.own s) (by
      intro a ha
      have span := owns_span ((M j).own s a |>.mp ha)
      rintro (stk | own)
      · exact hs a stk j span
      · exact spans_apart valid eq (owns_span own) span)
    have hg : (M j).lib.gEq s.g t.g := ghost ▸ (M j).lib.gEq_refl t.g
    exact ((M j).lib.local_ s t keeps fs hg (live j)).1

private theorem call_input_stub (s : PState) (stub : Stub) (target : Word) :
    callInput { s with m := stub.result target s.m } = callInput s := by
  simp [callInput, Stub.result, State.write]

private def Realises (c : Closure) (M : c.Components) (scratch : Nat → Prop) (i : c.Index) : Prop :=
  ∀ off, (c.node i).image.EntryAt off → ∀ s,
    s.m.core.rip = (c.node i).base + BitVec.ofNat 64 off →
    StoreldResident c s.m → c.Invariants M s → ((M i).exports off).Requires s →
    c.Runs M scratch i s (((M i).exports off).Ensures s)

private theorem checked_run {c : Closure} {M : c.Components} {scratch : Nat → Prop}
    {i : c.Index} {goal : PState → Prop} {s : PState}
    (valid : c.Valid) (stack : c.ScratchApart scratch) (matchImport : c.Matches M)
    (lower : ∀ j : c.Index, j.val < i.val → Realises c M scratch j)
    (proof : Checked (c.node i).file (M i) scratch goal s) :
    StoreldResident c s.m → c.Invariants M s → c.Runs M scratch i s goal := by
  induction proof with
  | done exit =>
    exact fun resident inv => ⟨0, _, rfl, exit, resident, inv, .refl _ _, rfl, rfl⟩
  | @step s t _ _ _ step ghost fs writes localInv _ ih =>
    intro resident inv
    have wide : Memory.WritesWithin s.m.memory t.m.memory (c.Through scratch i) :=
      writes.mono fun _ ha => ha.elim Or.inl fun own => Or.inr ⟨i, Nat.le_refl _, own⟩
    obtain ⟨n, last, execution, done, resident', inv', frame, hg, hf⟩ :=
      ih (resident_frame stack resident wide) (local_invariants valid stack inv localInv writes ghost fs)
    exact ⟨n + 1, last, by simpa [run, step] using execution, done, resident', inv',
      wide.trans frame, hg.trans ghost, hf.trans fs⟩
  | @invoke s stub hs pc pre _ ih =>
    intro resident inv
    obtain ⟨j, edge, earlier, exported, same⟩ := matchImport i stub.imported hs.imported
    let mid : PState := { s with m := stub.result (c.node j).base s.m }
    have stubRun : run Open9.step stub.steps s.m = some mid.m :=
      resident.stub_run hs edge pc
    have input : callInput mid = callInput s := call_input_stub s stub _
    have pre' : ((M j).exports stub.imported.offset).Requires mid := by
      rw [← same, CallContract.Requires, input]
      exact pre
    have stubFrame : Memory.WritesWithin s.m.memory mid.m.memory (c.Through scratch i) :=
      .refl _ _
    have midInv : c.Invariants M mid := by
      intro k
      exact ((M k).lib.local_ s mid (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
        rfl ((M k).lib.gEq_refl _) (inv k)).1
    obtain ⟨n, t, calleeRun, post, resident', inv', frame, ghost, fs⟩ :=
      lower j earlier _ (.inl exported) mid rfl ⟨resident.images, resident.slot, resident.locked⟩ midInv pre'
    have abstractPost : ((M i).imports stub.imported.slot stub.imported.offset).Ensures s t := by
      rw [same, CallContract.Ensures, ← input]
      exact post
    have keeps : KeepsR ((M i).lib.own s) s.m.memory t.m.memory :=
      keeps_of_writes frame (by
        intro a ha
        have span := owns_span ((M i).own s a |>.mp ha)
        rintro (stk | ⟨k, hk, own⟩)
        · exact stack a stk i span
        · exact spans_apart valid (by intro eq; subst k; omega) span (owns_span own))
    obtain ⟨fuel, last, exec, goalOk, res, invLast, writes, sameGhost, sameFs⟩ :=
      ih t abstractPost ghost fs keeps (inv' i) (resident'.images i) resident' inv'
    have wide := frame.mono (fun _ ha => through_mono (Nat.le_of_lt earlier) ha)
    refine ⟨stub.steps + (n + fuel), last, ?_, goalOk, res, invLast,
      (stubFrame.trans wide).trans writes, sameGhost.trans ghost, sameFs.trans fs⟩
    simp [run_add, stubRun, calleeRun, exec]

private theorem realise_all {c : Closure} {M : c.Components} {scratch : Nat → Prop}
    (valid : c.Valid) (stack : c.ScratchApart scratch) (matchImport : c.Matches M)
    (proofs : ∀ i, (M i).Verified (c.node i).file scratch) (i : c.Index) :
    Realises c M scratch i := by
  generalize hv : i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    intro off entry s pc resident inv pre
    apply checked_run valid stack matchImport (fun j hj => ih j.val (hv ▸ hj) j rfl)
      (proofs i off entry s pc (resident.images i) (inv i) pre) resident inv

theorem separation_inv {c : Closure} {M : c.Components} {s : PState} :
    (c.separation M).Inv s ↔ c.Invariants M s := by
  have foldInv (mods : List LibModule) :
      (mods.foldr LibModule.sep emptyModule).Inv s ↔ ∀ L ∈ mods, L.Inv s := by
    induction mods with
    | nil => simp [emptyModule]
    | cons m ms ih => simp [LibModule.sep, ih]
  unfold Closure.separation Closure.Invariants
  simp [foldInv]

theorem link {c : Closure} {M : c.Components} {scratch : Nat → Prop}
    (proofs : ∀ i, (M i).Verified (c.node i).file scratch)
    (matching : c.Matches M) (stack : c.ScratchApart scratch)
    {i : c.Index} {off : Nat} {s : PState}
    (loaded : StoreldLoaded c s.m) (inv : (c.separation M).Inv s)
    (entry : (c.node i).image.EntryAt off)
    (pc : s.m.core.rip = (c.node i).base + BitVec.ofNat 64 off)
    (pre : ((M i).exports off).Requires s) :
    c.Runs M scratch i s (((M i).exports off).Ensures s) :=
  realise_all loaded.valid stack matching proofs i off entry s pc loaded.resident (separation_inv.mp inv) pre

end Silmaril.Proofs.Elf.Link.Storeld
