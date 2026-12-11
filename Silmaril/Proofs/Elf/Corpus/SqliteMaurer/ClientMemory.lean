module

public import Silmaril.Elf.Corpus.SqliteMaurer.Client.Defs
public import Silmaril.Process.Mt.MaurerSqlite.Thms
public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Layout

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteMaurer.Client
open Silmaril.Elf.Corpus
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.X86 (Word)
open Silmaril.X86.Ext (loadN readWith_sub)

theorem stack_words {m : Memory} {sp : Word} (s : stack m sp) :
    m.readBytes (sp + 0).toNat 8 = some (Silmaril.Machine.LittleEndian.encodeWords [guardPC]) ∧
    m.readBytes (sp + 8).toNat 8 = some (Silmaril.Machine.LittleEndian.encodeWords [preparePC]) ∧
    m.readBytes (sp + 16).toNat 8 = some (Silmaril.Machine.LittleEndian.encodeWords [idlePC]) := by
  have fits := Memory.readWith_permitted s
  rw [Memory.Permitted, Memory.checkSpan_iff] at fits
  have limit : sp.toNat + 24 ≤ 2 ^ 64 := fits.2.1
  have advance (off : Nat) (h : off < 24) :
      (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · have h := readWith_sub s (offset := 0) (len := 8) (by decide) (by decide)
    change m.readBytes (sp + BitVec.ofNat 64 0).toNat 8 = _
    rw [advance 0 (by decide)]
    exact h
  · have h := readWith_sub s (offset := 8) (len := 8) (by decide) (by decide)
    change m.readBytes (sp + BitVec.ofNat 64 8).toNat 8 = _
    rw [advance 8 (by decide)]
    exact h
  · have h := readWith_sub s (offset := 16) (len := 8) (by decide) (by decide)
    change m.readBytes (sp + BitVec.ofNat 64 16).toNat 8 = _
    rw [advance 16 (by decide)]
    exact h

theorem image_frame {p : MaurerSqlite.Layout} {sp : Nat → Word} {n : Nat} {m m' : Memory}
    (image : Image p sp n m) (frame : m.WritesWithin m' (dbBytes p)) (safe : MaurerSqlite.DbSafe p m') :
    Image p sp n m' := by
  have frozenAt {w : Nat} (hw : frozen p sp n w) : ¬ dbBytes p w :=
    fun write => image.separateDb w write hw
  have codeFrame {r : X86.Decompile.Region} (inImage : ∀ w, covers r w → frozen p sp n w)
      (rloaded : r.LoadedIn m) : r.LoadedIn m' := by
    intro off len fit
    rw [frame.fetchBytes]
    · exact rloaded off len fit
    · intro i hi
      apply frozenAt (inImage _ _)
      dsimp only [covers]
      omega
  have fetchFrame {r : X86.Decompile.Region} (inImage : ∀ w, covers r w → frozen p sp n w)
      (rloaded : m.fetchBytes r.base r.bytes.length = some r.bytes) :
      m'.fetchBytes r.base r.bytes.length = some r.bytes := by
    rw [frame.fetchBytes]
    · exact rloaded
    · intro i hi
      apply frozenAt (inImage _ _)
      dsimp only [covers]
      omega
  have configSpan {a : MaurerPGA.Span MaurerSqlite.size} (which : a.handle = .config) (i : Nat)
      (hi : i < a.width) : MaurerSqlite.configAddresses p (p.address a.start + i) := by
    refine ⟨a.cell ⟨i, hi⟩, which, ?_⟩
    simp only [MaurerPGA.Placement.address, MaurerPGA.Span.start, MaurerPGA.Span.cell, Nat.add_assoc]
  have readConfig {a : MaurerPGA.Span MaurerSqlite.size} (which : a.handle = .config) :
      m'.readBytes (p.address a.start) a.width = m.readBytes (p.address a.start) a.width :=
    frame.readBytes (fun i hi => frozenAt (Or.inl (configSpan which i hi)))
  have enterSlot := (Proofs.Elf.Corpus.SqliteMaurer.slots p image.pinned).2.1
  have leaveSlot := (Proofs.Elf.Corpus.SqliteMaurer.slots p image.pinned).2.2
  have readEnter := readConfig (a := MaurerSqlite.mutexEnterCallback) rfl
  have readLeave := readConfig (a := MaurerSqlite.mutexLeaveCallback) rfl
  rw [enterSlot] at readEnter
  rw [leaveSlot] at readLeave
  change m'.readBytes SqliteStateOps.mutexEnterSlot 8 = m.readBytes SqliteStateOps.mutexEnterSlot 8 at readEnter
  change m'.readBytes SqliteMutex.slot.toNat 8 = m.readBytes SqliteMutex.slot.toNat 8 at readLeave
  have configMapped : (m'.readBytes SqliteStateOps.configBase SqliteStateOps.configSize).isSome := by
    rw [frame.readBytes]
    · exact image.configMapped
    · intro i hi
      apply frozenAt (Or.inl _)
      refine ⟨⟨.config, ⟨i, hi⟩⟩, rfl, ?_⟩
      change p.base .config + i = _
      rw [image.pinned]
  refine ⟨image.pinned, configMapped, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, image.separateStacks,
    image.separateDb, safe, (frame.permitted_iff _ _ _).2 image.connection.2⟩
  · exact codeFrame (fun _ hw => Or.inr (Or.inl hw)) image.sqlite.cache
  · exact codeFrame (fun _ hw => Or.inr (Or.inr (Or.inl hw))) image.sqlite.enter
  · exact codeFrame (fun _ hw => Or.inr (Or.inr (Or.inr (Or.inl hw)))) image.sqlite.leave
  · exact fetchFrame (r := ⟨_, _⟩) (fun _ hw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
      image.sqlite.callback
  · exact fetchFrame (r := ⟨_, _⟩) (fun _ hw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw))))))
      image.sqlite.plt
  · exact codeFrame (fun _ hw => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))))
      image.caller
  · change loadN m' (Wrapper.slot .enter) 8 = _
    unfold loadN
    rw [show (Wrapper.slot .enter).toNat = SqliteStateOps.mutexEnterSlot from rfl, readEnter]
    exact image.lock
  · refine ⟨?_, ?_⟩
    · change loadN m' SqliteMutex.slot 8 = _
      unfold loadN
      rw [readLeave]
      exact image.unlock.1
    · unfold loadN
      rw [frame.readBytes]
      · exact image.unlock.2
      · intro i hi
        apply frozenAt
        right; right; right; right; right; right; right; left
        change SqliteMutex.Unlock.jumpSlot.off ≤ SqliteMutex.Unlock.jumpSlot.off + i ∧
          SqliteMutex.Unlock.jumpSlot.off + i < SqliteMutex.Unlock.jumpSlot.off + 8
        omega
  · intro t ht
    unfold stack
    rw [frame.readBytes]
    · exact image.stackWords t ht
    · intro i hi
      apply frozenAt
      right; right; right; right; right; right; right; right
      exact ⟨t, ht, by omega, by omega⟩

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client
