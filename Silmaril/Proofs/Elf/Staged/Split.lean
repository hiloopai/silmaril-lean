module

public import Silmaril.Elf.Staged.Split.Defs

/-! # Splitting a parse into stage views: proofs

Proofs for `Silmaril.Elf.Staged.Split.Thms` (standard axioms only): the layout, the bodies and
the loader view determine a parse; `Layout.offsetOf` is `File.vToOff`; `vaddrOf` inverts
`offsetOf` on file-disjoint loads.
-/

@[expose] public section

namespace Silmaril.Proofs.Elf.Staged.Split

open Silmaril.Elf
open Silmaril.Elf.Staged
open Silmaril.Formats.ELF (ProgramHeader)

theorem zipWith_split : ∀ (ss : List Section),
    (ss.map fun s => (⟨s.header, s.name⟩ : Sec)).zipWith (fun s b => (⟨s.header, s.name, b⟩ : Section))
      (ss.map (·.body)) = ss
  | [] => rfl
  | _ :: ss => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_split ss]

theorem assemble_split (A : File) : A.layout.assemble A.bodies A.loader = A := by
  cases A
  simp only [Layout.assemble, File.layout, File.bodies, File.loader, zipWith_split]

theorem secs_zipWith : ∀ (secs : List Sec) (bodies : List Body), bodies.length = secs.length →
    ((secs.zipWith (fun s b => (⟨s.header, s.name, b⟩ : Section)) bodies).map
      fun s => (⟨s.header, s.name⟩ : Sec)) = secs ∧
    (secs.zipWith (fun s b => (⟨s.header, s.name, b⟩ : Section)) bodies).map (·.body) = bodies
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: secs, _ :: bodies, h => by
    have ih := secs_zipWith secs bodies (by simpa using h)
    simp only [List.zipWith_cons_cons, List.map_cons, ih.1, ih.2, and_self]

theorem layout_assemble {L : Layout} {bodies : List Body} (ld : Loader)
    (h : bodies.length = L.sections.length) : (L.assemble bodies ld).layout = L := by
  have := (secs_zipWith L.sections bodies h).1
  cases L
  simp only [Layout.assemble, File.layout] at this ⊢
  rw [this]

theorem bodies_assemble {L : Layout} {bodies : List Body} (ld : Loader)
    (h : bodies.length = L.sections.length) : (L.assemble bodies ld).bodies = bodies :=
  (secs_zipWith L.sections bodies h).2

theorem split_inj {A B : File} :
    A = B ↔ A.layout = B.layout ∧ A.bodies = B.bodies ∧ A.loader = B.loader := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  rw [← assemble_split A, ← assemble_split B, h₁, h₂, h₃]

theorem offsetOf_layout (A : File) (v : Nat) : A.layout.offsetOf v = A.vToOff v := by
  simp only [Layout.offsetOf, File.layout, File.vToOff, File.loads, List.find?_filter]
  congr 2
  funext ph
  cases ph.kind == PT_LOAD <;> simp

theorem offsetOf_some {L : Layout} {v o : Nat} (h : L.offsetOf v = some o) :
    ∃ ph ∈ L.phdrs, ph.kind = PT_LOAD ∧ ph.virtualAddress ≤ v ∧
      v < ph.virtualAddress + ph.fileSize ∧ o = v - ph.virtualAddress + ph.offset := by
  simp only [Layout.offsetOf, Option.map_eq_some_iff] at h
  obtain ⟨ph, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨ph, hm, hp.1.1, hp.1.2, hp.2, rfl⟩

theorem vaddrOf_offsetOf {L : Layout} (hd : L.LoadsDisjoint) {v o : Nat}
    (h : L.offsetOf v = some o) : L.vaddrOf o = some v := by
  obtain ⟨ph, hm, hk, hv₁, hv₂, ho⟩ := offsetOf_some h
  subst ho
  simp only [Layout.vaddrOf, Layout.segmentOf]
  cases hs : L.phdrs.find? (fun q => q.kind == PT_LOAD &&
      decide ((phSpan q).Contains (v - ph.virtualAddress + ph.offset) 1)) with
  | none =>
    exfalso
    refine List.find?_eq_none.1 hs ph hm ?_
    simp only [hk, beq_self_eq_true, Bool.true_and]
    refine decide_eq_true ?_
    simp only [phSpan, Span.Contains]
    omega
  | some q =>
    have hp := List.find?_some hs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    have hq : q = ph := by
      refine Classical.byContradiction fun hne => ?_
      have := hd q (List.mem_of_find?_eq_some hs) ph hm hp.1 hk hne
      simp only [phSpan, Span.Contains] at hp
      omega
    subst hq
    simp only [Option.map_some, Option.some.injEq]
    omega

end Silmaril.Proofs.Elf.Staged.Split
