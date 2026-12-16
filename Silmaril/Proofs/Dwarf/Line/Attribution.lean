module

public import Silmaril.Dwarf.Line.Attribution.Defs
import Silmaril.Dwarf.Bindings.Thms
import Silmaril.Dwarf.Info.Thms
import Silmaril.Proofs.Dwarf.Line.Files
import Silmaril.Proofs.Dwarf.Line.Unit
import Silmaril.Proofs.Dwarf.Line.Identity
import Silmaril.Proofs.Dwarf.Line.Matrix

public section
namespace Silmaril.Proofs.Dwarf.Line.Attribution
open Silmaril.Dwarf Silmaril.Dwarf.Line Silmaril.Dwarf.Line.Attribution
open Bindings.Projection

variable {h : History} {image : Image} {start : Nat} {ut : UnitTable} {obs : Inputs}

private theorem file_sound (w : Witnessed h image (image.id start) obs)
    (files : AllReads ut h obs.invocation) {n id : Nat}
    (ok : fileId ut obs n = .ok id) : Read ut h obs.invocation n id := by
  unfold fileId at ok
  split at ok
  · rename_i f j hf hj
    cases Except.ok.inj ok
    obtain ⟨i, src, assigned, opened, names⟩ := files n f hf
    have eq := (assigned _).mp ((w.assigned n _ hj _).mpr rfl)
    subst i
    exact ⟨src, assigned, opened, names⟩
  · contradiction

theorem inventory_sound (w : Witnessed h image (image.id start) obs) {primary4 : Option Nat}
    (ok : inventory ut obs primary4 = true) :
    Inventory ut h image start obs.invocation primary4 ∧ AllReads ut h obs.invocation := by
  cases primary4 with
  | none =>
    have full := checkInputs_sound w ok
    exact ⟨full, full.files⟩
  | some n =>
    simp only [inventory, Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨primary, files⟩, rows⟩ := ok
    have all : AllReads ut h obs.invocation := by
      intro i f found
      obtain ⟨k, hk, rfl⟩ := numbers_cover found
      exact checkFile_sound w (files k hk)
    refine ⟨⟨w.emitted, ?_, all, fun r mem => of_decide_eq_true (rows _ mem)⟩, all⟩
    simp only [checkPrimary4] at primary
    split at primary
    · contradiction
    · rename_i f hf
      obtain ⟨cu, table, name, dir, assigned, cwd⟩ := of_decide_eq_true primary
      exact ⟨cu, table, (anchor_iff ..).mp cwd, ⟨f, hf, name, dir⟩,
        file_sound w all (by simp [fileId, hf, assigned])⟩

private theorem base_sound {t : Info.Target} {a : Bindings.Anchor} {b : Nat}
    (ok : coordinateBase t a = .ok b) :
    a.die.object = t.owner.header.id.objectId ∧ ColumnAttribute t.owner t.die a b := by
  by_cases same : identity t = a.die
  · refine ⟨(congrArg Bindings.DieId.object same).symm, ?_⟩
    simp only [coordinateBase, same, ne_eq, not_true_eq_false, ↓reduceIte] at ok
    cases a with
    | declaration _ => exact (Except.ok.inj ok).symm
    | call _ =>
      dsimp at ok
      split at ok
      · exact ⟨(Except.ok.inj ok).symm, by assumption⟩
      · contradiction
  · simp [coordinateBase, same] at ok
    contradiction

private theorem numeric {t : Info.Target} {code n : Nat}
    (ok : optionalNumber t code = .ok (some n)) : Number t.die code n := by
  unfold optionalNumber at ok
  split at ok
  · cases Except.ok.inj ok
  · rename_i a found
    refine ⟨a, found, ?_⟩
    unfold number at ok
    split at ok
    · simp [Except.map] at ok
      subst n
      exact .inl (by assumption)
    · split at ok
      · contradiction
      · simp [Except.map] at ok
        rename_i i val nonneg
        right
        rw [val, ← ok]
        congr 1
        change i = (i.toNat : Int)
        omega
    · contradiction

private theorem positive {t : Info.Target} {code n : Nat} {v : Option Nat}
    (ok : optionalNumber t code = .ok v) (eq : v.getD 0 = n) (pos : n ≠ 0) :
    Number t.die code n := by
  cases v with
  | none => exact (pos eq.symm).elim
  | some x =>
    cases eq
    exact numeric ok

variable {anchor : Bindings.Anchor} {policy : Bindings.FilePolicy} {precise : Bool} {p : Point}

theorem point_sound (w : Witnessed h image (image.id start) obs)
    (files : AllReads ut h obs.invocation)
    (ok : point ut obs anchor policy precise = .ok p) :
    p.anchor = anchor ∧ p.column.isSome = precise ∧ Describes ut h obs.invocation policy p := by
  unfold point at ok
  split at ok
  · contradiction
  · rename_i valid
    have version : policy = .dwarf5Primary → ut.cu.header.version = .v5 ∧
        ut.table.header.version = .v5 := by grind
    simp only [ok_bind] at ok
    obtain ⟨die, selected, c, coords, resolved⟩ := ok
    have unique : Info.Selected ut.cu.entries (·.pos == anchor.die.offset) die := by
      apply (Info.select_iff "coordinate DIE" ..).mp
      cases eq : Info.select "coordinate DIE" ut.cu.entries (·.pos == anchor.die.offset) <;>
        simp [eq, Except.mapError] at selected ⊢
      exact selected
    simp only [coordinates, ok_bind] at coords
    obtain ⟨b, base, col, hc, file, hf, line, hl, eq⟩ := coords
    cases Except.ok.inj eq
    obtain ⟨obj, tag⟩ := base_sound base
    obtain ⟨⟨n, index, allowed, fileOk⟩, same, pos, lineEq, column⟩ :=
      (Bindings.Coordinates.resolve_iff ..).mp resolved
    dsimp at index same pos lineEq column
    subst anchor
    subst file
    have lines := positive hl lineEq (lineEq ▸ pos)
    have prec : p.column.isSome = precise := by
      cases precise <;> simp_all
    refine ⟨rfl, prec, version, obj, die, b, n, unique, tag, numeric hf, allowed,
      file_sound w files fileOk, lines, lineEq ▸ pos, ?_⟩
    intro k value
    cases precise
    · simp [value] at column
    · obtain ⟨nz, ce⟩ := column
      have eq := Option.some.inj (ce.symm.trans value)
      exact ⟨eq ▸ nz, positive hc eq (eq ▸ nz)⟩

private theorem unique_read {inv : Invocation} {n i j : Nat}
    (a : Read ut h inv n i) (b : Read ut h inv n j) : i = j := by
  obtain ⟨_, ha, _⟩ := a
  obtain ⟨_, hb, _⟩ := b
  exact (hb i).mp ((ha i).mpr rfl)

private theorem map_marks (w : Witnessed h image (image.id start) obs)
    (files : AllReads ut h obs.invocation)
    (hits : List Span) {xs : List (Option Mark)}
    (ok : hits.mapM (fun s => do return mark s.row (← fileId ut obs s.row.regs.file)) = .ok xs)
    (x : Option Mark) :
    x ∈ xs ↔ ∃ s ∈ hits, ∃ id, Read ut h obs.invocation s.row.regs.file id ∧ mark s.row id = x := by
  induction hits generalizing xs with
  | nil =>
    cases Except.ok.inj ok
    simp
  | cons s rest ih =>
    simp only [List.mapM_cons, ok_bind] at ok
    obtain ⟨v, ⟨id, hf, hv⟩, ys, tail, eq⟩ := ok
    cases Except.ok.inj hv
    cases Except.ok.inj eq
    have read := file_sound w files hf
    simp only [List.mem_cons, ih tail]
    constructor
    · rintro (rfl | ⟨a, mem, j, hj, he⟩)
      · exact ⟨s, .inl rfl, id, read, rfl⟩
      · exact ⟨a, .inr mem, j, hj, he⟩
    · rintro ⟨a, rfl | mem, j, hj, he⟩
      · cases unique_read read hj
        exact .inl he.symm
      · exact .inr ⟨a, mem, j, hj, he⟩

theorem lookup_exact (w : Witnessed h image (image.id start) obs)
    (files : AllReads ut h obs.invocation) {pc : PC} {xs : List (Option Mark)}
    (ok : Attribution.lookup ut obs pc = .ok xs) :
    ut.table.header.acceptsPC pc ∧ ∀ x, x ∈ xs ↔ At ut h obs.invocation pc x := by
  unfold Attribution.lookup Table.lookup at ok
  by_cases valid : ut.table.header.acceptsPC pc
  · simp only [valid, ↓reduceIte] at ok
    refine ⟨valid, fun x => (map_marks w files _ ok x).trans ?_⟩
    simp only [Silmaril.Dwarf.Line.lookup, List.mem_filter, decide_eq_true_eq, mem_spans, At]
    grind
  · simp only [valid, Bool.false_eq_true, ↓reduceIte] at ok
    contradiction

theorem check_sound {o : Origin} {sample : Samples}
    (e : Evidence o image start obs sample)
    (ok : Attribution.check image start obs sample = .ok ut) :
    Correct o image start ut obs.invocation sample.policy sample.primary4 := by
  simp only [Attribution.check, ok_bind] at ok
  obtain ⟨u, bytes, ok⟩ := ok
  cases hc : inventory u obs sample.primary4 <;> simp [hc] at ok
  split at ok
  · rename_i checked
    cases Except.ok.inj ok
    obtain ⟨inv, ids⟩ := inventory_sound e.reads hc
    simp only [agrees, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
    refine ⟨openUnit_sound bytes, inv, ?_, ?_⟩
    · intro p hp
      have yes := checked.1 p ((e.points p).mpr hp)
      cases r : point ut obs p.anchor sample.policy p.column.isSome <;> simp [r, Except.toOption] at yes
      subst_vars
      exact (point_sound e.reads ids r).2.2
    · intro pc hp
      have yes := checked.2 pc (e.covers pc hp)
      split at yes
      · contradiction
      · rename_i xs eq
        obtain ⟨valid, exactHits⟩ := lookup_exact e.reads ids eq
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at yes
        exact ⟨valid, fun x => (exactHits x).symm.trans
          ((Iff.intro (yes.1 x) (yes.2 x)).trans (e.sources pc hp x))⟩
  · contradiction

end Silmaril.Proofs.Dwarf.Line.Attribution
