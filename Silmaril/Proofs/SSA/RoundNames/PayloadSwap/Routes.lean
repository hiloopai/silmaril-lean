module

public import Silmaril.SSA.RoundNames.PayloadSwap.Defs
import Silmaril.SSA.RoundNames.Guard.Thms
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Support
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Table

namespace SSA.Pool.RoundNames.PayloadSwap.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {w v : A} {Q : Std.Fml A} {p r : Payload A}
  {T U : Table A} {a : A} {K : Set (Slot A)}

public theorem guards_eq (edit : Receipt.Patch Std.Fml.sem w K T U) : Guards U = Guards T := by
  funext b a
  apply propext
  rcases edit.locks b with same | ⟨Q, r, r', old, new, _, _, layout, _⟩
  · rw [Guards, Guards, same]
  · simp [Guards, old, new, -Prod.exists, and_assoc, layout.2]

omit [DecidableEq A] [Infinite A] in
private theorem ext_table (lk : ∀ a, T.lk.val a = U.lk.val a) (th : ∀ a, T.th.val a = U.th.val a) :
    T = U :=
  congrArg₂ Tbl.mk (FMap.ext_val (funext lk)) (FMap.ext_val (funext th))

private theorem empty_table : table w v ∅ T = T := by
  apply ext_table
  · intro b
    cases h : T.lk.val b with
    | none => simp [table, mapEntries, h]
    | some e => rcases e with ⟨R, _ | _⟩ <;> simp [table, mapEntries, h, atSlot]
  · intro b
    cases h : T.th.val b with
    | none => simp [table, mapEntries, h]
    | some e => rcases e with ⟨R, _ | _⟩ <;> simp [table, mapEntries, h, atSlot]

private theorem add_lock {s : Finset (Slot A)} (free : T.lk.val a = some (Q, .free r)) :
    table w v (insert (.lock a) s) T = (table w v s T).lkIns a (Q, .free (replace w v r)) := by
  apply ext_table
  · intro b
    by_cases eq : b = a
    · subst b; simp [table, mapEntries, free, atSlot, Tbl.lkIns]
    · simp [Tbl.lkIns, eq, table, mapEntries, atSlot]
  · intro b
    simp [Tbl.lkIns, table, mapEntries, atSlot]

variable {X : Type} {S : ActSig} {σ : Cfg A S (Heap A) (Std.Fml A) X} {g : Payload A}

public theorem path_iff (edit : Receipt.Patch Std.Fml.sem w K σ.toTbl U)
    (fit : Fits Std.Fml.sem σ g) (frame : SameLayout g p) :
    LockPath Std.Fml.sem a U p ↔ LockPath Std.Fml.sem a σ.toTbl g := by
  obtain ⟨_, whole⟩ := fit
  obtain ⟨_, done, _⟩ := edit.fits frame whole
  have new := lockPath_iff (a := a) (σ := σ.withTbl U) ⟨_, done⟩
  change LockPath _ a U p ↔ ∃ b ∈ p.2.2.1.dom, Relation.ReflTransGen (Guards U) b a at new
  rw [new, guards_eq edit, frame.2, lockPath_iff ⟨_, whole⟩]

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D s : Finset A}

public theorem repair_locks (fit : Fits Std.Fml.sem σ g)
    (ks : Supports (↑D : Set A) σ) (kg : supp g ⊆ D) (added : v ∈ D)
    (ok : Eligible w v (s.image Slot.lock) σ.toTbl)
    (paths : ∀ a ∈ s, LockPath Std.Fml.sem a σ.toTbl g ∧ ∃ Q r, σ.lk.val a = some (Q, .free r)) :
    let done := σ.withTbl (table w v (s.image Slot.lock) σ.toTbl)
    Edits Std.Fml.sem {v} D σ g done g ∧ Known (editor {v} (Std.Fml A) X) D done g ∧
      Fits Std.Fml.sem done g := by
  have good := fit.choose_spec.good
  have extra := Finset.singleton_subset_iff.mpr added
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.image_empty, empty_table]
    exact ⟨.refl, ⟨(editor_named _).mono extra, ks, supports_iff_supp.mpr kg⟩, fit⟩
  | @insert a s fresh ih =>
    rw [Finset.image_insert] at ok ⊢
    have prev : Eligible w v (s.image Slot.lock) σ.toTbl := fun i hi => ok i (Finset.mem_insert_of_mem hi)
    obtain ⟨moves, known, now⟩ := ih prev (fun b hb => paths b (Finset.mem_insert_of_mem hb))
    obtain ⟨route, Q, r, free⟩ := paths a (Finset.mem_insert_self _ _)
    have route' := (path_iff (patch good prev) fit (p := g) ⟨rfl, rfl⟩).mpr route
    have here : Holds (table w v (s.image Slot.lock) σ.toTbl) (.lock a) Q r :=
      holds_table.mpr ⟨r, free, by simp [atSlot, fresh]⟩
    obtain ⟨shape, sat, _⟩ := replace_spec (good.free a Q r free) (ok _ (Finset.mem_insert_self _ _) _ _ free)
    obtain ⟨last, final, fits⟩ := repair_path (σ := σ.withTbl _) route' now here shape sat
      (by simpa using replace_bound w v r) extra known.pool kg
    rw [add_lock free]
    exact ⟨Relation.ReflTransGen.trans moves last, final, fits⟩

end SSA.Pool.RoundNames.PayloadSwap.Proofs
