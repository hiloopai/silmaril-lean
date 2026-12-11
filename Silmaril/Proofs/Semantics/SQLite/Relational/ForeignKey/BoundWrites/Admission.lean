module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.BoundWrites.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.BoundWrites

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
open Silmaril.SQLite.Relational.ForeignKey.BoundWrites
open Silmaril.Relational.ForeignKey (Relation)

variable {L : Resolved.Language} {s : Resolved.Schema L} {ds : Declarations} (r : Ready s ds)

theorem prepare_iff (schema : Resolved.Schema L) (decls : Declarations) :
    (prepare? schema decls).isSome = true ↔ Nonempty (Ready schema decls) := by
  constructor
  · intro h
    obtain ⟨x, _⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x⟩
  · rintro ⟨⟨pol, rfl, b, k, only, selected, fits⟩⟩
    have polOK : policy? [("c", explicit fk pol)] = some ⟨pol, rfl⟩ := by
      simp [policy?, explicit, fk]
    simp [prepare?, polOK, only]
    split
    · grind
    · rename_i x hx
      have eq : x = b := Option.some.inj (hx.symm.trans selected)
      subst x
      simp [fits.2.2.1]
      exact fits

theorem check_iff (cached : Config) :
    (r.check? cached).isSome = true ↔ cached = r.config := by
  obtain ⟨⟨t, d, u⟩, k⟩ := cached
  cases h : r.policy
  simp [Ready.check?, Ready.config, h, and_assoc]

theorem validate_iff (cached : Config) :
    validate? s ds cached = some r ↔ prepare? s ds = some r ∧ cached = r.config := by
  unfold validate?
  cases h : prepare? s ds with
  | none => simp
  | some x =>
    have matchConfig := check_iff x cached
    simp only [Option.bind_some, Ready.check?] at *
    split at matchConfig <;> simp_all
    grind

theorem declaration_agrees (owner : String) (decl : Declaration (Fin 1))
    (input : ds = [(owner, decl)]) :
    Binding.lookup? s IntegerWrites.child owner decl.child decl.parentTable decl.parentColumns = some r.bound ∧
      resolve decl parent [] = some pairs ∧ r.config.policy = decl.policy := by
  have same := input.symm.trans r.declared
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨r.selected, IntegerWrites.resolved, rfl⟩

theorem config_of (p : Policy) (decl : ds = [("c", explicit fk p)]) :
    r.config = { policy := p } := by
  have same := r.declared.symm.trans decl
  simp [explicit] at same
  simp [Ready.config, same]

private theorem integer_compare {m : TypingMode} (t : DeclaredColumnType Affinity m)
    (h : integerType t = true) (x y : SqlValue) :
    compareChild t (some "binary") x y = compareChild (.strict .integer) none x y := by
  cases t with
  | dynamic _ _ | dynamicAny => contradiction
  | strict k => cases k <;> first | rfl | contradiction

theorem comparison (c : Child) (p : Parent) :
    r.compare c p = compareChild (.strict .integer) none (c.get 0) (p.get 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, kind, coll, _⟩ := r.fits
  have childPos : Fin.cast r.fits.1 r.pair.1 = 0 := Fin.eq_zero _
  have parentPos : Fin.cast r.fits.2.1 r.pair.2.value = 0 := Fin.eq_zero _
  simp only [Ready.compare, Binding.Bound.compare, coll, childPos, parentPos]
  exact integer_compare _ kind _ _

theorem satisfaction_iff (d : Store) :
    fk.holds d.snapshot.tables d.c = true ↔
      ∀ c ∈ d.c.rows, model.isNull (c.get 0) = true ∨
        ∃ p ∈ d.p.rows, model.isNull (p.get 0) = false ∧ r.compare c p = some true := by
  rw [catalog_satisfied]
  simp only [Relation.Holds, Relation.Satisfied, Relation.Exempt, Relation.Witness, rel, pairs,
    relation, List.mem_singleton, forall_eq, exists_eq_left]
  have same (c : Child) (p : Parent) (hc : model.isNull (c.get 0) = false)
      (hp : model.isNull (p.get 0) = false) :
      r.compare c p = some (sem.foreignEqual (parent.kind 0) (parent.column 0).collation
        (c.get 0) (p.get 0)) := by
    rw [comparison]
    have h := agrees [c] [p]
    simp [comparisonsAgree, pairs, relation, hc, hp] at h
    exact h
  grind

end Silmaril.Proofs.SQLite.Relational.ForeignKey.BoundWrites
