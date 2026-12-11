module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Projections

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs
open Elaboration (World Rules Component Extension)

variable {w v : World} {r : Rules}

theorem primary_eq_iff {s : Elaboration.Scope} {x : Surface.Name} {y : String} (ne : x.val ≠ y) :
    primary s x = y ↔ x.val ∈ s.aliases ∧ s.visible.values.lookup x.val = some (s.key y) ∧
      (s.pending.lookup y).isSome := by
  constructor
  · unfold primary
    split
    · rename_i d _
      obtain ⟨⟨k, a⟩, hd⟩ := d
      cases hd with
      | «local» h =>
        change (if s.defined.contains x.val then none else some x.val).getD x.val = y → _
        split <;> simp [ne]
      | «alias» => simp [ne]
      | pending h hk hp => rintro rfl; exact ⟨h, hk, hp⟩
    · exact fun eq => (ne eq).elim
  · rintro ⟨ha, hk, hp⟩
    simp only [primary, Directives.Linker.destination, dite_eq_left ha]
    split <;> split at * <;> simp_all [Elaboration.Scope.key]
    subst_vars; rfl

theorem erased_iff (notes : List Note) (ns : Elaboration.Namespace) (c : Class) :
    c ∈ (inventory notes ns).context.erased ↔ Note.cls c [] ∈ notes := by
  have add (x : Inventory) (n : Note) :
      c ∈ (x.add n).context.erased ↔ Note.cls c [] = n ∨ c ∈ x.context.erased := by
    cases n with
    | cls d is =>
      by_cases h : c = d
      · subst d; cases is <;> simp [Inventory.add]
      · cases is <;> simp [Inventory.add, h]
    | factory | specification | definition | typeOnly | inferred | replacement => simp [Inventory.add]
  simp only [inventory, Inventory.visible]
  induction notes with
  | nil => simp
  | cons n ns ih => rw [List.foldr_cons, add, List.mem_cons]; exact or_congr Iff.rfl ih

private theorem installed_key {ks rs} (h : Installed w ks rs) {r : Entry w.frag} (hr : r ∈ rs) :
    ∃ k, (k, r.profile) ∈ ks ∧ w.lookup k = some ⟨_, r.factory⟩ := by
  induction h with
  | nil => cases hr
  | cons k a hk _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨k, .head _, hk⟩
    · obtain ⟨k, hm, he⟩ := ih hr
      exact ⟨k, .tail _ hm, he⟩

private theorem selected_previous {rs n} {g : Goal n} {e : Evidence w.frag g} {old}
    (hs : Selected rs e) (he : some old = prior e) :
    ∃ r ∈ rs, r.profile = old ∧ old.cls = g.cls ∧ old.isDefault = false := by
  cases hs with
  | need => cases he
  | use r σ eq xs _ first _ =>
    obtain ⟨l, t, hl, _⟩ := first
    cases hd : r.profile.isDefault <;> simp [prior, Evidence.root, Option.filter, hd] at he
    subst old
    exact ⟨r, by simp [hl], rfl, congrArg Goal.cls eq, hd⟩

theorem reports_previous {ctx p old} (h : Reports w ctx p (some old)) :
    ∃ (k : Elaboration.Key) (sym : w.frag.Const old.builder.lower),
      (k, old) ∈ ctx.factories ∧ w.lookup k = some ⟨_, sym⟩ ∧
      old.cls = p.cls ∧ old.isDefault = false ∧
      (old.tupleArity = none ∨ old.tupleArity = p.tupleArity) := by
  obtain ⟨rs, hi, ⟨_, he⟩ | ⟨e, hs, he⟩⟩ := h
  · cases he
  obtain ⟨r, hr, rfl, eq, hd⟩ := selected_previous hs he
  obtain ⟨hr, elig⟩ := List.mem_filter.mp hr
  obtain ⟨k, hk, hl⟩ := installed_key hi hr
  refine ⟨k, r.factory, hk, hl, eq, hd, ?_⟩
  simpa using elig

theorem reports_unique {ctx p x y} (hx : Reports w ctx p x) (hy : Reports w ctx p y) : x = y := by
  obtain ⟨rs, hr, hx⟩ := hx
  obtain ⟨ts, ht, hy⟩ := hy
  cases table_unique hr ht
  rcases hx with ⟨miss, rfl⟩ | ⟨e, he, rfl⟩ <;> rcases hy with ⟨miss', rfl⟩ | ⟨f, hf, rfl⟩
  · rfl
  · exact (miss hf.derivable).elim
  · exact (miss' he.derivable).elim
  · rw [he.unique hf]

private theorem projection_notes {c is} (h : Projections c w is v)
    (hw : w.rules = some r) (hv : v.rules = some r) : v.notesFor hv = w.notesFor hw := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih hw hv

private theorem installs_notes {t s d info p n} (h : Installs t w s d info p v n)
    (hw : w.rules = some r) (hv : v.rules = some r) : v.notesFor hv = w.notesFor hw := by
  cases h with
  | cls _ _ _ _ hs => exact projection_notes hs hw hv
  | instanceDef | inactive | specification | replacement | value => rfl

theorem read_step {t D s d info p n} (i : Component (rules t) r D)
    (hr : w.rules = some r) (f : Extension w v) (h : Installs t w s d info p v n) :
    let hv := f.rules_eq.trans hr
    i.readNotes (w := v.prepend (i.note hv n)) hv = n :: i.readNotes hr := by
  intro hv
  rw [i.read_note hv n]
  simp only [Component.readNotes, installs_notes h hr hv]
  rfl

end Silmaril.Logic.Lem.Classes.Adapter.Proofs
