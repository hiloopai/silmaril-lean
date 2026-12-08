module

public import Silmaril.Formats.Compression.Lossless.Morphism.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Morphism

universe u

variable {α : Type u}

open Silmaril.Formats.Compression.Lossless

theorem hom_id {Id : Type} (t : Table α Id) : Hom t t id :=
  ⟨fun _ _ h => h, fun _ e h => ⟨e, h, fun _ _ x => x⟩⟩

theorem hom_comp {Id Id' Id'' : Type} {t : Table α Id} {u : Table α Id'} {v : Table α Id''}
    {f : Id → Id'} {g : Id' → Id''} (tu : Hom t u f) (uv : Hom u v g) : Hom t v (g ∘ f) := by
  refine ⟨fun a b h => tu.1 (uv.1 h), fun id e h => ?_⟩
  obtain ⟨e', h', ee'⟩ := tu.2 id e h
  obtain ⟨e'', h'', e'e''⟩ := uv.2 (f id) e' h'
  exact ⟨e'', h'', fun s p x => e'e'' s p (ee' s p x)⟩

theorem hom_id_iff_le {Id : Type} {t u : Table α Id} : Hom t u id ↔ t.le u :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ x => x, h⟩⟩

theorem hom_decodes {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) {id : Id} {s : Bytes} {p : α} (h : t.Decodes id s p) :
    u.Decodes (f id) s p := by
  obtain ⟨e, he, hd⟩ := h
  obtain ⟨e', he', ee'⟩ := hom.2 id e he
  exact ⟨e', he', ee' s p hd⟩

theorem hom_bound {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) {id : Id} (bound : t.Bound id) : u.Bound (f id) := by
  unfold Table.Bound at *
  cases h : t.lookup id with
  | none => simp [h] at bound
  | some e =>
    obtain ⟨e', he', _⟩ := hom.2 id e h
    simp [he']

theorem hom_interpret {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) (id : Id) : (t.interpret id).le (u.interpret (f id)) := by
  intro s p h
  unfold Table.interpret at h ⊢
  cases ht : t.lookup id with
  | none => simp [ht, Rel.empty] at h
  | some e =>
    rw [ht] at h
    obtain ⟨e', he', ee'⟩ := hom.2 id e ht
    rw [he']
    exact ee' s p h

theorem hom_encodable {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) {id : Id} {size : α → Nat} {n : Nat} (h : t.EncodableWithin id size n) :
    u.EncodableWithin (f id) size n := by
  intro plain len
  obtain ⟨stored, hd⟩ := h plain len
  exact ⟨stored, hom_decodes hom hd⟩

theorem renaming_hom {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (r : Renaming t u f) : Hom t u f :=
  ⟨r.1, fun id e h => ⟨e, (r.2.1 id).trans h, fun _ _ x => x⟩⟩

theorem renaming_id {Id : Type} (t : Table α Id) : Renaming t t id :=
  ⟨fun _ _ h => h, fun _ => rfl, fun id' _ => ⟨id', rfl⟩⟩

theorem renaming_comp {Id Id' Id'' : Type} {t : Table α Id} {u : Table α Id'} {v : Table α Id''}
    {f : Id → Id'} {g : Id' → Id''} (tu : Renaming t u f) (uv : Renaming u v g) :
    Renaming t v (g ∘ f) := by
  refine ⟨fun a b h => tu.1 (uv.1 h), fun id => (uv.2.1 (f id)).trans (tu.2.1 id), fun id'' bound => ?_⟩
  obtain ⟨id', rfl⟩ := uv.2.2 id'' bound
  have bound' : u.Bound id' := by
    unfold Table.Bound at bound ⊢
    rw [← uv.2.1 id']
    exact bound
  obtain ⟨id, rfl⟩ := tu.2.2 id' bound'
  exact ⟨id, rfl⟩

theorem renaming_decodes_iff {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (r : Renaming t u f) {id : Id} {s : Bytes} {p : α} :
    u.Decodes (f id) s p ↔ t.Decodes id s p := by
  unfold Table.Decodes
  rw [r.2.1 id]

end Silmaril.Proofs.Formats.Compression.Lossless.Morphism
