module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Runs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program.Transport
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Thms

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program

open Silmaril.Machine.SQLite.Spec.Vfs

variable {N N' : Type} {α β : Type}

/-! ## Trace sets of programs -/

theorem complete_subset_prefixes (p : Free N α) : p.complete ⊆ p.prefixes :=
  fun _ ⟨_, h⟩ => Runs.prefix h

theorem nil_mem_prefixes (p : Free N α) : [] ∈ p.prefixes := .nil p

theorem mem_prefixes_of_append {p : Free N α} {t u : Trace N}
    (h : t ++ u ∈ p.prefixes) : t ∈ p.prefixes :=
  Prefix.of_append h

theorem complete_eq_iUnion (p : Free N α) : p.complete = ⋃ a, p.returning a := by
  ext t; simp [Free.complete, Free.returning]

theorem returning_bind (p : Free N α) (f : α → Free N β) (b : β) :
    (p.bind f).returning b = ⋃ a, TraceSet.concat (p.returning a) ((f a).returning b) := by
  ext t
  simp only [Free.returning, Set.mem_ofPred_eq, Set.mem_iUnion, TraceSet.mem_concat,
    runs_bind_iff]
  constructor
  · rintro ⟨t₁, t₂, a, rfl, h₁, h₂⟩; exact ⟨a, t₁, h₁, t₂, h₂, rfl⟩
  · rintro ⟨a, t₁, h₁, t₂, h₂, rfl⟩; exact ⟨t₁, t₂, a, rfl, h₁, h₂⟩

theorem prefixes_bind (p : Free N α) (f : α → Free N β) :
    (p.bind f).prefixes =
      p.prefixes ∪ ⋃ a, TraceSet.concat (p.returning a) (f a).prefixes := by
  ext t
  simp only [Free.prefixes, Free.returning, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_iUnion, TraceSet.mem_concat, prefix_bind_iff]
  constructor
  · rintro (h | ⟨t₁, t₂, a, rfl, h₁, h₂⟩)
    · exact .inl h
    · exact .inr ⟨a, t₁, h₁, t₂, h₂, rfl⟩
  · rintro (h | ⟨a, t₁, h₁, t₂, h₂, rfl⟩)
    · exact .inl h
    · exact .inr ⟨t₁, t₂, a, rfl, h₁, h₂⟩

theorem returning_mapName (f : N → N') (p : Free N α) (a : α) :
    (p.mapName f).returning a = TraceSet.image f (p.returning a) := by
  ext t
  simp only [Free.returning, TraceSet.image, Set.mem_ofPred_eq, Set.mem_image,
    runs_mapName_iff]
  exact ⟨fun ⟨t₀, he, h⟩ => ⟨t₀, h, he.symm⟩, fun ⟨t₀, h, he⟩ => ⟨t₀, he.symm, h⟩⟩

theorem complete_mapName (f : N → N') (p : Free N α) :
    (p.mapName f).complete = TraceSet.image f p.complete := by
  rw [complete_eq_iUnion, complete_eq_iUnion, TraceSet.image_iUnion]
  simp only [returning_mapName]

theorem prefixes_mapName (f : N → N') (p : Free N α) :
    (p.mapName f).prefixes = TraceSet.image f p.prefixes := by
  ext t
  simp only [Free.prefixes, TraceSet.image, Set.mem_ofPred_eq, Set.mem_image,
    prefix_mapName_iff]
  exact ⟨fun ⟨t₀, he, h⟩ => ⟨t₀, h, he.symm⟩, fun ⟨t₀, h, he⟩ => ⟨t₀, he.symm, h⟩⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Program
