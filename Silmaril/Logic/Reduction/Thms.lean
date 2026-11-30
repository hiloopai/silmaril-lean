module

public import Silmaril.Logic.Checker.Defs
public import Silmaril.Logic.Reduction.Defs

@[expose] public section

namespace Silmaril.Logic.SoundReduction

universe u v w

variable {Source : Type u} {Backend : Type v} {Final : Type w}
  {sourceValid : Source → Prop} {backendValid : Backend → Prop} {finalValid : Final → Prop}

/-- A singleton reduction has the converse guarantee when validity goes forward. -/
theorem complete_ofFunction (emit : Source → Backend)
    (sound : ∀ p, backendValid (emit p) → sourceValid p)
    (complete : ∀ p, sourceValid p → backendValid (emit p)) :
    (ofFunction emit sound).Complete := by
  intro p hp q hq
  exact (Set.mem_singleton_iff.mp hq).symm ▸ complete p hp

/-- The converse guarantees compose along the same obligation sets. -/
theorem Complete.comp {first : SoundReduction sourceValid backendValid}
    {second : SoundReduction backendValid finalValid}
    (hf : first.Complete) (hs : second.Complete) : (first.comp second).Complete :=
  fun p hp r ⟨q, hq, hr⟩ => hs q (hf p hp q hq) r hr

/-- Soundness and its converse give equivalence to validity of all obligations. -/
theorem valid_iff (reduction : SoundReduction sourceValid backendValid)
    (complete : reduction.Complete) (p : Source) :
    sourceValid p ↔ ∀ q ∈ reduction.obligations p, backendValid q :=
  ⟨complete p, reduction.sound p⟩

/-- An indexed presentation is exact when its range is the obligation set. -/
theorem all_valid_iff_indexed (reduction : SoundReduction sourceValid backendValid)
    {p : Source} {Index : Type w} (emit : Index → Backend)
    (enumerates : reduction.obligations p = Set.range emit) :
    (∀ q ∈ reduction.obligations p, backendValid q) ↔ ∀ i, backendValid (emit i) := by
  rw [enumerates]
  exact Set.forall_mem_range

/-- A list presents this obligation set exactly when membership agrees in both directions. -/
theorem all_valid_iff_list (reduction : SoundReduction sourceValid backendValid)
    {p : Source} (emitted : List Backend)
    (enumerates : ∀ q, q ∈ reduction.obligations p ↔ q ∈ emitted) :
    (∀ q ∈ reduction.obligations p, backendValid q) ↔
      ∀ q ∈ emitted, backendValid q :=
  ⟨fun h q hq => h q ((enumerates q).2 hq), fun h q hq => h q ((enumerates q).1 hq)⟩

/-- The flattened and nested validity conditions agree, with intermediate
quantification restricted to obligations of the first stage. -/
theorem all_valid_comp_iff (first : SoundReduction sourceValid backendValid)
    (second : SoundReduction backendValid finalValid) (p : Source) :
    (∀ r ∈ (first.comp second).obligations p, finalValid r) ↔
      ∀ q ∈ first.obligations p, ∀ r ∈ second.obligations q, finalValid r := by
  refine ⟨fun h q hq r hr => h r ⟨q, hq, hr⟩, ?_⟩
  rintro h r ⟨q, hq, hr⟩
  exact h q hq r hr

/-- For each obligation, a certificate accepted for that problem by a sound
checker is enough to prove the source judgment. -/
theorem certify (reduction : SoundReduction sourceValid backendValid)
    {Certificate : Backend → Type w} {accepts : (q : Backend) → Certificate q → Prop}
    (check_sound : ∀ {q c}, accepts q c → backendValid q) {p : Source}
    (checked : ∀ q ∈ reduction.obligations p, ∃ c, accepts q c) : sourceValid p :=
  reduction.sound p fun q hq => (checked q hq).elim fun _ hc => check_sound hc

/-- Discharge each obligation with evidence accepted by a Boolean checker. -/
theorem certifyChecked (reduction : SoundReduction sourceValid backendValid)
    {Evidence : Backend → Type w} (checker : SoundChecker backendValid Evidence) {p : Source}
    (checked : ∀ q ∈ reduction.obligations p, ∃ e, checker.check q e = true) : sourceValid p :=
  reduction.certify checker.sound checked

end Silmaril.Logic.SoundReduction
