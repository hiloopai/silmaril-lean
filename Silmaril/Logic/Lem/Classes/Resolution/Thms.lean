module

public import Silmaril.Logic.Lem.Classes.Resolution.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Resolution.Build

public section
namespace Silmaril.Logic.Lem.Classes

variable {F : Core.Fragment} {n k : Nat} {rs : List (Entry F)} {g : Goal n}
  {p q : Evidence F g}

theorem Profile.Valid.parameters_perm {r : Profile} (h : r.Valid) :
    (parameters r.spec.plain).Perm (List.range r.spec.plain.arity) :=
  Proofs.parameters_perm h

theorem matchArgs_eq_some_iff {s : Core.Scheme} {a : Core.Ty n}
    (hc : ∀ i : Fin s.arity, i.val ∈ parameters s) (σ : Fin s.arity → Core.Ty n) :
    matchArgs s a = some σ ↔ s.body.subst σ = a := Proofs.match_iff hc σ

theorem Entry.match_complete (r : Entry F) {σ : r.Args n} (h : r.result σ = g) :
    r.match? g = some ⟨σ, h⟩ := Proofs.match_complete r h

theorem Selected.derivable (h : Selected rs p) : Derivable rs g :=
  Proofs.selected_derivable h

/-- Uniqueness is relative to one ordered table and concerns the selected
evidence only. Distinct tables may choose different factories. -/
theorem Selected.unique (h : Selected rs p) (h' : Selected rs q) : p = q :=
  Proofs.selected_unique h h'

/-- Factory renaming preserves and reflects existence of a derivation.
Even a non-injective signature morphism preserves candidate priority. -/
theorem Derivable.map_iff {G : Core.Fragment} (f : Core.Hom F G) {g : Goal n} :
    Derivable (rs.map (Entry.map f)) g ↔ Derivable rs g :=
  Proofs.derivable_map f

theorem Selected.map {G : Core.Fragment} (f : Core.Hom F G) {g : Goal n} {p : Evidence F g} (h : Selected rs p) :
    Selected (rs.map (Entry.map f)) (p.map f) :=
  Proofs.selected_map f h

theorem resolve_selected (h : resolve rs k g = .found p) : Selected rs p :=
  Proofs.selected h

theorem resolve_missing (h : resolve rs k g = .missing) : ¬ Derivable rs g :=
  Proofs.missing h

theorem resolve_iff (ht : resolve rs k g ≠ .exhausted) :
    resolve rs k g = .found p ↔ Selected rs p := Proofs.resolve_iff ht

theorem collect_eq_some_iff {β : Fin k → Type} (f : ∀ i, Option (β i)) (xs : ∀ i, β i) :
    collect f = some xs ↔ ∀ i, f i = some (xs i) := Proofs.collect_iff f xs

variable {d : Nat} {Γ : Core.Ctx n d} {env : Given F Γ} {t : Core.Term F Γ g.dict}

theorem Evidence.build_iff : p.build env = some t ↔ Builds env p t := Proofs.build_iff

theorem Evidence.build_isSome (p : Evidence F g) (env : Given F Γ) :
    (p.build env).isSome ↔ ∀ q ∈ p.requirements, (env q).isSome :=
  Proofs.build_isSome p env

theorem synth_sound (h : synth rs k env g = some t) :
    ∃ p, Selected rs p ∧ Builds env p t := Proofs.synth_sound h

/-- Soundness and completeness at any budget that reaches a decision. -/
theorem synth_iff (ht : resolve rs k g ≠ .exhausted) :
    synth rs k env g = some t ↔ ∃ p, Selected rs p ∧ Builds env p t := Proofs.synth_iff ht

end Silmaril.Logic.Lem.Classes
