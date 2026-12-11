module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe

public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe.Proofs
open Core Standard.VerifiedTargets.Emitted
variable {t ss} {d : Standard.Linked t ss} {L : Options.Inputs d.development.world}
  {rows fields} (c : Certificate d L rows fields)
  (K : @Model d.development.world.types Options.fragment)

theorem split {r} (hit : r ∈ (Options.table (t == .isabelle)).instances) :
    r ∈ residual ∨ ∃ e ∈ c.links.entries, r ∈ nativeRefs (t == .isabelle) e.request := by
  have h (isa : Bool) : (Options.table isa).instances ⊆ residual ++ (requests isa).flatMap (nativeRefs isa) :=
    Equation.covers_subset (eq := Ground.symbolEq) (by cases isa <;> rfl)
  rcases List.mem_append.mp (h (t == .isabelle) hit) with base | hs
  · exact .inl base
  · rw [← c.links.requested] at hs
    obtain ⟨_, hq, hr⟩ := List.mem_flatMap.mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact .inr ⟨e, he, hr⟩

private theorem unswap {D : TypeModel} {M N : @Model D Options.fragment}
    (h : (Options.native false (Options.ref .cases)).value M Fin.elim0 =
      (Options.native false (Options.ref .cases)).value N Fin.elim0) :
    AgreesAt M N (Options.ref .first) :=
  funext fun x => funext fun a => funext fun f => congrFun (congrFun (congrFun h a) f) x

private theorem reflect {D : TypeModel} {M N : @Model D Options.fragment} {isa q}
    (hit : q ∈ requests isa)
    (h : (Options.native isa (Options.ref q.op)).value M Fin.elim0 =
      (Options.native isa (Options.ref q.op)).value N Fin.elim0) :
    ∀ r ∈ nativeRefs isa q, AgreesAt M N r := by
  cases isa <;> simp [requests] at hit
  · rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals intro r hr; cases List.mem_singleton.mp hr; first | exact h | exact unswap h
  · rcases hit with rfl | rfl | rfl | rfl | rfl
    all_goals intro r hr; cases List.mem_singleton.mp hr; exact h

theorem aligned :
    c.agreement K ↔ ∀ r ∈ (Options.table (t == .isabelle)).instances, AgreesAt K (Options.model L.view) r := by
  constructor
  · rintro ⟨h, sites⟩ r hr
    rcases split c hr with base | ⟨e, he, used⟩
    · exact h r base
    · exact reflect (c.links.requested ▸ List.mem_map_of_mem he) ((e.entry.agrees_iff K).mp (sites e he)) r used
  · intro h
    have inc (isa : Bool) : residual ⊆ (Options.table isa).instances :=
      Equation.covers_subset (eq := Ground.symbolEq) (by cases isa <;> rfl)
    exact ⟨fun r hr => h r (inc _ hr), fun e _ => c.batch.agrees e.entry K e.owner
      (fun a _ z hz => h z ((Subject.claim a.subject).uses a.read.checked.decoded hz))⟩

end Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe.Proofs
