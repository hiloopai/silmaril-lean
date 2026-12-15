module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Extension.Proofs

open CategoryTheory Control Visible Cslib

variable {I A : Interface.{0, 0}} {T E F Q : Type}

section Simulation

variable {M N : Model I T E} (π : M ⟶ N) (P : Program I T Q)

theorem step {x y : Q × M.State} {z : Tick T E}
    (h : (P.run M.handle M.env).Tr x z y) :
    (P.run N.handle N.env).Tr (x.1, π.fn x.2) z (y.1, π.fn y.2) := by
  cases z with
  | silent _ => exact ⟨h.1, congrArg π.fn h.2⟩
  | env => exact ⟨h.1, π.steps h.2⟩
  | effect _ _ =>
    obtain ⟨c, r, hi, hh⟩ := h
    exact ⟨c, r, hi, π.handles hh⟩

theorem finite {x y : Q × M.State} {zs : List (Tick T E)}
    (h : (P.run M.handle M.env).MTr x zs y) :
    (P.run N.handle N.env).MTr (x.1, π.fn x.2) zs (y.1, π.fn y.2) := by
  induction h with
  | refl => exact .refl
  | stepL hz _ ih => exact .stepL (step π P hz) ih

end Simulation

variable (X : Extended I A T E F) (P : Program I T Q)

theorem restrict_inl : restrict (inl I A) X.handle = tag F X.base.handle := by
  funext t c r e s s'
  cases e <;> simp [restrict, inl, Extended.handle, handler, tag]

theorem memory_run :
    (P.map (inl I A)).run X.handle X.base.env =
      P.run (tag F X.base.handle) X.base.env := by
  rw [Program.run_map, restrict_inl]

theorem memory_step (x : Q × X.base.State) (z : Tick T E) (y : Q × X.base.State) :
    ((P.map (inl I A)).run X.handle X.base.env).Tr x (embedTick F z) y ↔
      (P.run X.base.handle X.base.env).Tr x z y := by
  rw [memory_run]
  cases z <;> exact Iff.rfl

theorem memory_finite (x : Q × X.base.State) (zs : List (Tick T E)) (y : Q × X.base.State) :
    ((P.map (inl I A)).run X.handle X.base.env).MTr x (zs.map (embedTick F)) y ↔
      (P.run X.base.handle X.base.env).MTr x zs y := by
  induction zs generalizing x with
  | nil => simp
  | cons z zs ih => simp only [List.map_cons, LTS.MTr.cons_iff, memory_step, ih]

private theorem step_image {x y : Q × X.base.State} {w : Tick T (E ⊕ F)}
    (h : ((P.map (inl I A)).run X.handle X.base.env).Tr x w y) :
    ∃ z, embedTick F z = w := by
  rw [memory_run] at h
  cases w with
  | silent t => exact ⟨.silent t, rfl⟩
  | env => exact ⟨.env, rfl⟩
  | effect t e =>
    cases e with
    | inl e => exact ⟨.effect t e, rfl⟩
    | inr f =>
      obtain ⟨_, _, _, bad⟩ := h
      exact bad.elim

private theorem finite_image {x y : Q × X.base.State} {ws : List (Tick T (E ⊕ F))}
    (h : ((P.map (inl I A)).run X.handle X.base.env).MTr x ws y) :
    ∃ zs : List (Tick T E), zs.map (embedTick F) = ws := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | stepL hw _ ih =>
    obtain ⟨z, rfl⟩ := step_image X P hw
    obtain ⟨zs, rfl⟩ := ih
    exact ⟨z :: zs, rfl⟩

theorem events_embed (zs : List (Tick T E)) :
    events (zs.map (embedTick F)) = (events zs).map Sum.inl := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases z <;> simp [embedTick, events, ih]

theorem memory_image (x : Q × X.base.State) (ws : List (E ⊕ F)) (y : Q × X.base.State) :
    Runs ((P.map (inl I A)).run X.handle X.base.env) x ws y ↔
      ∃ es, Runs (P.run X.base.handle X.base.env) x es y ∧ es.map Sum.inl = ws := by
  constructor
  · rintro ⟨ticks, h, rfl⟩
    obtain ⟨zs, rfl⟩ := finite_image X P h
    exact ⟨events zs, ⟨zs, (memory_finite ..).mp h, rfl⟩, (events_embed zs).symm⟩
  · rintro ⟨_, ⟨zs, h, rfl⟩, rfl⟩
    exact ⟨zs.map (embedTick F), (memory_finite ..).mpr h, events_embed zs⟩

theorem memory_visible (x : Q × X.base.State) (es : List E) (y : Q × X.base.State) :
    Runs ((P.map (inl I A)).run X.handle X.base.env) x (es.map Sum.inl) y ↔
      Runs (P.run X.base.handle X.base.env) x es y := by
  rw [memory_image]
  constructor
  · rintro ⟨_, h, eq⟩
    exact (Sum.inl_injective.list_map eq) ▸ h
  · exact fun h => ⟨es, h, rfl⟩

end Silmaril.Machine.MemInterface.V2.Sail.Extension.Proofs
