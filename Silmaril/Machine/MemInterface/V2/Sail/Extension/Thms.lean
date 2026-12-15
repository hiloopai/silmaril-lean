module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Defs
public import Silmaril.Machine.MemInterface.Supported.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Extension.Memory
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Extension.Projection

/-!
# Restriction, embedding and projection

`memory_image` characterizes every finite observation of an embedded
program. `project_iff` and `erase_visible` concern programs using both APIs
and require simulation of the extra steps as well.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Extension

open CategoryTheory Control Visible Cslib Relation

variable {I A : Interface.{0, 0}} {T E F Q R : Type}

/-! ## Categories and deterministic translation -/

theorem inl_injective (I A : Interface.{0, 0}) : Function.Injective (inl I A).cmdMap :=
  Sum.inl_injective

theorem inr_injective (I A : Interface.{0, 0}) : Function.Injective (inr I A).cmdMap :=
  Sum.inr_injective

/-- A section on objects and arrows. No inhabitant of a reply type is needed. -/
@[simp] theorem disabled_forget (I A : Interface.{0, 0}) (T E F : Type) :
    disabled I A T E F ⋙ forget I A T E F = 𝟭 (Model I T E) := rfl

instance : (forget I A T E F).Faithful where
  map_injective := by
    rintro X Y ⟨f, _⟩ ⟨g, _⟩ eq
    cases eq
    rfl

@[simp] theorem defaultStep_forgetStep (I A : Interface.{0, 0})
    (reply : (a : A.Cmd) → A.Reply a) :
    defaultStep I A reply ⋙ forgetStep I A = 𝟭 (StepCat.StepModel I) := rfl

/-- An extended arrow simulates the whole sum handler, with the state map
retained by restriction. -/
theorem Extended.Hom.handles {X Y : Extended I A T E F} (f : X ⟶ Y)
    {t c r e s s'} (h : X.handle t c r e s s') :
    Y.handle t c r e (f.base.fn s) (f.base.fn s') := by
  cases c <;> cases e
  all_goals first | exact f.base.handles h | exact f.extra h | exact h.elim

@[simp] theorem frameLift_proj (M : Model I T E) {D : Type} (d : D) :
    frameLift M d ≫ frameProj M D = 𝟙 M := rfl

/-- The whole deterministic computation, including its result and final state. -/
theorem run_translate (M : StepCat.StepModel (sum I A)) (p : Free.FreeI I R) (s : M.State) :
    Supported.run ((forgetStep I A).obj M) p s =
      Supported.run M (Supported.translate (inl I A) p) s :=
  Supported.run_restrict (inl I A) M p s

/-! ## Maps of joint or core states -/

namespace Model.Hom

variable {M N : Model I T E} (π : M ⟶ N) (P : Program I T Q)

theorem step {x y : Q × M.State} {z : Tick T E} (h : (P.run M.handle M.env).Tr x z y) :
    (P.run N.handle N.env).Tr (x.1, π.fn x.2) z (y.1, π.fn y.2) :=
  Proofs.step π P h

theorem finite {x y : Q × M.State} {zs : List (Tick T E)}
    (h : (P.run M.handle M.env).MTr x zs y) :
    (P.run N.handle N.env).MTr (x.1, π.fn x.2) zs (y.1, π.fn y.2) :=
  Proofs.finite π P h

theorem infinite {xs : ωSequence (Q × M.State)} {zs : ωSequence (Tick T E)}
    (h : (P.run M.handle M.env).OmegaExecution xs zs) :
    (P.run N.handle N.env).OmegaExecution (xs.map fun x => (x.1, π.fn x.2)) zs :=
  fun i => step π P (h i)

/-- A state projection preserving both relations projects runs with the same
control endpoints and the same visible word. -/
theorem visible {x y : Q × M.State} {es : List E} (h : Runs (P.run M.handle M.env) x es y) :
    Runs (P.run N.handle N.env) (x.1, π.fn x.2) es (y.1, π.fn y.2) := by
  obtain ⟨zs, run, eq⟩ := h
  exact ⟨zs, finite π P run, eq⟩

end Model.Hom

/-- With a passive auxiliary state, every core run lifts and projects back. -/
theorem frame_visible (M : Model I T E) {D : Type} (d : D) (P : Program I T Q)
    (x : Q × M.State) (es : List E) (y : Q × M.State) :
    Runs (P.run (frame M D).handle (frame M D).env) (x.1, x.2, d) es (y.1, y.2, d) ↔
      Runs (P.run M.handle M.env) x es y :=
  ⟨fun h => Model.Hom.visible (frameProj M D) P h, fun h => Model.Hom.visible (frameLift M d) P h⟩

/-! ## Memory-only programs -/

section Memory

variable (X : Extended I A T E F) (P : Program I T Q)

/-- Restricting the actual sum handler gives the forgotten handler up to
the inclusion of its observations. -/
theorem restrict_inl : restrict (inl I A) X.handle = tag F ((forget I A T E F).obj X).handle :=
  Proofs.restrict_inl X

/-- Equality of the scheduled transition systems, including independent
environment steps and private computation. -/
theorem memory_run :
    (P.map (inl I A)).run X.handle X.base.env =
      P.run (tag F X.base.handle) X.base.env :=
  Proofs.memory_run X P

theorem memory_step (x : Q × X.base.State) (z : Tick T E) (y : Q × X.base.State) :
    ((P.map (inl I A)).run X.handle X.base.env).Tr x (embedTick F z) y ↔
      (P.run X.base.handle X.base.env).Tr x z y :=
  Proofs.memory_step X P x z y

theorem memory_finite (x : Q × X.base.State) (zs : List (Tick T E)) (y : Q × X.base.State) :
    ((P.map (inl I A)).run X.handle X.base.env).MTr x (zs.map (embedTick F)) y ↔
      (P.run X.base.handle X.base.env).MTr x zs y :=
  Proofs.memory_finite X P x zs y

/-- One coherent state stream, with no productivity or fairness assumption. -/
theorem memory_infinite (xs : ωSequence (Q × X.base.State)) (zs : ωSequence (Tick T E)) :
    ((P.map (inl I A)).run X.handle X.base.env).OmegaExecution xs (zs.map (embedTick F)) ↔
      (P.run X.base.handle X.base.env).OmegaExecution xs zs :=
  ⟨fun h i => (memory_step ..).mp (h i), fun h i => (memory_step ..).mpr (h i)⟩

theorem events_embed (zs : List (Tick T E)) :
    events (zs.map (embedTick F)) = (events zs).map Sum.inl :=
  Proofs.events_embed zs

/-- No extra event can occur, even if the extra handler is always enabled. -/
theorem memory_image (x : Q × X.base.State) (ws : List (E ⊕ F)) (y : Q × X.base.State) :
    Runs ((P.map (inl I A)).run X.handle X.base.env) x ws y ↔
      ∃ es, Runs (P.run X.base.handle X.base.env) x es y ∧ es.map Sum.inl = ws :=
  Proofs.memory_image X P x ws y

/-- Exact on the defined fragment, for arbitrary handlers and endpoints. -/
theorem memory_visible (x : Q × X.base.State) (es : List E) (y : Q × X.base.State) :
    Runs ((P.map (inl I A)).run X.handle X.base.env) x (es.map Sum.inl) y ↔
      Runs (P.run X.base.handle X.base.env) x es y :=
  Proofs.memory_visible X P x es y

end Memory

/-! ## Mixed programs -/

/-- Necessary and sufficient local condition for projecting all finite runs
between fixed images of endpoints. An API event may expand into visible
memory effects. Hidden steps must have a path with empty visible word. -/
theorem project_iff (L : LTS Q (Tick T (E ⊕ F))) (K : LTS R (Tick T E))
    (π : Q → R) (emit : F → List E) :
    (∀ x z y, L.Tr x z y → Runs K (π x) (expand emit (events [z])) (π y)) ↔
    (∀ x es y, Runs L x es y → Runs K (π x) (expand emit es) (π y)) :=
  Proofs.project_iff L K π emit

/-- Sufficient condition for dropping API events while overapproximating
control by `hide`. On the core state each extra step must be realizable by
zero or more independent environment steps. -/
theorem erase_visible (X : Extended I A T E F) (P : Program (sum I A) T Q)
    {M : Model I T E} (π : X.base ⟶ M)
    (api : ∀ {t a r f s s'}, X.extra t a r f s s' → ReflTransGen M.env (π.fn s) (π.fn s'))
    {x y : Q × X.base.State} {es : List (E ⊕ F)}
    (h : Runs (P.run X.handle X.base.env) x es y) :
    Runs ((hide P).run M.handle M.env) (x.1, π.fn x.2) (expand (fun _ => []) es)
      (y.1, π.fn y.2) :=
  Proofs.erase_visible X P π api h

end Silmaril.Machine.MemInterface.V2.Sail.Extension
