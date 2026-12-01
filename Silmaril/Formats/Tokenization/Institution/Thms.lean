module

public import Silmaril.Formats.Tokenization.Institution.Defs
public import Silmaril.Logic.Institution
import Silmaril.Proofs.Formats.Tokenization.Institution

@[expose] public section

/-!
# The tokenizer institution — theorems and functor

PROVED (standard axioms; proof of `lift_map` in
`Silmaril/Proofs/Formats/Tokenization/Institution.lean`):

* `lift_map`: `lift M.family (tokens.map σ.rename) bs ↔ lift (M.family ∘ σ.rename) tokens bs`,
  by induction on `tokens`; note the arguments are a plain `List A.Token` and `Bytes`, not
  the sentence product — `sat_map_iff` applies this at `φ.1` and `φ.2`.
* `sat_map_iff`: **the satisfaction condition** `M ⊨ σ(φ) ↔ M|σ ⊨ φ` for every morphism `σ`,
  model `M : Model B`, sentence `φ : Sen A`; one-line consequence of `lift_map φ.1 φ.2`.
* `Sen.map_id`, `Sen.map_comp`: sentence translation is functorial; proofs use `List.map_id`
  and `List.map_map` (implicit-argument form via `simp`).
* `inst : Sig ⥤ Room.{0, 1, 1}`: **the tokenizer institution** as a functor into rooms.
* `classic`: same in direct (Goguen–Burstall) form.
* `tokenizerER`: the semantic entailment relation of the tokenizer room satisfies all Tarski
  laws (reflexivity, monotonicity, transitivity) — it is the entailment component of the
  tokenizer pi-institution.
* `entails_map`: **translation inclusion** — corridors translate semantic consequence forward.
  Equality would require model-expansiveness of the corridor (`Corridor.entails_map_iff`);
  model-expansion holds when `σ.rename` is injective. The forward direction is a consequence of
  `Corridor.entails_map` applied to the tokenizer corridor.
* `tokenizerEntailmentSys`: the pi-institution entailment system `Sig ⥤ ER`.

## Pi-institution notes

A *pi-institution* (Fiadeiro–Sernadas 1996 / Mossakowski–Diaconescu–Tarlecki 2009) is a
signature-indexed closure system: a functor `Sign ⥤ ER` where `ER` is the category of
entailment relations satisfying the Tarski laws (reflexivity, monotonicity, transitivity). It
is NOT inherently an institution augmented with models — the closure can be specified
axiomatically, and models are one way to construct it.

Here we construct the semantic entailment system: `tokenizerEntailmentSys = inst ⋙ Room.semanticFunctor`.
At each signature `A`, the entailment `Γ ⊨ φ` holds iff every model of every sentence in `Γ`
also satisfies `φ`. The Tarski laws are inherited from `Room.semanticER`, not proved separately.

Translation inclusion (`entails_map`) states: if `σ : A ⟶ B` is a token renaming and
`Γ ⊨_A φ`, then `σ(Γ) ⊨_B σ(φ)`. The converse (`Γ ⊨_A φ ↔ σ(Γ) ⊨_B σ(φ)`) holds when
`corridor σ` is model-expansive (`Corridor.entails_map_iff`). Model-expansiveness here means:
for every `A`-model `M`, there exists a `B`-model `N` with `N|σ = M`. This holds when
`σ.rename` is **injective**: an injective renaming lets us lift `M` to a `B`-model `N` by
defining `N.family (σ.rename a) := M.family a` and extending arbitrarily to tokens off the
image (using `Classical.choice`). A non-injective (collapsing) renaming can break entailment
reflection; a concrete counterexample is in
`Silmaril.Formats.Tokenization.Examples.SExpr`.
-/

namespace Silmaril.Formats.Tokenization.Inst

open CategoryTheory Silmaril.Formats.Tokenization
open Silmaril.Logic.Institution Silmaril.Logic.Institution.Metatheory Silmaril.Logic.Institution.Room

/-- `lift` commutes with sentence translation: spelling out the renamed token list under `M`
equals spelling out the original token list under the precomposed model (proof in
`Silmaril.Proofs.Formats.Tokenization.Institution`, by induction on the token list). -/
theorem lift_map {A B : Sig} (σ : A ⟶ B) (M : Model B) (tokens : List A.Token) (bs : Bytes) :
    lift M.family (tokens.map σ.rename) bs ↔ lift (M.family ∘ σ.rename) tokens bs :=
  Silmaril.Proofs.Formats.Tokenization.lift_map σ M tokens bs

/-- **The satisfaction condition**: `M ⊨_B (map σ φ) ↔ (M|σ) ⊨_A φ`.

The sentence `φ = ⟨tokens, bs⟩` carries its own bytes `φ.2`; both sides check exactly those
bytes, so the biconditional is a one-line consequence of `lift_map` at `φ.1` and `φ.2`. -/
theorem sat_map_iff {A B : Sig} (σ : A ⟶ B) (M : Model B) (φ : Sen A) :
    Sat M (Sen.map σ φ) ↔ Sat (Model.reduct σ M) φ :=
  lift_map σ M φ.1 φ.2

/-- Sentence translation is the identity at the identity morphism. -/
theorem Sen.map_id {A : Sig} (φ : Sen A) : Sen.map (𝟙 A) φ = φ := by
  obtain ⟨tokens, bs⟩ := φ
  -- (𝟙 A).rename is definitionally `id`; `List.map_id` closes the token goal.
  exact Prod.ext (List.map_id tokens) rfl

/-- Sentence translation distributes over composition. -/
theorem Sen.map_comp {A B C : Sig} (σ : A ⟶ B) (τ : B ⟶ C) (φ : Sen A) :
    Sen.map (σ ≫ τ) φ = Sen.map τ (Sen.map σ φ) := by
  obtain ⟨tokens, bytes⟩ := φ
  -- `List.map_map` has implicit args on this pinned Lean nightly; explicit-arg application
  -- fails. Use `change` to expose the goal in the form `List.map (g ∘ f) l = List.map g
  -- (List.map f l)`, then close with the implicit-arg `List.map_map.symm` via `rw`.
  -- This is the same pattern that worked in #6692 (categorical institution Sen.map_comp).
  change ((List.map (τ.rename ∘ σ.rename) tokens, bytes) : Sen C) =
         (List.map τ.rename (List.map σ.rename tokens), bytes)
  have h : List.map (τ.rename ∘ σ.rename) tokens =
           List.map τ.rename (List.map σ.rename tokens) := List.map_map.symm
  rw [h]

/-- The room of a tokenizer signature: token sequences, families (discrete), `Sat`. -/
def room (A : Sig) : Room.{0, 1, 1} :=
  ⟨Sen A, Cat.of (Discrete (Model A)), fun M φ => Sat (Discrete.as M) φ⟩

/-- The corridor of a token renaming: translate sentences forward, reduce models backward. -/
def corridor {A B : Sig} (σ : A ⟶ B) : room A ⟶ room B :=
  ⟨Sen.map σ,
   Discrete.functor fun (M : Model B) => Discrete.mk (M.reduct σ),
   fun M φ => sat_map_iff σ (Discrete.as M) φ⟩

/-- **The tokenizer institution**: a functor `Sig ⥤ Room`, mapping each token signature to
its room of sentences, models, and satisfaction. -/
def inst : Sig ⥤ Room.{0, 1, 1} where
  obj := room
  map := corridor
  map_id _ := Room.hom_ext (funext Sen.map_id)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp σ τ := Room.hom_ext (funext fun φ => Sen.map_comp σ τ φ)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- The tokenizer institution in classic (Goguen–Burstall) form. -/
def classic : ClassicInstitution Sig := ClassicInstitution.ofRoomFunctor inst

/-! ### Pi-institution: Tarski laws and translation inclusion -/

/-- The semantic entailment relation of the tokenizer room at signature `A`.
Satisfies reflexivity, monotonicity, and transitivity (Tarski laws) by `Room.semanticER`. -/
def tokenizerER (A : Sig) : ER.{0} := (room A).semanticER

/-- **Translation inclusion**: a token renaming `σ : A ⟶ B` translates semantic consequence
forward. If every model of `Γ` satisfies `φ` (at signature `A`), then every model of `σ(Γ)`
satisfies `σ(φ)` (at signature `B`).

This is the structural property of the pi-institution entailment system. The converse (equality)
would require model-expansiveness of `corridor σ` via `Corridor.entails_map_iff`, which holds
when `σ.rename` is **injective** (see the pi-institution notes above for the argument). -/
theorem entails_map {A B : Sig} (σ : A ⟶ B) {Γ : Set (Sen A)} {φ : Sen A}
    (h : (room A).Entails Γ φ) :
    (room B).Entails ((corridor σ).sen '' Γ) ((corridor σ).sen φ) :=
  (corridor σ).entails_map h

/-- The tokenizer **pi-institution entailment system**: a functor `Sig ⥤ ER` assigning each
token signature its semantic entailment relation. This is `inst ⋙ Room.semanticFunctor`.

Tarski laws at each signature follow from `Room.semanticER`; translation inclusion follows from
`Room.semanticFunctor` via `Corridor.entails_map`. -/
def tokenizerEntailmentSys : Sig ⥤ ER.{0} := inst ⋙ Room.semanticFunctor

/-- The entailment system agrees with the institution on sentences: at each signature `A`,
the ER's sentence set is `Sen A`. -/
theorem entailmentSys_sen (A : Sig) : (tokenizerEntailmentSys.obj A).Sen = Sen A := rfl

end Silmaril.Formats.Tokenization.Inst
