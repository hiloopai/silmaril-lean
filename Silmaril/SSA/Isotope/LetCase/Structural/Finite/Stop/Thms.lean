module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Reply.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Normalize
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Reflection
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Shape

/-! # Repaired LetCase reflection with atoms and possibly empty replies

Every primitive is effectful, and the free context is empty. The equations
are the opt-in `AbortEquiv false`, and the model class is the compatible
distributive Freyd class `Reply.Valid` used for #4290's native theorem. Native
`Equiv false` is not complete here (`Reply.EmptyBoundary`).

The separator is the pending-request model with atoms denoting natural
numbers. It records completed exchanges in order and also reports each request
as pending, so a request with an empty reply stays observable.

Argument and reply types are arbitrary. After a request, each outer shape of
the reply extends the context by its fresh atom slots, and the separator tests
that shape with fresh numbers. Shape extensionality (`abortEquiv_shape_ext`)
recovers the body from all shapes. At an atomic context one canonical
environment already separates. At any other context, a slot that is not an atom
is exchanged to the newest position and replaced by the atoms of its shapes,
so completeness holds at every bound context (`abortEquiv_iff_valid_general`).

By repaired LetIter completeness, `Reply.Valid` is LetIter's repaired relation
on the embedded terms (`valid_iff_letIter`). Completeness is therefore exactly
the conservativity of that relation over LetCase, which holds here
(`abortEquiv_of_letIter_general`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open scoped LetSeq.StraightLine.Structural

section General

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- Push a typed continuation through a head over `Δ`. The continuation must
normalize at every symbolic value in every context renaming `Δ`, since reply
shapes add fresh atom slots. -/
theorem bind_replay {n : Nat} {Δ : BoundCtx (Ty α) n} {A B : Ty α}
    {t : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)}
    (p : Head Δ A t) (dk : HasType Φ Γ₀ (Δ.snoc A) k B)
    (cont : ∀ {m : Nat} (Δ' : BoundCtx (Ty α) m) (w : BoundCtx.Renaming Δ Δ') (x : Symbol Δ' A),
      Normalizes Δ' B (Tm.instantiate (k.rename (w.up A).toFun) x.term)) :
    Normalizes Δ B (.let₁ t k) :=
  bind_replay_proof p dk cont

/-- Shape extensionality: repaired equality at a slot of any type follows from
equality at every outer shape of the slot, its atoms bound as fresh slots. -/
theorem abortEquiv_shape_ext (X : Ty α) {n : Nat} {Γ : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (Γ.snoc X) t D) (du : HasType Φ Γ₀ (Γ.snoc X) u D)
    (h : ∀ s : Shape X, AbortEquiv false Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) D) :
    AbortEquiv false Γ₀ (Γ.snoc X) t u D :=
  shape_ext X dt du h

/-- Every exact typing at a symbolic input replays, by the repaired
equations, to a symbolic return or a request with a head for every literal
reply. Empty elimination is sequenced after its scrutinee first. -/
theorem normalize {m n : Nat} {β : BoundCtx (Ty α) m} {Δ : BoundCtx (Ty α) n}
    {t : Tm Empty Φ m} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : Assignment β Δ) : Normalizes Δ A (t.bsubst ρ.terms) :=
  normalize_proof d ρ

/-- Faithfulness of the atomic separator: at the canonical environment of an
atomic context, distinct symbolic values have distinct values. -/
theorem symbol_eval_injective {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) {A : Ty α} :
    Function.Injective (Symbol.eval (atomEnv h) : Symbol Δ A → Val α A) :=
  Symbol.eval_injective h

/-- Repaired extensionality at one atom-free slot. -/
theorem abortEquiv_ext_atomFree (X : Ty α) (free : AtomFree X) {n : Nat}
    {β : BoundCtx (Ty α) n} {D : Ty α} {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (β.snoc X) t D) (du : HasType Φ Γ₀ (β.snoc X) u D)
    (h : ∀ v : Literal X,
      AbortEquiv false Γ₀ β (Tm.instantiate t v.term) (Tm.instantiate u v.term) D) :
    AbortEquiv false Γ₀ (β.snoc X) t u D :=
  constructor_ext X free dt du h

/-- The body after a request with an empty reply has a single class. -/
theorem empty_continuation {n : Nat} {β : BoundCtx (Ty α) n} {D : Ty α}
    {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (β.snoc .empty) t D) (du : HasType Φ Γ₀ (β.snoc .empty) u D) :
    Equiv false Γ₀ (β.snoc .empty) t u D :=
  empty_slot dt du

/-- Repaired equations are sound in the compatible Freyd class. -/
theorem valid_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) : Reply.Valid d e :=
  valid_of_abortEquiv_proof d e h

/-- The pending-request model belongs to the compatible Freyd class. -/
theorem prun_of_valid {n : Nat} {β : BoundCtx (Ty α) n} {t u : Term Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : Reply.Valid d e) (ρ : BoundEnv (Val α) β) : prun d ρ = prun e ρ :=
  prun_of_valid_proof h ρ

/-- At an atomic context the canonical environment alone separates. Reply
types are arbitrary: each reply shape is tested with fresh atoms. -/
theorem abortEquiv_iff_prun_of_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A) :
    AbortEquiv false Γ₀ Δ t u A ↔ prun d (atomEnv hΔ) = prun e (atomEnv hΔ) :=
  ⟨fun h => prun_of_abortEquiv d e h _, reflect_atomic_proof hΔ d e⟩

theorem abortEquiv_iff_prun_of_layered {n : Nat} {β : BoundCtx (Ty α) n} (layered : Layered β)
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ ∀ ρ, prun d ρ = prun e ρ :=
  ⟨fun h ρ => prun_of_abortEquiv d e h ρ, reflect_proof layered d e⟩

/-- Soundness and completeness of the repaired equations for the compatible
Freyd class, at layered contexts over atoms, for every signature: argument and
reply types are arbitrary, so replies may contain atoms or be empty. -/
theorem abortEquiv_iff_valid_of_layered {n : Nat} {β : BoundCtx (Ty α) n}
    (layered : Layered β) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ Reply.Valid d e :=
  ⟨valid_of_abortEquiv d e, fun h => reflect_proof layered d e (prun_of_valid h)⟩

/-- `Reply.Valid` is repaired LetIter equality of the embedded terms, at every
signature and type. -/
theorem valid_iff_letIter {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    Reply.Valid d e ↔ LetIter.LocallyNameless.AbortEquiv false (Ctx.nil : Ctx Empty (Ty α)) β
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A :=
  (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity false
    (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)).symm

/-- Repaired LetIter is conservative over repaired LetCase at layered contexts. -/
theorem abortEquiv_of_letIter_of_layered {n : Nat} {β : BoundCtx (Ty α) n} (layered : Layered β)
    {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : LetIter.LocallyNameless.AbortEquiv false (Ctx.nil : Ctx Empty (Ty α)) β
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A) :
    AbortEquiv false Γ₀ β t u A :=
  (abortEquiv_iff_valid_of_layered layered d e).mpr ((valid_iff_letIter d e).mpr h)

/-- The pending-request model separates at every bound context. -/
theorem abortEquiv_iff_prun_general {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    AbortEquiv false Γ₀ Γ t u A ↔ ∀ ρ, prun d ρ = prun e ρ :=
  ⟨fun h ρ => prun_of_abortEquiv d e h ρ, reflect_general_proof d e⟩

/-- Soundness and completeness of the repaired equations for the compatible
Freyd class, at every signature over `Ty α` and every bound context, with the
empty free context. Argument and reply types are arbitrary. -/
theorem abortEquiv_iff_valid_general {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    AbortEquiv false Γ₀ Γ t u A ↔ Reply.Valid d e :=
  ⟨valid_of_abortEquiv d e, fun h => reflect_general_proof d e (prun_of_valid h)⟩

/-- Repaired LetIter is conservative over repaired LetCase at every bound context. -/
theorem abortEquiv_of_letIter_general {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (h : LetIter.LocallyNameless.AbortEquiv false (Ctx.nil : Ctx Empty (Ty α)) Γ
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A) :
    AbortEquiv false Γ₀ Γ t u A :=
  (abortEquiv_iff_valid_general d e).mpr ((valid_iff_letIter d e).mpr h)

/-! The statements below keep the signatures of the atom-free-reply slice; the
reply hypothesis is no longer needed. -/

theorem abortEquiv_iff_prun_atomic (_replies : RepliesAtomFree α Φ) {n : Nat}
    {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Δ t A) (e : Derivation Φ Γ₀ Δ u A) :
    AbortEquiv false Γ₀ Δ t u A ↔ prun d (atomEnv hΔ) = prun e (atomEnv hΔ) :=
  abortEquiv_iff_prun_of_atomic hΔ d e

theorem abortEquiv_iff_prun_layered (_replies : RepliesAtomFree α Φ) {n : Nat}
    {β : BoundCtx (Ty α) n} (layered : Layered β) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ ∀ ρ, prun d ρ = prun e ρ :=
  abortEquiv_iff_prun_of_layered layered d e

theorem abortEquiv_iff_valid_layered (_replies : RepliesAtomFree α Φ) {n : Nat}
    {β : BoundCtx (Ty α) n} (layered : Layered β) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ Reply.Valid d e :=
  abortEquiv_iff_valid_of_layered layered d e

theorem abortEquiv_of_letIter (_replies : RepliesAtomFree α Φ) {n : Nat}
    {β : BoundCtx (Ty α) n} (layered : Layered β) {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : LetIter.LocallyNameless.AbortEquiv false (Ctx.nil : Ctx Empty (Ty α)) β
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A) :
    AbortEquiv false Γ₀ β t u A :=
  abortEquiv_of_letIter_of_layered layered d e h

end General

section AtomFree

variable {Φ : Type} [HasTy Φ Types]

/-- Repaired extensionality at one slot of any atom-free type. -/
theorem abortEquiv_ext (X : Types) {n : Nat} {β : Context n} {D : Types}
    {t u : Term Φ (n + 1)}
    (dt : HasType Φ Γ₀ (β.snoc X) t D) (du : HasType Φ Γ₀ (β.snoc X) u D)
    (h : ∀ v : Constructor X,
      AbortEquiv false Γ₀ β (Tm.instantiate t v.term) (Tm.instantiate u v.term) D) :
    AbortEquiv false Γ₀ (β.snoc X) t u D :=
  constructor_ext X (atomFree_empty X) dt du fun v => by
    rw [← v.toConstructor_term]
    exact h v.toConstructor

/-- The pending-request model separates inequivalent terms over types without
atoms, at every signature and bound context. -/
theorem abortEquiv_iff_prun {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ ∀ ρ, prun d ρ = prun e ρ :=
  abortEquiv_iff_prun_of_layered (layered_empty β) d e

/-- Soundness and completeness of the repaired equations for the compatible
Freyd class, at every signature over atom-free types, including primitives
with empty replies, and at every bound context. -/
theorem abortEquiv_iff_valid {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ Reply.Valid d e :=
  abortEquiv_iff_valid_of_layered (layered_empty β) d e

end AtomFree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
