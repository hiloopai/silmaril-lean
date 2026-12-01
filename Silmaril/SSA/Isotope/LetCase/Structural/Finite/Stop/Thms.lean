module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Reply.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Normalize
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Reflection

/-! # Repaired LetCase reflection with possibly empty replies

The types have no atoms. Primitive argument and reply types are arbitrary, in
particular replies may be empty, and every primitive is effectful. The bound
context is arbitrary and the free context is empty. The equations are the
existing opt-in `AbortEquiv false`, and the model class is the same compatible
distributive Freyd class `Reply.Valid` used for #4290's native theorem.

Native `Equiv false` is not complete here (`Reply.EmptyBoundary`). The
pending-request model separates: it records completed exchanges in order,
like the ordered trace model, and also reports each request as pending, so a
request with an empty reply stays observable.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open scoped LetSeq.StraightLine.Structural

variable {Φ : Type} [HasTy Φ Types]

/-- Push a typed continuation through a head. An empty reply leaves no
continuation to normalize. -/
theorem bind_replay {A B : Types} {t : Term Φ 0} {k : Term Φ 1}
    (p : Head A t) (dk : HasType Φ Γ₀ (.snoc .nil A) k B)
    (cont : ∀ x : Constructor A, Normalizes B (Tm.instantiate k x.term)) :
    Normalizes B (.let₁ t k) :=
  bind_replay_proof p dk cont

/-- Every exact typing at a constructor assignment replays, by the repaired
equations, to a constructor return or a request whose body is replayed for
every reply. Empty elimination is sequenced after its scrutinee first. -/
theorem normalize {n : Nat} {β : Context n} {t : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (ρ : Assignment β) : Normalizes A (t.bsubst ρ.terms) :=
  normalize_proof d ρ

/-- Repaired extensionality at one slot of any atom-free type. -/
theorem abortEquiv_ext (X : Types) {n : Nat} {β : Context n} {D : Types}
    {t u : Term Φ (n + 1)}
    (dt : HasType Φ Γ₀ (β.snoc X) t D) (du : HasType Φ Γ₀ (β.snoc X) u D)
    (h : ∀ v : Constructor X,
      AbortEquiv false Γ₀ β (Tm.instantiate t v.term) (Tm.instantiate u v.term) D) :
    AbortEquiv false Γ₀ (β.snoc X) t u D :=
  constructor_ext X dt du h

/-- The body after a request with an empty reply has a single class: any two
typed continuations are natively equal. -/
theorem empty_continuation {n : Nat} {β : Context n} {D : Types} {t u : Term Φ (n + 1)}
    (dt : HasType Φ Γ₀ (β.snoc .empty) t D) (du : HasType Φ Γ₀ (β.snoc .empty) u D) :
    Equiv false Γ₀ (β.snoc .empty) t u D :=
  empty_slot dt du

/-- Repaired equations are sound in the compatible Freyd class. -/
theorem valid_of_abortEquiv {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) : Reply.Valid d e :=
  valid_of_abortEquiv_proof d e h

/-- The pending-request model belongs to the compatible Freyd class. -/
theorem prun_of_valid {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : Reply.Valid d e) (ρ : BoundEnv Value β) : prun d ρ = prun e ρ :=
  prun_of_valid_proof h ρ

/-- The pending-request model separates inequivalent terms. -/
theorem abortEquiv_iff_prun {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ ∀ ρ, prun d ρ = prun e ρ :=
  ⟨fun h ρ => prun_of_abortEquiv d e h ρ, reflect_proof d e⟩

/-- Soundness and completeness of the repaired equations for the compatible
Freyd class, at every signature over atom-free types, including primitives
with empty replies, and at every bound context. -/
theorem abortEquiv_iff_valid {n : Nat} {β : Context n} {t u : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A) :
    AbortEquiv false Γ₀ β t u A ↔ Reply.Valid d e :=
  ⟨valid_of_abortEquiv d e, fun h => reflect_proof d e (prun_of_valid h)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
