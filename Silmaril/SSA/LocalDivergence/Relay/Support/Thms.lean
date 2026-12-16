module

public import Silmaril.SSA.LocalDivergence.Relay.Support.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Support

/-!
# Supports for the relay programs

Fixing the public seed and wire suffices for equivariance of either round
and of the projection that forgets the predecessor's key. These are function
supports in Neel Krishnaswami's pool calculus. See NOTICES/KrishnaswamiSSA
for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

open Nom

variable {X : Type} [MulAction (FinPerm ℤ) X]

theorem smul_work (π : FinPerm ℤ) (hπ : ∀ a ∈ params, π a = a) (w : Worker) (q : Phase) :
    π • work (X := X) w q = work (π • w) (π • q) :=
  Proofs.smul_work π hπ w q

theorem smul_parent (π : FinPerm ℤ) (hπ : ∀ a ∈ params, π a = a) (f : Tag → ℤ → Code X)
    (hf : ∀ a x, π • f a x = f (π • a) (π x)) (p : Parent) :
    π • parent f p = parent f (π • p) :=
  Proofs.smul_parent π hπ f hf p

theorem supports_work {D : Finset ℤ} {w : Worker} {q : Phase} (hD : params ⊆ D)
    (hw : Supports (↑D : Set ℤ) w) (hq : Supports (↑D : Set ℤ) q) :
    Supports (↑D : Set ℤ) (work (X := X) w q) := by
  intro π hπ
  rw [smul_work π (fun a ha => hπ a (hD ha)), hw π hπ, hq π hπ]

theorem supports_parent {D : Finset ℤ} {f : Tag → ℤ → Code X} {p : Parent} (hD : params ⊆ D)
    (hf : FunSupports (↑D : Set ℤ) (Function.uncurry f)) (hp : Supports (↑D : Set ℤ) p) :
    Supports (↑D : Set ℤ) (parent f p) := by
  intro π hπ
  rw [smul_parent π (fun a ha => hπ a (hD ha)) f (fun a x => hf π hπ (a, x)), hp π hπ]

theorem supports_source : FunSupports (↑params : Set ℤ) source := by
  intro π hπ e
  exact smul_parent π hπ _ (fun a x => Tree.smul_ret π (Sum.inr (a, x))) (.pick e.1 (some e.2))

theorem supports_target : FunSupports (↑params : Set ℤ) target := by
  intro π hπ a
  exact smul_parent π hπ mapped (fun b _ => Tree.smul_ret π (Sum.inr b)) (.pick a none)

theorem supports_project : FunSupports (↑params : Set ℤ) project :=
  fun _ _ _ => rfl

end SSA.LocalDivergence.Relay
