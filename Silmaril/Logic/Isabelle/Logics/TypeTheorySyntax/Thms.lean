module

public import Silmaril.Logic.Isabelle.Logics.TypeTheorySyntax.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.TypeTheorySyntax.Basic

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics

theorem Quote.pack_inj (x y : Quote) (s t : Nat) (h : x.pack s = y.pack t) :
    x = y ∧ s = t :=
  Proofs.Logic.Isabelle.Logics.TypeTheorySyntax.pack_inj x y s t h

theorem Quote.list_inj {α : Type} {q : α → Quote} (hq : Function.Injective q) :
    Function.Injective (Quote.list q) :=
  Proofs.Logic.Isabelle.Logics.TypeTheorySyntax.list_inj hq

/-- The final 1 retains all trailing zero bits. -/
def Quote.code : Quote ↪ ℕ := ⟨(·.pack 1), fun x y h => (pack_inj x y 1 1 h).1⟩

open Silmaril.Consequence in
/-- Assemble the subtrees of a ground inference in premise order. -/
theorem inferTree {J : Type} {D : DerivationSystem J} {r ps j H}
    (hr : D.Instance r ps j) (hp : ∀ p ∈ ps, D.derives H p) : D.derives H j := by
  obtain ⟨ts, ht, e⟩ := D.exists_trees hp
  exact ⟨.infer r j ts, .infer (e.symm ▸ hr) ht, rfl⟩

end Silmaril.Logic.Isabelle.Logics
