module

public import Silmaril.Calculi.Forth.Control.Denotation.Tree.Defs
import Silmaril.Calculi.Forth.Control.Denotation.Agreement.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Tree

/-! # Weak-tree agreement for the λSSA compiler -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation

open Isotope Isotope.LambdaSSA Isotope.LambdaSSA.Semantics

universe v
variable {α Φ W : Type} {E : Type v → Type v} {n : Nat}
variable (input : Env α) (raw : Interaction.Primitive E Φ α)

/-- The Forth fold and the λSSA tree differ only in how a return value is packaged. -/
theorem fold_term (a : Tm Φ) (xs : List (Cell α)) (w : W) :
    folded input raw (openCode (term a)) ⟨xs, w⟩ =
      (Interaction.term raw input a >>= fun x => pure (valued xs (x, w))) := by
  rw [folded, Forth.Denotation.fold_code, term_eq, Proofs.lift_term, bind_assoc]
  simp only [pure_bind, Function.comp_apply]

theorem fold_region (r : Region Φ) (xs : List (Cell α)) (w : W) :
    folded input raw (openCode (region r)) ⟨xs, w⟩ =
      (Interaction.region raw input r >>= fun p => pure (tagged xs (p, w))) := by
  rw [folded, Forth.Denotation.fold_code, region_eq, Proofs.lift_region, bind_assoc]
  simp only [pure_bind, Function.comp_apply]

theorem fold_entry (r : Region Φ) (x : Value α) (xs : List (Cell α)) (w : W) :
    folded input raw (entry r) ⟨.val x :: xs, w⟩ =
      (Interaction.region raw (extend input x) r >>= fun p => pure (tagged xs (p, w))) := by
  rw [folded, Forth.Denotation.fold_code, entry_eq, Proofs.lift_region, bind_assoc]
  simp only [pure_bind, Function.comp_apply]

theorem fold_compile (bs : Fin n → Region Φ) (i : Fin n) (x : Value α)
    (xs : List (Cell α)) (w : W) :
    folded input raw (compile bs) ⟨.jump i.val x :: xs, w⟩ =
      (Interaction.region raw (extend input x) (bs i) >>= fun p => pure (tagged xs (p, w))) := by
  rw [folded, Forth.Denotation.fold_code, compile_eq, Proofs.lift_region, bind_assoc]
  simp only [pure_bind, Function.comp_apply]

/-- Keep each λSSA call visible, with a continuation for every possible reply. -/
theorem term_tree (a : Tm Φ) (xs : List (Cell α)) (w : W) :
    folded input Interaction.request (openCode (term a)) ⟨xs, w⟩ =
      (Interaction.term Interaction.request input a >>= fun x => pure (valued xs (x, w))) :=
  fold_term input Interaction.request a xs w

theorem region_tree (r : Region Φ) (xs : List (Cell α)) (w : W) :
    folded input Interaction.request (openCode (region r)) ⟨xs, w⟩ =
      (Interaction.region Interaction.request input r >>= fun p => pure (tagged xs (p, w))) :=
  fold_region input Interaction.request r xs w

theorem entry_tree (r : Region Φ) (x : Value α) (xs : List (Cell α)) (w : W) :
    folded input Interaction.request (entry r) ⟨.val x :: xs, w⟩ =
      (Interaction.region Interaction.request (extend input x) r >>=
        fun p => pure (tagged xs (p, w))) :=
  fold_entry input Interaction.request r x xs w

/-- The tag selects a valid source region. Its outward label, payload and
the caller's stack and world are retained on return. -/
theorem compile_tree (bs : Fin n → Region Φ) (i : Fin n) (x : Value α)
    (xs : List (Cell α)) (w : W) :
    folded input Interaction.request (compile bs) ⟨.jump i.val x :: xs, w⟩ =
      (Interaction.region Interaction.request (extend input x) (bs i) >>=
        fun p => pure (tagged xs (p, w))) :=
  fold_compile input Interaction.request bs i x xs w

end Silmaril.Calculi.Forth.Control.Denotation
