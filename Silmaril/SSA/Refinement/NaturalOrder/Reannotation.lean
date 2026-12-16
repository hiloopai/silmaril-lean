module

public import Silmaril.SSA.Refinement.NaturalOrder.Counter
public import Silmaril.SSA.Refinement.NaturalOrder.ReannotationDefs
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Forget
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Reannotation
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Necessary

/-!
# All standard annotations of the two locked increments

Independent proof of **Neel Krishnaswami**'s N8 obstruction in
*ssa-v2*, `notes/concurrent/invariant-safety.md` §§1.3, 2(f), revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NaturalOrder.N8

open Nom
open Outbox.N5 (part occupied Resources)

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}
  {R : Std.Fml A} {F : A → Contract A} {G : A → A → Contract A}
  {P : Finset A → Set (Val A × Resources A)} {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- The original tree uses the same half share for all four fork annotations. -/
theorem program_eq_annotated :
    program l R = annotated l R (fun a => (half a R, half a R)) (fun a _ => (half a R, half a R)) :=
  rfl

/-- No choice of the five formulas narrows the exit value. An indexed
post can admit different values at different knowledge sets. -/
theorem annotated_necessary (hs : (M).SafeDRev sem P Sp D (annotated l R F G) (part l (.num 0))) :
    sem R = sem (occupied l) ∧ ∀ v, ∃ K, (v, part l v) ∈ P K :=
  Proofs.annotated_necessary hs

/-- Exact expressivity of all standard annotations at a fixed return post.
The entry and stop formulas need not coincide. -/
theorem annotation_iff {Q : Set (Val A × Resources A)} (hl : l ∈ D) :
    (∃ R F G, (M).SafeDRev sem (fun _ => Q) Sp D (annotated l R F G) (part l (.num 0))) ↔
      ∀ v, (v, part l v) ∈ Q :=
  Proofs.annotation_iff hl

/-- Even the value-only post of the serial program cannot be recovered
by changing the formulas in the locked program. -/
theorem no_annotations :
    ¬ (M).SafeDRev sem (fun _ => {z | z.1 = .num 2}) Sp D (annotated l R F G) (part l (.num 0)) :=
  fun hs => Nat.zero_ne_add_one 1 (Val.num.inj ((annotated_necessary hs).2 (.num 0)).choose_spec)

/-- The five slots parameterize exactly the trees with this erasure.
The equality is literal equality of unannotated trees. -/
theorem forget_iff {c : Code A} :
    c.forget = (wide l).forget ↔ ∃ R F G, c = annotated l R F G :=
  Proofs.forget_iff

/-- Characterize the fixed posts attainable by any annotation of the
erased N8 tree. -/
theorem erased_safe_iff {Q : Set (Val A × Resources A)} (hl : l ∈ D) :
    (∃ c : Code A, c.forget = (wide l).forget ∧
      (M).SafeDRev sem (fun _ => Q) Sp D c (part l (.num 0))) ↔
      ∀ v, (v, part l v) ∈ Q :=
  Proofs.erased_safe_iff hl

end SSA.Refinement.NaturalOrder.N8
