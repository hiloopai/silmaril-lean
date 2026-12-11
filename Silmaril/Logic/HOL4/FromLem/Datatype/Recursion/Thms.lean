module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Recursion.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Recursion

@[expose] public section

/-! # Case analysis and primitive recursion on named HOL4 constructors -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Recursion

open Lem
open Lem.Datatype (Field Group Header Sizes)
variable {H : Header} {G : Group H} {ν : Sizes H.lengths} {I : Core.TypeModel}
  {O : TypeOps} {p : Mapping.Plan} {B : Library O} {S : Signature O}
  (b : Bindings G ν p B S) (N : Model S) (std : Standard B N.families)
  (σ : Fin H.params → Ty O 0) (h : G.Realizes I) (ok : Implements b h N σ)
  {R : H.Index → Type} (step : Step (I := I) ν (params N.families σ) G R)

include ok in
theorem recursor_clauses : Clauses b N std σ step (recursor ν _ h step) := by
  intro i c xs
  rw [make_eq b h N std σ ok]
  exact Proofs.Logic.HOL4.FromLem.Datatype.Recursion.recursor_make ν _ h step i c xs

include ok in
theorem unique (f) (law : Clauses b N std σ step f) : f = recursor ν _ h step := by
  apply Proofs.Logic.HOL4.FromLem.Datatype.Recursion.recursor_unique
  simpa only [Clauses, make_eq b h N std σ ok] using law

include ok in
theorem existsUnique : ∃! f, Clauses b N std σ step f :=
  ⟨_, recursor_clauses b N std σ h ok step, unique b N std σ h ok step⟩

variable (i : H.Index) {Y : Type}

include ok in
theorem cases_make (c : G.Tag i) (xs) (fs : Branches (I := I) ν (params N.families σ) G i Y) :
    cases h i _ (make b N std σ i c xs) fs = fs c xs := by
  rw [make_eq b h N std σ ok]
  exact congrArg (fun v => fs v.1 v.2) ((h.out ν _ i).apply_symm_apply ⟨c, xs⟩)

include ok in
/-- An independently supplied case operator must satisfy the constructor clauses. -/
theorem cases_unique
    (op : Case (ν := ν) (G := G) (I := I) N σ i Y)
    (clauses : ∀ c xs fs, op (make b N std σ i c xs) fs = fs c xs) :
    op = cases h i (params N.families σ) := by
  funext x fs
  obtain ⟨c, xs, rfl⟩ := exhaustive b h N std σ ok i x
  rw [clauses, cases_make b N std σ h ok]

variable (op : (Y : Type) → Case (ν := ν) (G := G) (I := I) N σ i Y)

include ok in
theorem caseLaw : CaseLaw b N std σ i (fun _ => cases h i (params N.families σ)) :=
  fun _ c xs fs => cases_make b N std σ h ok i c xs fs

include ok in
theorem method_eq (law : CaseLaw b N std σ i op) (c : G.Tag i) {a : Core.Ty H.params} (o : G.Op ν i c a) :
    method b N std σ i op c o = h.evalOp (params N.families σ) o := by
  have e := funext fun Y => cases_unique b N std σ h ok i (op Y) (law Y)
  rw [method, e, funext (make_eq b h N std σ ok i c)]
  rfl

end Silmaril.Logic.HOL4.FromLem.Datatype.Recursion
