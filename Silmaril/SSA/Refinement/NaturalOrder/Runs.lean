module

public import Silmaril.SSA.Refinement.NaturalOrder.Counter
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Count

/-! The operational side of Neel Krishnaswami's *ssa-v2*, concurrent
invariant safety §1.3, N8. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NaturalOrder.N8

open Nom SepAlg
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l a : A} {R : Std.Fml A}
  {P : Finset A → Set (Val A × Resources A)} {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- Every open return is the parent's numeral 2 with the singleton
containing 2 at the original address. All reachable prefixes are fault-free. -/
theorem runs (hl : l ∈ D) :
    Outbox.Valid M sem (fun _ => {(.num 2, part l (.num 2))}) (fun _ => ∅)
      D (wide l) (part l (.num 0)) :=
  Proofs.runs hl

/-- No replacement standard lock invariant makes the exact run exit
safe under the two half-share transfers. -/
theorem separation (hl : l ∈ D) :
    Outbox.Valid M sem (fun _ => {(.num 2, part l (.num 2))}) (fun _ => ∅)
      D (wide l) (part l (.num 0)) ∧
    ∀ R, ¬ (M).SafeDRev sem (fun _ => {z | z.1 = .num 2}) Sp D (program l R) (part l (.num 0)) :=
  ⟨runs hl, fun _ h => Nat.zero_ne_add_one 1 (Val.num.inj (all_exits h (.num 0)).choose_spec)⟩

end SSA.Refinement.NaturalOrder.N8
