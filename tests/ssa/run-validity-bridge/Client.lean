module

import Silmaril.SSA.Refinement.RunValidityBridge.Examples
import Silmaril.SSA.Refinement.IndexedPosts.Thms

/-! Clients of the bridge to Neel Krishnaswami's SC predicate.
The private-name examples reuse the existing IndexedPosts proofs. -/

namespace SSA.Refinement.RunValidity.Bridge

open Ref Outbox.N5 IndexedPosts
open scoped ProdAlg

/-- The source triple uses the original label constructor and its ret rule. -/
example {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
    {I : ModelD16 A S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    (L : LTyRD16 T.parts Γ l) : (livePart T).ValidLab (ξ := ξ) L .stoup L := by
  rw [part_eq]
  exact Ref.SafeRel.ValidLab.stoup ret L

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {D : Finset A}
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- H2 can fail with a fixed stop post and a shrinking return post. -/
example (hl : l ∈ D) :
    let Q := fun (d : Finset A) => {_x : PUnit.{1} × Resources A | d.card = D.card}
    (M).SafeDRev sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) ∧
      ¬ SC.Pool.ValidRuns M sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) :=
  ⟨(fixed_count hl).1, fun h => (fixed_count hl).2 (to_event h).returns⟩

/-- A monotone but knowledge-sensitive return post refutes unrestricted H3. -/
example (hl : l ∈ D) :
    let Q := atLeast (Y := PUnit.{1} × Resources A) (D.card + 1)
    Monotone Q ∧ Pool.EquivSRev M sem (fun _ => ∅) D (Tree.ret .unit) (wide l) (part l (.num 0)) ∧
      SC.Pool.ValidRuns M sem Q (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      ¬ SC.Pool.ValidRuns M sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) := by
  obtain ⟨he, _, hv, hn⟩ := hidden_count hl
  exact ⟨atLeast_mono, he, Bridge.of_outbox hv, fun h => hn (to_event h).returns⟩

/-- The fixed zero-cell post transfers and retains the initial part. -/
example (hl : l ∈ D) :
    SC.Pool.ValidRuns M sem (fun _ => {y | y.2 ∈ (zero l).sem ∧ y.2 = part l (.num 0)})
      (fun _ => ∅) D (wide l) (part l (.num 0)) :=
  ro_inv (n5 hl).1 (Outbox.N5.read_only hl)

end SSA.Refinement.RunValidity.Bridge
