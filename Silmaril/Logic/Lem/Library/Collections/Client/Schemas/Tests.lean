module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Thms
import all Silmaril.Logic.Lem.Library.Collections.Client.SetClaims
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Kernel replay on the pinned SetClaims batch and a separate subset client -/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

private def hol := SetClaims.linked .hol (.inl rfl)
private def isa := SetClaims.linked .isabelle (.inr rfl)

example : (prove? hol.development (standard hol) .refl).isSome := by lem_rfl
example : (prove? isa.development (standard isa) .refl).isSome := by lem_rfl

-- Without the target Boolean directives, these connectives stay as globals.
-- The laws still hold by SetClaims, but the conditional template must not match.
example : (prove? hol.development (standard hol) .irrefl).isNone := by lem_rfl
example : (prove? isa.development (standard isa) .strict).isNone := by lem_rfl
example : (prove? isa.development (standard isa) (.pointwise .union)).isNone := by lem_rfl
example : (prove? hol.development (standard hol) .univ).isSome := by lem_rfl
example : (prove? isa.development (standard isa) .univ).isNone := by lem_rfl

private def closed := Literals.prove? hol.development (standard hol)
  (Literals.codec hol.prepared hol.development (.refl _))

example : (closed .universal ["Set_extra", "in_univ_0"]).isSome := by lem_rfl
example : (closed .member ["Set_extra", "in_univ_1"]).isNone := by lem_rfl

-- A permuted and duplicated subset, then the same statement with one
-- term replaced. Failure to find a matching term does not refute the claim.
private def batch := SetClaims.files.append (lem_files% ["client.lem" =>
  "open import Basic_classes Num Set
val one : nat
let one = 1
val two : nat
let two = 2
assert yes: isSubsetOf {one;two;one} {two;one}
assert changed: isSubsetOf {one;two;one} {two;two}"])

private def prepared := Shallow.success
  (Standard.prepare .isabelle batch.val (profile := Standard.mathematical .isabelle)) (by lem_rfl)
private def client := batch.start prepared.val (by lem_rfl)
private def subset := Literals.prove? client.development (standard client)
  (Literals.codec client.prepared client.development (.refl _)) .subset

example : (subset ["Client", "yes"]).isSome := by lem_rfl
example : (subset ["Client", "changed"]).isNone := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas
