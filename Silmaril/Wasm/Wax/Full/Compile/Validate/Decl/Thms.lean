module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl

public section

/-! # Declarative typing versus the executable checker

The checker's acceptance (`checkSeq`) and the declarative judgement (`SeqT`) are separate
definitions. This module relates them on straight-line code from a reachable stack.

| Fragment | Direction | Condition | Theorem |
| --- | --- | --- | --- |
| `fragF1`: fixed-type (`HasType`, `plainType?`), `nop`, `drop`, `select`, `local.*`, `br_if`, `ref.is_null`, `ref.as_non_null` | sound: acceptance ⇒ `SeqT` | none | `checkSeq_sound` |
| `fragF2`: `fragF1` closed under `block`, `loop`, `if`, `try_table` | sound | none | `checkSeq_sound_structured` |
| `fragF2` | principal-result complete: accepted from any matching stack, result matches | `C.SubLaws` | `checkSeq_principal` |
| `fragF2` | acceptance ⇔ some declarative type | `C.SubLaws` | `checkSeq_ok_iff` |
| `fragF0`: `fragF1` without `select`, `ref.is_null`, `ref.as_non_null` | complete: `SeqT` ⇒ acceptance with the same result | `C.sub` reflexive | `checkSeq_complete` |
| `fragF0` | exact: acceptance with result `ys` ⇔ `SeqT … ys` | `C.sub` reflexive | `checkSeq_iff` |

`C.SubLaws` asks five things of `C.sub`:
- it is reflexive;
- it is transitive;
- removing nullability is monotone;
- only references lie below a reference type;
- numeric and vector types have no proper subtypes.

A module context satisfies all five whenever its type environment is well formed
(`SubLaws.Thms`: `moduleCtx_subLaws`). Well-formedness is decided by `checkWf`.

Both conditions are necessary:
- Without reflexivity, completeness fails (`complete_needs_refl`): the declarative
  judgement matches a type with itself, and the checker asks `C.sub`.
- On `fragF1`, the exact form fails even for a reflexive `sub` (`exact_fails_F1`):
  `ref.as_non_null` lets the declarative judgement pick a supertype, while the checker
  computes the principal, more precise type. Completeness is therefore stated up to
  matching of the result stack (`checkSeq_principal`).

Not covered yet:
- unreachable code (the polymorphic stack) and the stack-polymorphic instructions;
- legacy `try` (`try_table` is in `fragF2`);
- the other `br_on_*` instructions, the conversions and the descriptor casts.

Those rules are in `SeqT` already; the theorems relating them to the checker are the next
increment.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkSeq_sound {C : Ctx} {is : List BInstr} (hf : ∀ i ∈ is, fragF1 i = true)
    {xs : List BValType} {ι : Init} {s : St} (h : checkSeq C (stOf xs ι) is = .ok s) :
    ∃ ys ι', s = stOf ys ι' ∧ SeqT C ι is xs ys ι' :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSeq_sound hf h

theorem checkSeq_complete {C : Ctx} (hrefl : ∀ t, C.sub t t = true) {is : List BInstr}
    (hf : ∀ i ∈ is, fragF0 i = true) {ι ι' : Init} {xs ys : List BValType}
    (h : SeqT C ι is xs ys ι') : checkSeq C (stOf xs ι) is = .ok (stOf ys ι') :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSeq_complete hrefl hf h

/-- **Soundness** on structured code `fragF2` (`fragF1` closed under `block`, `loop`,
`if`). -/
theorem checkSeq_sound_structured {C : Ctx} {is : List BInstr} (hf : fragF2L is = true)
    {xs : List BValType} {ι : Init} {s : St} (h : checkSeq C (stOf xs ι) is = .ok s) :
    ∃ ys ι', s = stOf ys ι' ∧ SeqT C ι is xs ys ι' :=
  Proofs.Wasm.Wax.Full.Compile.Validate.seq_sound2 is hf h

/-- **Principal-result completeness** on `fragF2`, under `C.SubLaws`. A typed sequence is
accepted from any matching (more precise) stack. The checker's result matches the
declarative one. -/
theorem checkSeq_principal {C : Ctx} (L : C.SubLaws) {is : List BInstr}
    (hf : fragF2L is = true) {ι ι' : Init} {xs ys xs₀ : List BValType}
    (h : SeqT C ι is xs ys ι') (h₀ : C.MatchesL xs₀ xs) :
    ∃ ys₀, checkSeq C (stOf xs₀ ι) is = .ok (stOf ys₀ ι') ∧ C.MatchesL ys₀ ys :=
  Proofs.Wasm.Wax.Full.Compile.Validate.seq_principal2 L hf h h₀

/-- Acceptance and typing coincide on `fragF2` up to principal results. Under
`C.SubLaws`, the checker accepts from `xs` exactly when the sequence has some declarative
type from `xs`. -/
theorem checkSeq_ok_iff {C : Ctx} (L : C.SubLaws) {is : List BInstr}
    (hf : fragF2L is = true) {ι : Init} {xs : List BValType} :
    (∃ s, checkSeq C (stOf xs ι) is = .ok s) ↔ ∃ ys ι', SeqT C ι is xs ys ι' :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSeq_ok_iff L hf

theorem fragF1_of_fragF0 {i : BInstr} (h : fragF0 i = true) : fragF1 i = true := by
  simp [fragF1, h]

theorem checkSeq_iff {C : Ctx} (hrefl : ∀ t, C.sub t t = true) {is : List BInstr}
    (hf : ∀ i ∈ is, fragF0 i = true) {ι ι' : Init} {xs ys : List BValType} :
    checkSeq C (stOf xs ι) is = .ok (stOf ys ι') ↔ SeqT C ι is xs ys ι' :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSeq_iff hrefl hf

/-- Completeness needs a reflexive `C.sub`: a typed `fragF0` sequence the checker rejects. -/
theorem complete_needs_refl :
    (∀ i ∈ irreflSeq, fragF0 i = true) ∧ SeqT irreflCtx #[false] irreflSeq [] [] #[true] ∧
      ∀ s, checkSeq irreflCtx (stOf [] #[false]) irreflSeq ≠ .ok s :=
  ⟨by decide, Proofs.Wasm.Wax.Full.Compile.Validate.irrefl_seqT,
    Proofs.Wasm.Wax.Full.Compile.Validate.irrefl_rejected⟩

/-- On `fragF1` the exact correspondence fails for a reflexive `sub`: `ref.as_non_null` has
a declarative type the checker does not return (it returns the principal one). -/
theorem exact_fails_F1 :
    (∀ t, eqAnyCtx.sub t t = true) ∧
    SeqT eqAnyCtx #[] [.refAsNonNull] [.ref ⟨true, .eq⟩] [.ref ⟨false, .any⟩] #[] ∧
    checkSeq eqAnyCtx (stOf [.ref ⟨true, .eq⟩] #[]) [.refAsNonNull] ≠
      .ok (stOf [.ref ⟨false, .any⟩] #[]) :=
  Proofs.Wasm.Wax.Full.Compile.Validate.exact_fails_F1

end Silmaril.Wasm.Wax.Full.Validate
