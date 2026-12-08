module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubLaws
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Decl

public section

/-! # Subtyping laws of a well-formed type environment, and module contexts

In a well-formed environment (`TypeEnv.Wf`, decided by `checkWf`), defined-type matching
`defSub` is following declared supertypes (`Up`) to an equivalent type (`defSub_iff`,
with `eqv_iff` for equivalence); the sound direction holds for `defSubN` in any
environment (`defSubN_sound`), and heap-type and value matching are transitive. A module context's subtyping (the reflexive closure of
`valSub`) then satisfies every law `Decl` needs (`moduleCtx_subLaws`). So the checker
returns principal results on module contexts (`checkSeq_principal_module`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

namespace TypeEnv

/-- Type-index equivalence is equality of canonical representatives, both in range. -/
theorem eqv_iff {E : TypeEnv} {x y : Nat} :
    E.eqv x y = true ↔ x < E.canon.size ∧ y < E.canon.size ∧ E.canon[x]! = E.canon[y]! :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.eqv_iff

/-- **Soundness of bounded defined-type matching**, with no well-formedness premise: if
`defSubN n x y` holds, following declared supertypes from `x` reaches a type equivalent to
`y`. -/
theorem defSubN_sound {E : TypeEnv} {n x y : Nat} (h : E.defSubN n x y = true) :
    ∃ z, Up E x z ∧ E.eqv z y = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.defSubN_sound h

/-- **Defined-type subtyping, declaratively**: in a well-formed environment, `x` matches `y`
exactly when following declared supertypes from `x` reaches a type equivalent to `y`. -/
theorem defSub_iff {E : TypeEnv} (W : E.Wf) {x y : Nat} :
    E.defSub x y = true ↔ ∃ z, Up E x z ∧ E.eqv z y = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.defSub_iff W

theorem checkWf_iff (E : TypeEnv) : E.checkWf = true ↔ E.Wf :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.checkWf_iff

theorem heapSub_trans {E : TypeEnv} (W : E.Wf) {a b c : HeapType Nat}
    (h₁ : E.heapSub a b = true) (h₂ : E.heapSub b c = true) : E.heapSub a c = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.heapSub_trans W h₁ h₂

theorem valSub_trans {E : TypeEnv} (W : E.Wf) {a b c : BValType}
    (h₁ : E.valSub a b = true) (h₂ : E.valSub b c = true) : E.valSub a c = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.valSub_trans W h₁ h₂

theorem defSub_trans {E : TypeEnv} (W : E.Wf) {x y w : Nat}
    (h₁ : E.defSub x y = true) (h₂ : E.defSub y w = true) : E.defSub x w = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv.defSub_trans W h₁ h₂

end TypeEnv

open Proofs.Wasm.Wax.Full.Compile.Validate.TypeEnv in
/-- A module context's subtyping satisfies the laws of `Decl` when its type environment
is well formed. -/
theorem moduleCtx_subLaws {m : Module} {cd : Bool} (W : (TypeEnv.ofGroups m.types).Wf) :
    (moduleCtx m cd).SubLaws where
  refl t := by simp [moduleCtx, TypeEnv.closure]
  trans _ _ _ h₁ h₂ := closure_trans W h₁ h₂
  nonNull _ _ h := closure_nonNull h
  refKind _ _ h := closure_refKind h
  numInv u t ht h := closure_numInv (fun r e => by subst e; simp [isNumVec] at ht) h

/-- Principal-result completeness on a module context. -/
theorem checkSeq_principal_module {m : Module} {cd : Bool}
    (W : (TypeEnv.ofGroups m.types).checkWf = true) {C : Ctx}
    (hC : C.sub = (moduleCtx m cd).sub) {is : List BInstr} (hf : fragF2L is = true)
    {ι ι' : Init} {xs ys xs₀ : List BValType} (h : SeqT C ι is xs ys ι') (h₀ : C.MatchesL xs₀ xs) :
    ∃ ys₀, checkSeq C (stOf xs₀ ι) is = .ok (stOf ys₀ ι') ∧ C.MatchesL ys₀ ys := by
  have L := moduleCtx_subLaws (cd := cd) ((TypeEnv.checkWf_iff _).mp W)
  exact Proofs.Wasm.Wax.Full.Compile.Validate.seq_principal2
    ⟨fun t => hC ▸ L.refl t, fun a b c => hC ▸ L.trans a b c, fun r s => hC ▸ L.nonNull r s,
     fun u r => hC ▸ L.refKind u r, fun u t => hC ▸ L.numInv u t⟩ hf h h₀

end Silmaril.Wasm.Wax.Full.Validate
