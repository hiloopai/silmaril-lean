module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Link
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.DeclBot

public section

/-! # Linking the module verdict to the declarative judgements

What `checkModule m cd = .ok` gives:

* `checkModule_wf`: the module's type environment is well formed (`TypeEnv.Wf`). The
  type-section check includes `checkWf`, so this holds by construction. `checkWf` never
  fails once the type definitions pass (`checkTypes_eq_checkTypeDefs`, `Obligations`).
* `checkModule_subLaws`: the module context satisfies the subtyping laws, so the
  principal-completeness theorems of `Decl` apply to it.
* `checkModule_bodies`: every function body in the fragment `fragF3` (`DeclBot`) is
  typed by the declarative judgement with bottom types (`BodyB`), in the function's
  context. `fragF3` contains every hint-free body (`fragF3L_of_noHint`), so
  `checkModule_bodies_noHint` states this for every body of a hint-free payload.

Also restated from `DeclBot`:

* `checkBody_sound`: a body the checker accepts is typed (`BodyB`).

The converse, on reachable structured code (`fragF2`), is in `Complete`.
* `checkSeq_finish_sound`: block-level soundness, including unreachable code.
* `botSelect`: `unreachable; select; ref.is_null` is accepted, has no `SeqT` typing,
  and is typed with the bottom types (`botSelect_seqB`).
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkSeq_finish_sound {C : Ctx} {is : List BInstr} (hf : fragF3L is = true)
    {xs : List BValType} {ι : Init} {rs : List BValType} {s' : St}
    (h : checkSeq C (stOf xs ι) is = .ok s') (hfin : C.finish rs s' = .ok ()) :
    SeqOkB C ι is (xs.map .val) rs s'.init :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkSeq_finish_sound hf h hfin

theorem checkBody_sound {C : Ctx} {n : Nat} {body : List BInstr} (hf : fragF3L body = true)
    (h : checkBody C n body = .ok ()) : BodyB C n body :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBody_sound hf h

theorem botSelect_accepted :
    checkSeq ({} : Ctx) (stOf [] #[]) botSelectSeq = .ok { stk := [.val .i32], unr := true } :=
  Proofs.Wasm.Wax.Full.Compile.Validate.botSelect_accepted

theorem botSelect_not_seqT (ys : List BValType) (ι' : Init) :
    ¬ SeqT ({} : Ctx) #[] botSelectSeq [] ys ι' :=
  Proofs.Wasm.Wax.Full.Compile.Validate.botSelect_not_seqT ys ι'

/-- With the bottom types, `unreachable; select; ref.is_null` is typed. -/
theorem botSelect_seqB :
    SeqOkB ({} : Ctx) #[] botSelectSeq [] [.i32] #[] :=
  checkSeq_finish_sound (C := {}) (xs := []) (by decide) botSelect_accepted rfl

theorem checkModule_wf {m : Module} {cd : Bool} (h : checkModule m cd = .ok) :
    (TypeEnv.ofGroups m.types).Wf :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_wf h

theorem checkModule_subLaws {m : Module} {cd : Bool} (h : checkModule m cd = .ok) :
    (moduleCtx m cd).SubLaws :=
  moduleCtx_subLaws (checkModule_wf h)

theorem checkModule_bodies {m : Module} {cd : Bool} (h : checkModule m cd = .ok) :
    ∀ p ∈ m.code.zipIdx, fragF3L p.1.body = true → ∃ ps rs,
      (moduleCtx m cd).funcType? m.functions[p.2]! = some (ps, rs) ∧
      BodyB { moduleCtx m cd with locals := (ps ++ p.1.locals).toArray, returns := rs }
        ps.length p.1.body :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkModule_bodies h

/-- Every body without `hinted` wrappers is in the fragment `fragF3`. That is every body
of a payload: payload bodies are hint-free, and hints live in `Target.Metadata`. -/
theorem fragF3L_of_noHint (is : List BInstr) (h : ∀ j ∈ preorderList is, isHintedNode j = false) :
    fragF3L is = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.fragF3L_of_noHint is h

/-- **Soundness of the checker for hint-free bodies**, with no fragment restriction. -/
theorem checkBody_sound_noHint {C : Ctx} {n : Nat} {body : List BInstr}
    (hf : ∀ j ∈ preorderList body, isHintedNode j = false) (h : checkBody C n body = .ok ()) :
    BodyB C n body :=
  checkBody_sound (fragF3L_of_noHint body hf) h

/-- **Every body of an accepted, hint-free module** is typed by the declarative judgement
with bottom types, in its function's context. -/
theorem checkModule_bodies_noHint {m : Module} {cd : Bool} (h : checkModule m cd = .ok)
    (hf : ∀ c ∈ m.code, ∀ j ∈ preorderList c.body, isHintedNode j = false) :
    ∀ p ∈ m.code.zipIdx, ∃ ps rs,
      (moduleCtx m cd).funcType? m.functions[p.2]! = some (ps, rs) ∧
      BodyB { moduleCtx m cd with locals := (ps ++ p.1.locals).toArray, returns := rs }
        ps.length p.1.body :=
  fun p hp => checkModule_bodies h p hp
    (fragF3L_of_noHint _ (hf p.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))))

end Silmaril.Wasm.Wax.Full.Validate
