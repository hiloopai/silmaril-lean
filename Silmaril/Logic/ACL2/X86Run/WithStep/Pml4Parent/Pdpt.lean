module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Structural
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source

@[expose] public section

/-!
The pinned PML4 parent after its fault binder: the FAULT-FLG split, the nil-fault
PDPT-base and PDPT-call frames, and the post-PDPT binder and return. The binder and
return are the pinned #7398 `Pml4Returns.Source.finish` body, so its projection is
reused. The fault arm stays the exact pinned Raw subterm.

The continuation is located by descending the lambda bodies of the generated
`Source.remainder`, so it does not restate the frames that precede the fault binder.
-/

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Pdpt

open Standard Object Translated

/-- Descend through translated lambda bodies, tracking the lexical scope. -/
def descend : List Name → Raw → List Name × Raw
  | _, .lambda formals body _ => descend formals body
  | scope, raw => (scope, raw)

/-- The pinned continuation after the fault binder, and its scope. -/
def located : List Name × Raw := descend Source.remainderScope Source.remainder

/-- The body under the outer lambda of a Raw term, if it has one. -/
def lambdaBody : Raw → Raw
  | .lambda _ body _ => body
  | raw => raw

/-- The fault-binder formals: FAULT-FLG, VAL, X86, then the bindings carried to PDPT. -/
def faultScope : List Name := [⟨"X86ISA", "FAULT-FLG"⟩, ⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "X/D-ALL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]

def pdptBaseFormals : List Name := [⟨"X86ISA", "PAGE-DIR-PTR-TABLE-BASE-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "X/D-ALL"⟩, ⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
def pdptBaseActuals : RawArgs := RawArgs.ofList [
  .call ⟨"COMMON-LISP", "ASH"⟩
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32E-PML4EBITS->PDPT$INLINE"⟩ (RawArgs.ofList [.var ⟨"X86ISA", "ENTRY"⟩]),
      .quote (.integer 12)]),
  .var ⟨"X86ISA", "MARKING-VIEW?"⟩, .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩, .var ⟨"X86ISA", "X86"⟩,
  .var ⟨"X86ISA", "CPL"⟩, .var ⟨"X86ISA", "R-W-X"⟩, .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
  .var ⟨"X86ISA", "NXE"⟩, .var ⟨"X86ISA", "AC"⟩, .var ⟨"X86ISA", "SMAP"⟩, .var ⟨"X86ISA", "SMEP"⟩,
  .var ⟨"X86ISA", "WP"⟩, .var ⟨"X86ISA", "X/D-ALL"⟩, .var ⟨"X86ISA", "R/W-ALL"⟩,
  .var ⟨"X86ISA", "U/S-ALL"⟩, .var ⟨"X86ISA", "LIN-ADDR"⟩]

/-- The PDPT result is bound to MV; the entry address and marking view are carried. -/
def pdptFormals : List Name := [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
def pdptActuals : RawArgs := RawArgs.ofList [
  .call ⟨"X86ISA", "IA32E-LA-TO-PA-PAGE-DIR-PTR-TABLE"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "LIN-ADDR"⟩, .var ⟨"X86ISA", "PAGE-DIR-PTR-TABLE-BASE-ADDR"⟩,
      .var ⟨"X86ISA", "U/S-ALL"⟩, .var ⟨"X86ISA", "R/W-ALL"⟩, .var ⟨"X86ISA", "X/D-ALL"⟩,
      .var ⟨"X86ISA", "WP"⟩, .var ⟨"X86ISA", "SMEP"⟩, .var ⟨"X86ISA", "SMAP"⟩, .var ⟨"X86ISA", "AC"⟩,
      .var ⟨"X86ISA", "NXE"⟩, .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
      .var ⟨"X86ISA", "R-W-X"⟩, .var ⟨"X86ISA", "CPL"⟩, .var ⟨"X86ISA", "X86"⟩]),
  .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩, .var ⟨"X86ISA", "MARKING-VIEW?"⟩]

/-- The post-PDPT MV binder and return: the body of the pinned #7398 finish source. -/
def finishRaw : Raw := lambdaBody Pml4Returns.Source.finish

/-- The pinned fault arm, kept as Raw. -/
def faultRaw : Raw :=
  match located.2 with
  | .ite _ yes _ => yes
  | raw => raw

variable (calls : Pml4Walk.Calls)

def pdptBase : Frame (signature calls) faultScope pdptBaseFormals :=
  Frame.ofRaw _ _ _ pdptBaseActuals (by decide) (by rfl) (by rfl)

def pdpt : Frame (signature calls) pdptBaseFormals pdptFormals :=
  Frame.ofRaw _ _ _ pdptActuals (by decide) (by rfl) (by rfl)

def finish : Term (signature calls) pdptFormals := Term.ofRaw _ _ finishRaw (by rfl)

def faultFlag : Term (signature calls) faultScope := Term.ofRaw _ _ (.var ⟨"X86ISA", "FAULT-FLG"⟩) (by rfl)

def faultArm : Term (signature calls) faultScope := Term.ofRaw _ _ faultRaw (by rfl)

def nilFault : Term (signature calls) faultScope := (pdptBase calls).close ((pdpt calls).close (finish calls))

def continuation : Term (signature calls) faultScope :=
  (faultFlag calls).branch (faultArm calls) (nilFault calls)

/-- The scope reached after the pinned fault binder is `faultScope`. -/
theorem located_scope : located.1 = faultScope := rfl

/-- The split, both PDPT frames and the #7398 return body reassemble the pinned continuation. -/
theorem continuation_source : (continuation calls).raw = located.2 := rfl

/-- The pinned #7398 finish source binds MV, the entry address and the marking view in order. -/
theorem finish_source :
    Pml4Returns.Source.finish = .lambda pdptFormals finishRaw (RawArgs.ofList
      [.var ⟨"ACL2", "MV"⟩, .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩, .var ⟨"X86ISA", "MARKING-VIEW?"⟩]) := rfl

/-! Evaluation. Slots of `faultScope`: 0 FAULT-FLG, 1 VAL, 2 X86, 3 LIN-ADDR, 4 U/S-ALL,
5 R/W-ALL, 6 X/D-ALL, 7 WP, 8 SMEP, 9 SMAP, 10 AC, 11 NXE, 12 IMPLICIT-SUPERVISOR-ACCESS,
13 R-W-X, 14 CPL, 15 P-ENTRY-ADDR, 16 ENTRY, 17 MARKING-VIEW?. -/

/-- IF: a NIL fault flag selects the PDPT arm, any other flag the pinned fault arm. -/
theorem continuation_eval (env : Fin 18 → Object) :
    (continuation calls).eval (interpretation calls) env =
      if env 0 = nil then (nilFault calls).eval (interpretation calls) env
      else (faultArm calls).eval (interpretation calls) env := rfl

/-- Lambda: the nil-fault arm enters the PDPT-base frame, then the PDPT frame. -/
theorem nilFault_eval_frames (env : Fin 18 → Object) :
    (nilFault calls).eval (interpretation calls) env =
      (finish calls).eval (interpretation calls)
        ((pdpt calls).enter (interpretation calls) ((pdptBase calls).enter (interpretation calls) env)) := by
  rfl

/-- The PDPT-base frame binds the shifted PDPT field of ENTRY and carries fifteen bindings. -/
theorem pdptBase_enter (env : Fin 18 → Object) :
    (pdptBase calls).enter (interpretation calls) env =
      ![Pml4EntryFields.tableBase (env 16), env 17, env 15, env 2, env 14, env 13, env 12, env 11,
        env 10, env 9, env 8, env 7, env 6, env 5, env 4, env 3] := by
  rfl

/-- MV handoff: the PDPT frame binds MV to the explicit PDPT call on its fourteen arguments. -/
theorem pdpt_enter (env : Fin 16 → Object) :
    (pdpt calls).enter (interpretation calls) env =
      ![calls.pdpt ![env 15, env 0, env 14, env 13, env 12, env 11, env 10, env 9, env 8, env 7,
        env 6, env 5, env 4, env 3], env 2, env 1] := by
  rfl

attribute [local irreducible] mvNth equal in
/-- MV binder and return: the parent's post-PDPT body evaluates as the #7398 finish projection. -/
theorem finish_eval (result address marking : Object) :
    (finish calls).eval (interpretation calls) ![result, address, marking] =
      Pml4Returns.finish (Pml4Walk.returnCalls calls) address marking result := rfl

/-- The nil-fault arm is the #7398 finish projection of the explicit PDPT call. -/
theorem nilFault_eval (env : Fin 18 → Object) :
    (nilFault calls).eval (interpretation calls) env =
      Pml4Returns.finish (Pml4Walk.returnCalls calls) (env 15) (env 17)
        (calls.pdpt ![env 3, Pml4EntryFields.tableBase (env 16), env 4, env 5, env 6, env 7, env 8,
          env 9, env 10, env 11, env 12, env 13, env 14, env 2]) := by
  rw [nilFault_eval_frames, pdptBase_enter, pdpt_enter]
  exact finish_eval calls _ _ _

/-- With a NIL fault flag, the pinned continuation returns the finish projection of the PDPT call. -/
theorem continuation_eval_of_nil (env : Fin 18 → Object) (h : env 0 = nil) :
    (continuation calls).eval (interpretation calls) env =
      Pml4Returns.finish (Pml4Walk.returnCalls calls) (env 15) (env 17)
        (calls.pdpt ![env 3, Pml4EntryFields.tableBase (env 16), env 4, env 5, env 6, env 7, env 8,
          env 9, env 10, env 11, env 12, env 13, env 14, env 2]) := by
  rw [continuation_eval, ite_eq_left h, nilFault_eval]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Pdpt
