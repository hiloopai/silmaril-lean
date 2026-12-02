module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Defs
public import Silmaril.Logic.Milawa.Level9.Mixed.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Defs

/-! Concrete Level 11 UREWRITE guards on decoded trace records. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite.Unconditional

open ClauseRewrite.Live (TraceRecord)
open Level9.Mixed (worldContext)

structure Selection where
  theoryName : String
  worldIndex : Nat

/-- Fast mode ignores the source's fourth extras slot. Slow mode retains
the exact trace vector for FIRST or the exact trace matrix for ALL. -/
inductive Mode (Stored : Type) where
  | fast
  | slow (records : Stored)

abbrev FirstMode := Mode (List TraceRecord)
abbrev AllMode := Mode (List (List TraceRecord))

def rowOk (ctx : Context) (worlds : List World) (selection : Selection)
    (mode : FirstMode) (original result : Clause) : Bool :=
  let live := worldContext ctx worlds selection.worldIndex
  (clauseFormula original).any fun goal =>
    (clauseFormula result).any fun claim =>
      (Level9.Live.compute live worlds selection.worldIndex selection.theoryName original).any
        fun computed =>
          computed.claimsGuard live original result goal [claim] &&
            match mode with
            | .fast => true
            | .slow records => computed.traces.map TraceRecord.encode == records

def firstOk (ctx : Context) (worlds : List World) (selection : Selection)
    (mode : FirstMode) (old current : Goals) : Bool :=
  match old, current with
  | before :: _, after :: _ =>
    urewriteFirstProjectionOk after old current && rowOk ctx worlds selection mode before after
  | _, _ => false

def rowModes (mode : AllMode) (old : Goals) : List FirstMode :=
  match mode with
  | .fast => old.map (fun _ => .fast)
  | .slow records => records.map Mode.slow

/-- Each old row must yield its exact forward residual. A defined FAIL
trace can leave a row unchanged. An unsupported recurrence fails the guard. -/
def rowsOk (ctx : Context) (worlds : List World) (selection : Selection) :
    List FirstMode → Goals → Goals → Bool
  | [], [], [] => true
  | mode :: modes, before :: old, after :: current =>
    rowOk ctx worlds selection mode before after && rowsOk ctx worlds selection modes old current
  | _, _, _ => false

def allOk (ctx : Context) (worlds : List World) (selection : Selection)
    (mode : AllMode) (old current : Goals) : Bool :=
  urewriteAllProjectionOk current old current &&
    rowsOk ctx worlds selection (rowModes mode old) old current

end Silmaril.Milawa.Level11.Rewrite.Unconditional
