module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
open Core Core.Dynamics

structure Annotations where
  procedureSeq : List Annot := []
  procedureDiscard : List Annot := []
  epilogueSeq : List Annot := []
  epilogueDiscard : List Annot := []
  resultSeq : List Annot := []
  resultPattern : List Annot := []
  bound : List Annot := []
  transfer : List Annot := []
  call : List Annot := []
  destination : List Annot := []
  destinationType : List Annot := []
  argument : List Annot := []
  epilogue : List Annot := []
  unitValue : List Annot := []
  save : List Annot := []
  savedType : List Annot := []
  fallback : List Annot := []
  savedBody : List Annot := []
  savedValue : List Annot := []

/-- All outer syntax data, including both occurrences of each linked key.
Recognition never substitutes one occurrence's metadata for another's. -/
structure Control where
  ann : Annotations
  result : Sym
  argument : Sym
  converter : Sym
  runLabel : Sym
  saveLabel : Sym
  saved : Sym
  returned : Sym
  fallbackLoc : Loc

def discard (ann : List Annot) : Pattern Sym := .mk ann (.base (none, .unit))

def Control.resultPattern (c : Control) : Pattern Sym := .mk c.ann.resultPattern (.base (some c.result, .loaded .integer))

def Control.conversion {b : Type} (c : Control) (ctypeTy intValueTy : b) : Pexpr Codec.wireModel b Sym :=
  .mk c.ann.call intValueTy (.call (.sym c.converter)
    [.mk c.ann.destination ctypeTy (.val (.ctype (intType c.ann.destinationType))),
     .mk c.ann.argument intValueTy (.sym c.argument)])

def Control.transfer {b : Type} (c : Control) (ctypeTy intValueTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk c.ann.transfer (.run () c.runLabel [c.conversion ctypeTy intValueTy])

def Control.epilogue {b : Type} (c : Control) (unitTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk c.ann.epilogue (.pure (.mk c.ann.unitValue unitTy (.val .unit)))

def Control.savedBody {b : Type} (c : Control) (intValueTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk c.ann.savedBody (.pure (.mk c.ann.savedValue intValueTy (.sym c.returned)))

def Control.save {b : Type} (c : Control) (intValueTy : b) : Expr Codec.wireModel Unit b Sym :=
  .mk c.ann.save (.save (c.saveLabel, .loaded .integer)
    [(c.saved, ((.loaded .integer, some (intType c.ann.savedType, .value)),
      .mk c.ann.fallback intValueTy (.undef c.fallbackLoc .UB088_reached_end_of_function)))]
    (c.savedBody intValueTy))

/-- Shared constructor for the typed fixture and its Dynamics instance. The
latter changes pure-expression type payloads only; this is not an erasure pass. -/
def Control.body {b : Type} (c : Control) (inner : Expr Codec.wireModel Unit b Sym)
    (ctypeTy intValueTy unitTy : b) : Expr Codec.wireModel Unit b Sym :=
  let a := c.ann
  let bind := Expr.mk a.resultSeq (.sseq c.resultPattern (.mk a.bound (.bound inner)) (c.transfer ctypeTy intValueTy))
  .mk a.procedureSeq (.sseq (discard a.procedureDiscard)
    (.mk a.epilogueSeq (.sseq (discard a.epilogueDiscard) bind (c.epilogue unitTy))) (c.save intValueTy))

def Control.typedBody (c : Control) (inner : Body) : Body := c.body inner .ctype (.loaded .integer) .unit

/-- Exact constructor parser, before checking the lexical and control links.
No branch, fallback, argument or tail is ignored, even if unreachable. -/
def splitBody : Body → Option (Control × Body)
  | .mk procedureSeq (.sseq (.mk procedureDiscard (.base (none, .unit)))
      (.mk epilogueSeq (.sseq (.mk epilogueDiscard (.base (none, .unit)))
        (.mk resultSeq (.sseq (.mk resultPattern (.base (some result, .loaded .integer)))
          (.mk bound (.bound inner))
          (.mk transfer (.run () runLabel
            [.mk call (.loaded .integer) (.call (.sym converter)
              [.mk destination .ctype (.val (.ctype (.mk destinationType (.basic (.integer (.signed .int)))))),
               .mk argument (.loaded .integer) (.sym arg)])]))))
        (.mk epilogue (.pure (.mk unitValue .unit (.val .unit))))))
      (.mk save (.save (saveLabel, .loaded .integer)
        [(saved, ((.loaded .integer, some (.mk savedType (.basic (.integer (.signed .int))), .value)),
          .mk fallback (.loaded .integer) (.undef fallbackLoc .UB088_reached_end_of_function)))]
        (.mk savedBody (.pure (.mk savedValue (.loaded .integer) (.sym returned))))))) =>
    some (⟨⟨procedureSeq, procedureDiscard, epilogueSeq, epilogueDiscard, resultSeq, resultPattern,
      bound, transfer, call, destination, destinationType, argument, epilogue, unitValue,
      save, savedType, fallback, savedBody, savedValue⟩,
      result, arg, converter, runLabel, saveLabel, saved, returned, fallbackLoc⟩, inner)
  | _ => none

structure Shape where
  control : Control
  load : Load

def Shape.body (s : Shape) : Body := s.control.typedBody s.load.body

def Shape.declaration (s : Shape) : FunDecl Codec.wireModel BaseType Unit :=
  .procedure s.load.procedureLoc s.load.marker (.loaded .integer) [] s.body

/-- These are links by `Sym.key`, not equalities of display names or locations. -/
def Shape.Links (s : Shape) (converter : Sym) : Prop :=
  s.control.result.key = s.control.argument.key ∧
  s.control.runLabel.key = s.control.saveLabel.key ∧
  s.control.saved.key = s.control.returned.key ∧
  s.control.converter.key = converter.key ∧
  s.load.binder.key = s.load.pointer.key ∧ s.load.binder.key ≠ s.load.globalRef.key ∧
  s.control.result.key ≠ s.load.binder.key ∧ s.control.result.key ≠ s.load.globalRef.key ∧
  s.control.saved.key ≠ s.control.result.key ∧ s.control.saved.key ≠ s.load.globalRef.key

instance (s : Shape) (converter : Sym) : Decidable (s.Links converter) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def Matches (file : TypedFile) (converter fn : Sym) (s : Shape) : Prop :=
  file.callingConvention = .normal ∧ signature file fn = true ∧
    (file.stdlib.lookup fn).isNone = true ∧ file.funs.lookup fn = some s.declaration ∧ s.Links converter

/-- Selection checks the same zero-argument signed-int profile as the legacy
entry, but reads the inner load at its *wrapped* source path. -/
def select (file : TypedFile) (converter fn : Sym) : Option Shape := do
  if !(file.callingConvention == .normal && signature file fn && (file.stdlib.lookup fn).isNone) then none else
    let some (.procedure loc marker (.loaded .integer) [] body) := file.funs.lookup fn | none
    let (control, inner) ← splitBody body
    let load ← loadBody loc marker inner
    let s : Shape := ⟨control, load⟩
    if s.Links converter then some s else none

/-- Sole legacy projection for passing the checked inner body to the existing
bounded emitter. This is not an operational equivalence or an upstream file. -/
def Shape.innerFile (s : Shape) (file : TypedFile) (fn : Sym) : TypedFile :=
  { file with funs := file.funs.insert fn s.load.declaration }

/-- The exact wrapper and actual-file selection are retained next to the
unchanged inner SMT input (not stored in its script or model schema). -/
structure Prepared (file : TypedFile) (converter fn : Sym) (o : Observations) (ambient : Env) where
  shape : Shape
  selected : select file converter fn = some shape
  inner : BodyRead.Prepared (shape.innerFile file fn) converter fn o ambient

def prepare (file : TypedFile) (converter fn : Sym) (o : Observations) (id : Bmc.Preexec.ActionId)
    (ambient : Env) : Option (Prepared file converter fn o ambient) :=
  match hs : select file converter fn with
  | none => none
  | some s => (BodyRead.prepare (s.innerFile file fn) converter fn o id ambient).map (⟨s, hs, ·⟩)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
