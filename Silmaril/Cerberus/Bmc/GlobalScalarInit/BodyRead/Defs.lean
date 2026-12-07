module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead

open Core Core.Dynamics Preexec InitializedPointers

/-- One typed non-atomic load after the pure lvalue is bound by a weak sequence. -/
structure Load where
  procedureLoc : Loc
  marker : Option Nat
  bodyAnn : List Annot
  patternAnn : List Annot
  pureAnn : List Annot
  globalAnn : List Annot
  loadAnn : List Annot
  globalRef : Sym
  binder : Sym
  actionLoc : Loc
  ctypeAnn : List Annot
  objectAnn : List Annot
  pointerAnn : List Annot
  pointer : Sym
  deriving DecidableEq

def Load.action (l : Load) : PolarizedAction Codec.wireModel Unit BaseType Sym :=
  .mk .pos (.mk l.actionLoc () (.load (intExpr l.ctypeAnn l.objectAnn)
    (.mk l.pointerAnn (.object .pointer) (.sym l.pointer)) .na))

def Load.pattern (l : Load) : Pattern Sym := .mk l.patternAnn (.base (some l.binder, .object .pointer))

def Load.body (l : Load) : Body := .mk l.bodyAnn (.wseq l.pattern
  (.mk l.pureAnn (.pure (.mk l.globalAnn (.object .pointer) (.sym l.globalRef))))
  (.mk l.loadAnn (.action l.action)))

def Load.declaration (l : Load) : FunDecl Codec.wireModel BaseType Unit :=
  .procedure l.procedureLoc l.marker (.loaded .integer) [] l.body

def Load.entry (_ : Load) (id : ActionId) : CoreActionMetadata.Entry := ⟨id, .pos, .load .na⟩

def Load.event (l : Load) (thread : Nat) : ConcreteRC11.Event := ⟨.ordinary thread, (l.entry 0).form⟩

/-- The empty lists in `funs` and `funInfo` are both required. The prototype
bit and other return metadata are retained in the file, not interpreted. -/
def signature (file : TypedFile) (fn : Sym) : Bool :=
  match file.funInfo.lookup fn with
  | some (_, _, .mk _ (.basic (.integer (.signed .int))), [], false, _) => true
  | _ => false

def Matches (file : TypedFile) (fn : Sym) (l : Load) : Prop :=
  file.callingConvention = .normal ∧ signature file fn = true ∧ file.funs.lookup fn = some l.declaration

/-- Shared exact parser for the inner weak pointer-binding/load expression. -/
def loadBody (loc : Loc) (marker : Option Nat) : Body → Option Load
  | .mk ann (.wseq (.mk pat (.base (some b, .object .pointer)))
      (.mk pureAnn (.pure (.mk ga (.object .pointer) (.sym g))))
      (.mk la (.action (.mk .pos (.mk al () (.load
        (.mk ca .ctype (.val (.ctype (.mk ta (.basic (.integer (.signed .int)))))))
        (.mk pa (.object .pointer) (.sym ptr)) .na)))))) =>
    some ⟨loc, marker, ann, pat, pureAnn, ga, la, g, b, al, ca, ta, pa, ptr⟩
  | _ => none

def select (file : TypedFile) (fn : Sym) : Option Load :=
  if file.callingConvention == .normal && signature file fn then
    match file.funs.lookup fn with
    | some (.procedure loc marker (.loaded .integer) [] body) => loadBody loc marker body
    | _ => none
  else none

/-- Interpret the evaluated allocation and base as a runtime constructor. -/
def fields (g : Projected) : ObjectFields := ⟨(g.pointer.1 : Int), g.pointer.2⟩

def value (g : Projected) : Val := .object (.pointer (.allocated (fields g).provenance (fields g).address.index))

def pointerPattern (g : Projected) : Pattern Sym :=
  .mk g.sourceDecl.shape.ann.pointerPattern (.base (some g.sourceDecl.shape.pointer, .object .pointer))

def literalPattern (g : Projected) : Pattern Sym :=
  .mk g.sourceDecl.shape.ann.valuePattern (.base (some g.sourceDecl.shape.value, .loaded .integer))

/-- Type-erased symbol of the actual pure tail of the global initializer. -/
def returned (g : Projected) : PE := .mk g.sourceDecl.shape.ann.returned () (.sym g.sourceDecl.shape.returned)

/-- Install the binding for the file's global symbol, not its private create
binder. This is the evaluated equality at `bind_globs`, not Core execution. -/
def entryEnv (g : Projected) (ambient : Env) : Env := extendEnv [(g.sourceDecl.name, value g)] ambient

def Load.Keys (g : Projected) (l : Load) : Prop :=
  l.globalRef.key = g.sourceDecl.name.key ∧ l.pointer.key = l.binder.key ∧ l.binder.key ≠ g.sourceDecl.name.key

instance (g : Projected) (l : Load) : Decidable (l.Keys g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The pure lvalue must use the global key, and the load must use its fresh
weak-sequence binder. The incoming constructor must agree including provenance. -/
def readPointer (g : Projected) (l : Load) (env : Env) : Option ObjectFields :=
  if l.Keys g then
    match resolve (InitializedPointerEnv.snapshot env) (.load l.globalRef) with
    | some (.memory f) => if f = fields g then some f else none
    | _ => none
  else none

def target (g : Projected) : TargetInt := ⟨g.observed.bytes, g.checked.2.1, g.observed.lo, g.observed.hi,
  Int.le_trans g.checked.2.2.2.1 g.checked.2.2.2.2.1⟩

structure Prepared (file : TypedFile) (conversion fn : Sym) (o : Observations) (ambient : Env) where
  global : Projected
  load : Load
  id : ActionId
  globalChecked : project file conversion o = some global
  selected : select file fn = some load
  fresh : id ≠ global.aid .create ∧ id ≠ global.aid .store
  resolved : ObjectFields
  checked : readPointer global load (entryEnv global ambient) = some resolved

/-- The only body action is the checked actual load; IDs are observations of
the projected walk, with cross-prefix collisions rejected. -/
def prepare (file : TypedFile) (conversion fn : Sym) (o : Observations) (readId : ActionId) (ambient : Env) :
    Option (Prepared file conversion fn o ambient) :=
  match hg : project file conversion o with
  | none => none
  | some g =>
    match hl : select file fn with
    | none => none
    | some l =>
      if hd : readId ≠ g.aid .create ∧ readId ≠ g.aid .store then
        match hp : readPointer g l (entryEnv g ambient) with
        | none => none
        | some f => some ⟨g, l, readId, hg, hl, hd, f, hp⟩
      else none

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

def Prepared.bodyAction (p : Prepared file conversion fn o ambient) : Preexec.Action Unit :=
  let e := p.load.entry p.id
  ⟨e.id, e.polarity, fun _ => true, e.leaf.label⟩

/-- Map the observed single ordinary thread to a positive tag; zero is the
internal encoding of the initial thread, not the upstream numerical ID. -/
def Prepared.tail (p : Prepared file conversion fn o ambient) (thread : Nat) : SourceInput Unit :=
  ⟨[p.bodyAction], 0, fun _ => thread + 1, fun _ => none, [], ⟨[], [], []⟩⟩

def Prepared.preexec (p : Prepared file conversion fn o ambient) (thread : Nat) : Preexecution Unit :=
  (p.global.source (thread + 1) (p.tail thread)).build

def Prepared.span (p : Prepared file conversion fn o ambient) : SameLoc.Span :=
  (Cell.memory p.resolved).addressSpan (target p.global) p.global.span

def Prepared.site (p : Prepared file conversion fn o ambient) : Option ScalarRfSmt.Site :=
  (Cell.memory p.resolved).site (target p.global)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead
