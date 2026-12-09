module

public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs
public import Silmaril.Cerberus.Bmc.SameLoc.Defs
public import Silmaril.Cerberus.Codec.Mem.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit

open Core CoreAdapter Preexec PreexecCat

abbrev Body := Expr Codec.wireModel Unit BaseType Sym
abbrev TypedFile := File Codec.wireModel BaseType Unit

/-- Annotations retained verbatim by the syntax view. -/
structure Annotations where
  outer : List Annot
  pointerPattern : List Annot
  create : List Annot
  align : List Annot
  alignExpr : List Annot
  alignType : List Annot
  createExpr : List Annot
  createType : List Annot
  valueSeq : List Annot
  valuePattern : List Annot
  bound : List Annot
  pureValue : List Annot
  literal : List Annot
  storeSeq : List Annot
  discard : List Annot
  store : List Annot
  storeExpr : List Annot
  storeType : List Annot
  address : List Annot
  convert : List Annot
  convertExpr : List Annot
  convertType : List Annot
  argument : List Annot
  pureReturn : List Annot
  returned : List Annot

structure Syntax where
  ann : Annotations
  createLoc : Loc
  storeLoc : Loc
  prefixLoc : Loc
  owner : Sym
  pointer : Sym
  value : Sym
  address : Sym
  argument : Sym
  returned : Sym
  converter : Sym
  literal : Int

def intType (ann : List Annot) : Ctype := .mk ann (.basic (.integer (.signed .int)))

def intExpr (ann ty : List Annot) : Pexpr Codec.wireModel BaseType Sym := .mk ann .ctype (.val (.ctype (intType ty)))

def Syntax.createAction (s : Syntax) : PolarizedAction Codec.wireModel Unit BaseType Sym :=
  let a := s.ann
  .mk .pos (.mk s.createLoc () (.create
    (.mk a.align (.object .integer) (.ctor .ivAlignof [intExpr a.alignExpr a.alignType]))
    (intExpr a.createExpr a.createType) (.source s.prefixLoc [s.owner])))

def Syntax.storeAction (s : Syntax) : PolarizedAction Codec.wireModel Unit BaseType Sym :=
  let a := s.ann
  let rhs := .mk a.convert (.loaded .integer) (.call (.sym s.converter)
    [intExpr a.convertExpr a.convertType, .mk a.argument (.loaded .integer) (.sym s.argument)])
  .mk .pos (.mk s.storeLoc () (.store false
    (intExpr a.storeExpr a.storeType) (.mk a.address (.object .pointer) (.sym s.address)) rhs .na))

/-- The ordinary non-CHERI writable integer global spine, retaining the
actual `conv_loaded_int` call even when the input is already a signed `int`. -/
def Syntax.body (s : Syntax) : Body :=
  let a := s.ann
  let create := .mk a.create (.action s.createAction)
  let value := .mk a.bound (.bound (.mk a.pureValue (.pure
    (.mk a.literal (.loaded .integer) (.val (.loaded (.specified (.integer s.literal))))))))
  let store := .mk a.store (.action s.storeAction)
  let ret := .mk a.pureReturn (.pure (.mk a.returned (.object .pointer) (.sym s.returned)))
  .mk a.outer (.sseq (.mk a.pointerPattern (.base (some s.pointer, .object .pointer))) create
    (.mk a.valueSeq (.sseq (.mk a.valuePattern (.base (some s.value, .loaded .integer))) value
      (.mk a.storeSeq (.sseq (.mk a.discard (.base (none, .unit))) store ret)))))

/-- Recognize the source spine without evaluating any expression. -/
def readBody : Body → Option Syntax
  | .mk outer (.sseq (.mk ptrPat (.base (some ptr, .object .pointer)))
      (.mk create (.action (.mk .pos (.mk cl () (.create
        (.mk align (.object .integer) (.ctor .ivAlignof
          [.mk ae .ctype (.val (.ctype (.mk at_ (.basic (.integer (.signed .int))))))]))
        (.mk ce .ctype (.val (.ctype (.mk ct (.basic (.integer (.signed .int)))))))
        (.source pl [owner]))))))
      (.mk vs (.sseq (.mk vp (.base (some value, .loaded .integer)))
        (.mk bd (.bound (.mk pv (.pure (.mk lit (.loaded .integer) (.val (.loaded (.specified (.integer z)))))))))
        (.mk ss (.sseq (.mk discard (.base (none, .unit)))
          (.mk store (.action (.mk .pos (.mk sl () (.store false
            (.mk se .ctype (.val (.ctype (.mk st (.basic (.integer (.signed .int)))))))
            (.mk addr (.object .pointer) (.sym address))
            (.mk conv (.loaded .integer) (.call (.sym fn)
              [.mk fe .ctype (.val (.ctype (.mk ft (.basic (.integer (.signed .int)))))),
                .mk arg (.loaded .integer) (.sym argument)])) .na)))))
          (.mk ret (.pure (.mk re (.object .pointer) (.sym returned))))))))) =>
    some ⟨⟨outer, ptrPat, create, align, ae, at_, ce, ct, vs, vp, bd, pv, lit, ss, discard,
      store, se, st, addr, conv, fe, ft, arg, ret, re⟩,
      cl, sl, pl, owner, ptr, value, address, argument, returned, fn, z⟩
  | _ => none

structure Selected where
  name : Sym
  declared : List Annot
  shape : Syntax

/-- The supplied resolved standard-function symbol must exist at the checked
signature. Its name and signature alone do not certify its implementation. -/
def runtimeSignature (file : TypedFile) (conversion : Sym) : Bool :=
  match file.stdlib.lookup conversion with
  | some (.function (.loaded .integer) [(_, .ctype), (_, .loaded .integer)] _) => true
  | _ => false

def valid (s : Selected) (conversion : Sym) : Bool :=
  let v := s.shape
  decide (v.owner.key = s.name.key ∧ v.prefixLoc = v.createLoc ∧
    v.pointer.key ≠ v.value.key ∧ v.pointer.key ≠ s.name.key ∧ v.value.key ≠ s.name.key ∧
    v.address.key = v.pointer.key ∧ v.returned.key = v.pointer.key ∧ v.argument.key = v.value.key ∧
    v.converter.key = conversion.key ∧ conversion.description = .id "conv_loaded_int") &&
    !v.ann.create.any (fun a => match a with | .cerb (.withAddress _) => true | _ => false)

def Selected.declaration (s : Selected) : Sym × Global Codec.wireModel Unit BaseType :=
  (s.name, .definition (.object .pointer, intType s.declared) s.shape.body)

def Matches (file : TypedFile) (conversion : Sym) (s : Selected) : Prop :=
  file.globs = [s.declaration] ∧ valid s conversion = true ∧ runtimeSignature file conversion = true

/-- Exactly one definition, not a declaration, and no other global entries. -/
def select (file : TypedFile) (conversion : Sym) : Option Selected := do
  let [(g, .definition (.object .pointer, .mk ann (.basic (.integer (.signed .int)))) e)] := file.globs | none
  let syn ← readBody e
  let s : Selected := ⟨g, ann, syn⟩
  if valid s conversion && runtimeSignature file conversion then some s else none

/-- Evaluated BMC inputs: IDs from the two action sites, the common allocation
identity and base, target layout/range, and the observed conversion result.
`none` is an unspecified result, not a fabricated integer. -/
structure Observations where
  createId : ActionId
  storeId : ActionId
  allocation : Nat
  base : SameLoc.Address
  bytes : Nat
  alignment : Nat
  lo : Int
  hi : Int
  converted : Option Int

def Observations.Accepted (o : Observations) (s : Selected) : Prop :=
  o.createId ≠ o.storeId ∧ 0 < o.bytes ∧ 0 < o.alignment ∧
    o.lo ≤ s.shape.literal ∧ s.shape.literal ≤ o.hi ∧ o.converted = some s.shape.literal

instance (o : Observations) (s : Selected) : Decidable (o.Accepted s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

structure Projected where
  sourceDecl : Selected
  observed : Observations
  checked : observed.Accepted sourceDecl

def project (file : TypedFile) (conversion : Sym) (o : Observations) : Option Projected := do
  let s ← select file conversion
  if h : o.Accepted s then some ⟨s, o, h⟩ else none

inductive Stage where
  | create
  | store
  deriving DecidableEq, Repr

/-- Paths relative to the initializer expression, not invented body IDs. -/
def Stage.path : Stage → Path
  | .create => [0]
  | .store => [1, 1, 0]

def Projected.aid (g : Projected) : Stage → ActionId
  | .create => g.observed.createId
  | .store => g.observed.storeId

def Projected.entry (g : Projected) (s : Stage) : CoreActionMetadata.Entry := ⟨g.aid s, .pos, .store .na⟩

/-- `I` and generic visibility use the thread tag, not the payload. -/
def Projected.event (g : Projected) (thread : Preexec.ThreadId) (s : Stage) : ConcreteRC11.Event :=
  ⟨(match s with | .create => .initial | .store => .ordinary thread), (g.entry s).form⟩

def Projected.action {σ : Type} (g : Projected) (s : Stage) : Preexec.Action σ :=
  ⟨(g.entry s).id, (g.entry s).polarity, fun _ => true, reprStr (g.entry s).form⟩

/-- `ICreate` emits an unspecified store on `initial_tid`. The explicit
`IStore` uses the same full pointer but carries the evaluated specified value. -/
def Projected.payload (g : Projected) : Stage → Option Int
  | .create => none
  | .store => g.observed.converted

def Projected.pointer (g : Projected) : Nat × SameLoc.Address := (g.observed.allocation, g.observed.base)

def Projected.span (g : Projected) : SameLoc.Span :=
  ⟨g.observed.base, ⟨g.observed.base.index + (g.observed.bytes : Int) - 1⟩⟩

/-- `cartesian_product` in the pin uses nested left folds with cons.
In particular its order is not the ordinary forward flatMap. -/
def cartesian (xs ys : List ActionId) : Edges :=
  xs.foldl (fun out x => ys.foldl (fun out y => (x, y) :: out) out) []

structure Fragment (σ : Type) where
  actions : List (Preexec.Action σ)
  order : Edges

def Fragment.seq {σ : Type} (l r : Fragment σ) : Fragment σ :=
  ⟨l.actions ++ r.actions, cartesian (l.actions.map Preexec.Action.id) (r.actions.map Preexec.Action.id) ++ l.order ++ r.order⟩

/-- Small projection of `do_actions_e`/`do_po_e` after `z3_action`: pure and
bound-pure are empty; create and store each emit one action; each `Esseq`
concatenates actions and emits its strong Cartesian order before child order.
Both sequence-left actions here already have positive polarity. -/
def Projected.walk {σ : Type} (g : Projected) : Fragment σ :=
  Fragment.seq ⟨[g.action .create], []⟩ (Fragment.seq ⟨[], []⟩ (Fragment.seq ⟨[g.action .store], []⟩ ⟨[], []⟩))

/-- `do_file`'s global portion precedes the supplied procedure tail. The tail
is the already collected `fn_actions`, `fn_po` and `fn_deps`, not Core code.
The caller must supply fresh IDs and a non-initial global-walk thread. -/
def Projected.source {σ : Type} (g : Projected) (thread : Preexec.ThreadId) (tail : SourceInput σ) : SourceInput σ :=
  let pre : Fragment σ := g.walk
  { tail with
    actions := pre.actions ++ tail.actions
    threadOf := fun id => if id = g.aid .create then tail.initialThread else if id = g.aid .store then thread else tail.threadOf id
    order := cartesian (pre.actions.map Preexec.Action.id) (tail.actions.map Preexec.Action.id) ++ pre.order ++ tail.order }

def Projected.fresh {σ : Type} (g : Projected) (tail : SourceInput σ) : Prop :=
  ∀ a ∈ tail.actions, a.id ≠ g.aid .create ∧ a.id ≠ g.aid .store

end Silmaril.Cerberus.Bmc.GlobalScalarInit
