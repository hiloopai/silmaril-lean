module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch

open Core CoreAdapter
open TypedProfile (Pure FileProjection)

/-- The selected standard conversion explicitly links to `conv_int` in its
specified case. The other case is checked, not treated as a default hole.
This does not import the `conv_int` runtime implementation. -/
def integerConverter (file : TypedFile) (conv : Sym) : Option Sym := do
  if conv.key != (⟨[]⟩, 6) then none else pure ()
  let some (.function (.loaded .integer) [(ty, .ctype), (n, .loaded .integer)]
      (.mk _ (.loaded .integer) (.case_ (.mk _ (.loaded .integer) (.sym input))
        [(.mk _ (.ctor .specified [.mk _ (.base (some z, .object .integer))]),
          .mk _ (.loaded .integer) (.ctor .specified
            [.mk _ (.object .integer) (.call (.sym ci)
              [.mk _ .ctype (.sym specTy), .mk _ (.object .integer) (.sym specZ)])])),
         (.mk _ (.ctor .unspecified [.mk _ (.base (none, .ctype))]),
          .mk _ (.loaded .integer) (.ctor .unspecified [.mk _ .ctype (.sym unspecTy)]))]))) :=
    file.stdlib.lookup conv | none
  if ([ty, n, z, conv, ci].map Sym.key).Nodup && ci.key == (⟨[]⟩, 4) && ci.description == .id "conv_int" &&
      input.key == n.key && specTy.key == ty.key && specZ.key == z.key && unspecTy.key == ty.key then
    some ci
  else none

def intTypeExpr : Pure → Bool
  | .mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed .int))))) ) => true
  | _ => false

def specifiedInt : Body → Option Int
  | .mk _ (.pure (.mk _ (.loaded .integer) (.val (.loaded (.specified (.integer z)))))) => some z
  | _ => none

def objectInt (z : Int) : Pure → Bool
  | .mk _ (.object .integer) (.val (.object (.integer v))) => z == v
  | _ => false

def loadedCtor (z : Int) : Pure → Bool
  | .mk _ (.loaded .integer) (.ctor .specified [v]) => objectInt z v
  | _ => false

def unitExpr : Body → Bool
  | .mk _ (.pure (.mk _ .unit (.val .unit))) => true
  | _ => false

def boolean (b : Bool) : Pure → Bool
  | .mk _ .boolean (.val .true) => b
  | .mk _ .boolean (.val .false) => !b
  | _ => false

def intCall (conv arg : Sym) : Pure → Bool
  | .mk _ (.object .integer) (.call (.sym f) [t, .mk _ (.object .integer) (.sym z)]) =>
    f.key == conv.key && z.key == arg.key && intTypeExpr t
  | _ => false

def loadedCall (conv arg : Sym) : Pure → Bool
  | .mk _ (.loaded .integer) (.call (.sym f) [t, .mk _ (.loaded .integer) (.sym z)]) =>
    f.key == conv.key && z.key == arg.key && intTypeExpr t
  | _ => false

/-- One exact specified equality followed by the exact unspecified fallback.
Both occurrences of this scaffold (compare literal, compare to zero) are checked. -/
def equality (ci : Sym) (e : Body) : Option (Body × Body × List Sym) := do
  let .mk _ (.wseq
      (.mk _ (.ctor .tuple [.mk _ (.base (some lhs, .loaded .integer)),
        .mk _ (.base (some rhs, .loaded .integer))]))
      (.mk _ (.unseq [l, r]))
      (.mk _ (.pure (.mk _ (.loaded .integer) (.case_
        (.mk _ (.tuple [.loaded .integer, .loaded .integer]) (.ctor .tuple
          [.mk _ (.loaded .integer) (.sym lref), .mk _ (.loaded .integer) (.sym rref)]))
        [(.mk _ (.ctor .tuple
            [.mk _ (.ctor .specified [.mk _ (.base (some xl, .object .integer))]),
             .mk _ (.ctor .specified [.mk _ (.base (some xr, .object .integer))])]),
          .mk _ (.loaded .integer) (.if_ (.mk _ .boolean (.op .eq a b)) yes no)),
         (.mk _ (.base (none, .tuple [.loaded .integer, .loaded .integer])),
          .mk _ (.loaded .integer) (.val (.loaded (.unspecified
            (.mk _ (.basic (.integer (.signed .int))))))))]))))) := e | none
  if lref.key == lhs.key && rref.key == rhs.key && intCall ci xl a && intCall ci xr b &&
      loadedCtor 1 yes && loadedCtor 0 no then some (l, r, [lhs, rhs, xl, xr]) else none

/-- Exact truth conversion: `not (eq-to-zero-result = 1)` for specified
arguments, with the original true/false nondeterminism on unspecified input. -/
def truth (input : Sym) (e : Body) : Option Sym := do
  let .mk _ (.case_ (.mk _ (.loaded .integer) (.sym inRef))
      [(.mk _ (.ctor .specified [.mk _ (.base (some b, .object .integer))]),
        .mk _ (.pure (.mk _ .boolean (.if_
          (.mk _ .boolean (.not (.mk _ .boolean (.op .eq (.mk _ (.object .integer) (.sym bref)) one))))
          yes no)))),
       (.mk _ (.ctor .unspecified [.mk _ (.base (none, .ctype))]),
        .mk _ (.nd [.mk _ (.pure f), .mk _ (.pure g)]))]) := e | none
  if input.key == inRef.key && b.key == bref.key && objectInt 1 one && boolean true yes && boolean false no &&
      boolean true f && boolean false g then some b else none

structure Arm where
  literal : Int
  pointer : Sym
  value : Sym
  action : PolarizedAction Codec.wireModel Unit BaseType Sym

/-- Check the operand and the discarded result of the assignment, including
both calls to the conversion routine and the source `neg` polarity. -/
def arm (global conv : Sym) (e : Body) : Option Arm := do
  let .mk _ (.sseq (.mk _ (.base (none, .loaded .integer))) (.mk _ (.bound bind)) tail) := e | none
  let .mk _ (.wseq
      (.mk _ (.ctor .tuple [.mk _ (.base (some p, .object .pointer)),
        .mk _ (.base (some v, .loaded .integer))]))
      (.mk _ (.unseq [.mk _ (.pure (.mk _ (.object .pointer) (.sym g))), rhs])) join) := bind | none
  let .mk _ (.wseq (.mk _ (.base (none, .unit))) (.mk _ (.action act)) (.mk _ (.pure ret))) := join | none
  let .mk .neg (.mk _ () (.store false t (.mk _ (.object .pointer) (.sym pref)) store .na)) := act | none
  let z ← specifiedInt rhs
  if g.key == global.key && p.key == pref.key && intTypeExpr t && loadedCall conv v store &&
      loadedCall conv v ret && unitExpr tail then some ⟨z, p, v, act⟩ else none

abbrev SourceRow := Path × (Preexec.Polarity × ConcreteRC11.Form)

/-- Effect-child DFS, not wire-tree indices (patterns, annotations and pure
operands do not contribute effect children). Visit every alternative. -/
def sites {bty : Type} : Nat → Path → Expr Codec.wireModel Unit bty Sym → Option (List SourceRow)
  | 0, _, _ => none
  | fuel+1, p, .mk _ e => do
    match e with
    | .action a =>
      let row ← CoreActionMetadata.classify 0 a
      return [(p, row.polarity, row.form)]
    | .pure _ | .run .. => return []
    | .bound b | .save _ _ b => sites fuel (child p 0) b
    | .if_ _ l r | .sseq _ l r | .wseq _ l r =>
      return (← sites fuel (child p 0) l) ++ (← sites fuel (child p 1) r)
    | .case_ _ bs =>
      return (← bs.zipIdx.mapM fun ((_, b), i) => sites fuel (child p i) b).flatten
    | .nd es | .unseq es =>
      return (← es.zipIdx.mapM fun (b, i) => sites fuel (child p i) b).flatten
    | _ => none

structure Reader where
  guard : BodyRead.Load
  guardPath : Path
  compare : Int
  yes : Arm
  yesPath : Path
  no : Arm
  noPath : Path
  result : BodyRead.Wrapper.Shape
  resultPath : Path
  integerConverter : Sym
  source : Body
  sites_eq : sites 128 [] source = some [(guardPath, .pos, .load .na),
    (yesPath, .neg, .store .na), (noPath, .neg, .store .na), (resultPath, .pos, .load .na)]

def linkedLoad (global : Sym) (l : BodyRead.Load) : Bool :=
  l.globalRef.key == global.key && l.binder.key == l.pointer.key

/-- The only data projection drops the checked pure/administrative spine.
The return wrapper is checked by reusing its reader parser on the existing
final sequence and saved continuation, not by executing the reconstructed body. -/
def selectSuffix (p : FileProjection) (loc : Loc) (marker : Option Nat) (ci : Sym) (full : Body) :
    Option {r : Reader // r.source = full} := do
    let .mk ann (.sseq pattern start save) := full | none
    let .mk _ (.sseq (.mk _ (.base (none, .unit))) branch ret) := start | none
    let .mk _ (.sseq (.mk _ (.base (some cond, .loaded .integer))) (.mk _ (.bound cmp)) thenTest) := branch
      | none
    let .mk _ (.sseq (.mk _ (.base (some test, .boolean))) be
        (.mk _ (.if_ (.mk _ .boolean (.sym testRef)) le re))) := thenTest | none
    let (inner, zero, bs₀) ← equality ci cmp
    let (load, operand, bs₁) ← equality ci inner
    let some 0 := specifiedInt zero | none
    let k ← specifiedInt operand
    let b ← truth cond be
    let guard ← BodyRead.loadBody loc marker load
    let left ← arm p.global.name p.converter le
    let right ← arm p.global.name p.converter re
    let (control, final) ← BodyRead.Wrapper.splitBody (.mk ann (.sseq pattern ret save))
    let final ← BodyRead.loadBody loc marker final
    let result : BodyRead.Wrapper.Shape := ⟨control, final⟩
    let boundKeys := [cond, test, b, guard.binder, left.pointer, left.value, right.pointer, right.value,
      final.binder, control.result, control.saved, control.runLabel] ++ bs₀ ++ bs₁
    if test.key == testRef.key && linkedLoad p.global.name guard && linkedLoad p.global.name final &&
        result.Links p.converter &&
        (([p.global.name, p.reader, p.converter, ci] ++ boundKeys).map Sym.key).Nodup then
      match hs : sites 128 [] full with
      | some [(gp, .pos, .load .na), (lp, .neg, .store .na), (rp, .neg, .store .na), (fp, .pos, .load .na)] =>
        some ⟨⟨guard, gp, k, left, lp, right, rp, result, fp, ci, full, hs⟩, rfl⟩
      | _ => none
    else none

def select (p : FileProjection) : Option Reader := do
  if !BodyRead.signature p.file p.reader then none else
    let ci ← integerConverter p.file p.converter
    let some (.procedure loc marker (.loaded .integer) [] full) := p.file.funs.lookup p.reader | none
    return (← selectSuffix p loc marker ci full).val

structure Capture where
  projection : FileProjection
  reader : Reader
  selected : select projection = some reader

def decode (input : String) : Option Capture := do
  let p ← TypedProfile.decodeFile .branch input
  match h : select p with
  | none => none
  | some r => some ⟨p, r, h⟩

/-- Fresh numbering is local; the real procedure paths do not change. -/
def Reader.body (r : Reader) (first : Nat) : Branch.Body :=
  ⟨⟨first, r.guardPath⟩, ⟨first+1, r.yesPath⟩, ⟨first+2, r.noPath⟩, ⟨first+3, r.resultPath⟩,
    r.compare, r.yes.literal, r.no.literal⟩

def Capture.prepare (c : Capture) (o : Observations) (first : Nat) : Option Branch.Shape := do
  let g ← project c.projection.file c.projection.converter o
  Branch.prepare g (c.reader.body first)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
