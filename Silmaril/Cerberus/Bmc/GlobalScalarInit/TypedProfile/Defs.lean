module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Defs
public import Silmaril.Cerberus.Codec.File.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile
open Silmaril.TaggedCodec Codec Core

abbrev Wire := Silmaril.TaggedCodec.Tree
abbrev Pure := Pexpr Codec.wireModel BaseType Sym
abbrev Decl := FunDecl Codec.wireModel BaseType Unit
abbrev Glob := Global Codec.wireModel Unit BaseType
abbrev Saved := Sym × ((BaseType × Option (Ctype × PassBy)) × Pure)
abbrev Info := Loc × Attributes × Ctype × List (Option Sym × Ctype) × Bool × Bool

inductive Profile where
  | singleton | branch
  deriving DecidableEq

def Profile.tag : Profile → String
  | .singleton => "$bmc_typed_profile"
  | .branch => "$bmc_typed_branch"

def branchTags : List String := ["$bmc_typed_branch", "BTy_boolean", "BTy_tuple", "Ctuple", "Ecase",
  "End", "Eif", "Eunseq", "LVunspecified", "Neg", "OpEq", "PEif", "PEnot", "PEop",
  "Vfalse", "Vobject", "Vtrue"]

def fields (tag : String) : Wire → Option (List Wire)
  | .tag name _ cs => if name = tag then some (List.ofFn cs) else none
  | _ => none

def position (w : Wire) : Option (String × Int × Int) := do
  let [s, line, pre, lnum, bol, cnum] ← fields "$typed_pos" w | none
  let file ← str.dec s
  let line ← int.dec line
  let _ ← str.dec pre
  let _ ← int.dec lnum
  let bol ← int.dec bol
  let cnum ← int.dec cnum
  return (file, line, cnum - bol + 1)

def validCursor (w : Wire) : Bool :=
  if let some [] := fields "$typed_no_cursor" w then true
  else if let some [p] := fields "$typed_point_cursor" w then (position p).isSome
  else if let some [l, r] := fields "$typed_region_cursor" w then (position l).isSome && (position r).isSome
  else false

def wireLocation (w : Wire) : Option Loc := do
  if let some [] := fields "$typed_loc_unknown" w then return .unknown
  else if let some [s] := fields "$typed_loc_other" w then return .other (← str.dec s)
  else if let some [p] := fields "$typed_loc_point" w then
    let (f, l, c) ← position p
    return .point f l c
  else if let some [l, r, cursor] := fields "$typed_loc_region" w then
    if !validCursor cursor then none else
      let (f, l, c) ← position l
      let (f', l', c') ← position r
      return .region f l c f' l' c'
  else none

/-- Only the tags emitted by the pinned singleton exporter, including its
ordered linkage rows and the selected converter's pure declaration. -/
def allowedTags : List String := [
  "$bmc_typed_profile", "$false", "$true", "$iv", "$list", "$none", "$some", "$str", "$tuple", "$unit",
  "Action", "Aexpr", "Ainteger", "Alabel", "Aloc", "Astd", "Astmt", "Attrs", "Avalue",
  "Auid", "Amarker", "Amarker_object_types", "Aattrs", "BTy_ctype", "BTy_loaded", "BTy_object", "BTy_unit",
  "Basic", "By_value", "CaseBase", "CaseCtor", "Civalignof", "Create", "Cspecified", "Ctype", "Cunspecified",
  "Eaction", "Ebound", "Epure", "Erun", "Esave", "Esseq", "Ewseq", "Expr", "Fun", "GlobalDef", "Identifier",
  "Int_", "Integer", "LAreturn", "LK_none", "LK_normal", "LK_tentative", "LVspecified", "Load", "NA",
  "Normal_callconv", "OTy_integer", "OTy_pointer", "OVinteger", "PEcall", "PEcase", "PEctor", "PEsym", "PEundef", "PEval",
  "Paction", "Pattern", "Pexpr", "Pos", "PrefSource", "Proc", "SD_Id", "SD_None", "SD_ObjectAddress",
  "SD_Return", "SD_FunArg", "SD_FunArgValue", "Signed", "Store", "Sym", "Symbol", "UB088_reached_end_of_function",
  "Vctype", "Vloaded", "Vunit"]

def supportedSymbol (w : Wire) : Bool :=
  match fields "Symbol" w with
  | some [d, _, _] => match Codec.digest.dec d with
    | some digest => digest.bytes.length == 0 || digest.bytes.length == 16
    | none => false
  | _ => false

/-- Projection to the port's location vocabulary. The original wire tree
remains in `Capture`, including all lexing positions and cursors. -/
def projectLocationsFor (profile : Profile) : Nat → Wire → Option Wire
  | 0, _ => none
  | fuel + 1, w@(.tag tag _ cs) =>
    if tag.startsWith "$typed_loc_" then Codec.encodeLoc <$> wireLocation w
    else if !(allowedTags.contains tag || (profile == .branch && branchTags.contains tag)) ||
        (tag == "Symbol" && !supportedSymbol w) then none
    else node tag <$> (List.ofFn cs).mapM (projectLocationsFor profile fuel)
  | _ + 1, w@(.atom _) => some w

def projectLocations := projectLocationsFor .singleton

def annotations := list Codec.annot

def pureNode (recurse : Wire → Option Pure) : Wire → Option (PexprNode Codec.wireModel BaseType Sym)
  | .tag tag _ cs => do
    match tag, List.ofFn cs with
    | "PEsym", [s] => return .sym (← Codec.sym.dec s)
    | "PEval", [v] => return .val (← Codec.value.dec v)
    | "PEctor", [c, args] => return .ctor (← Codec.ctor.dec c) (← (← fields "$list" args).mapM recurse)
    | "PEcall", [name, args] => return .call (← Codec.name.dec name) (← (← fields "$list" args).mapM recurse)
    | "PEop", [op, l, r] => return .op (← Codec.binOp.dec op) (← recurse l) (← recurse r)
    | "PEnot", [p] => return .not (← recurse p)
    | "PEif", [c, l, r] => return .if_ (← recurse c) (← recurse l) (← recurse r)
    | "PEcase", [scrutinee, branches] =>
      let branches ← (← fields "$list" branches).mapM fun w => do
        let [pat, p] ← fields "$tuple" w | none
        return (← Codec.pattern.dec pat, ← recurse p)
      return .case_ (← recurse scrutinee) branches
    | "PEundef", [l, u] => return .undef (← Codec.loc.dec l) (← Codec.undefinedBehaviour.dec u)
    | _, _ => none
  | _ => none

/-- Unlike the legacy `Codec.pexpr`, the middle slot is mandatory `BaseType`.
No type is inferred from the node or supplied by an expected shape. -/
def pureExpr : Nat → Wire → Option Pure
  | 0, _ => none
  | fuel + 1, w => do
    let [ann, bt, e] ← fields "Pexpr" w | none
    return .mk (← annotations.dec ann) (← Codec.baseType.dec bt) (← pureNode (pureExpr fuel) e)

def typedAction (recurse : Wire → Option Pure) (w : Wire) : Option (PolarizedAction Codec.wireModel Unit BaseType Sym) := do
  let [p, a] ← fields "Paction" w | none
  let [l, u, e] ← fields "Action" a | none
  let l ← Codec.loc.dec l
  let _ ← Codec.unit.dec u
  let p ← Codec.polarity.dec p
  let .tag tag _ cs := e | none
  let op ← match tag, List.ofFn cs with
    | "Create", [a, t, pref] => pure (.create (← recurse a) (← recurse t) (← Codec.prefix_.dec pref))
    | "Store", [locking, t, ptr, v, order] =>
      pure (.store (← Codec.boolean.dec locking) (← recurse t) (← recurse ptr) (← recurse v) (← Codec.memoryOrder.dec order))
    | "Load", [t, ptr, order] => pure (.load (← recurse t) (← recurse ptr) (← Codec.memoryOrder.dec order))
    | _, _ => none
  return .mk p (.mk l () op)

def saved (recurse : Wire → Option Pure) (w : Wire) : Option Saved := do
  let [s, rhs] ← fields "$tuple" w | none
  let [ty, e] ← fields "$tuple" rhs | none
  let ty ← (tuple (Codec.baseType ⊗ option (tuple (Codec.ctype ⊗ Codec.passByValueOrPointer)))).dec ty
  return (← Codec.sym.dec s, ty, ← recurse e)

def expr : Nat → Wire → Option Body
  | 0, _ => none
  | fuel + 1, w => do
    let [ann, body] ← fields "Expr" w | none
    let .tag tag _ cs := body | none
    let p := pureExpr (fuel + 1)
    let e : Core.ExprNode Codec.wireModel Unit BaseType Sym ← match tag, List.ofFn cs with
      | "Epure", [a] => pure (.pure (← p a))
      | "Ebound", [e] => pure (.bound (← expr fuel e))
      | "Esseq", [pat, l, r] => pure (.sseq (← Codec.pattern.dec pat) (← expr fuel l) (← expr fuel r))
      | "Ewseq", [pat, l, r] => pure (.wseq (← Codec.pattern.dec pat) (← expr fuel l) (← expr fuel r))
      | "Eaction", [a] => pure (.action (← typedAction p a))
      | "Eif", [c, l, r] => pure (.if_ (← p c) (← expr fuel l) (← expr fuel r))
      | "Ecase", [scrutinee, alternatives] => do
        let bs ← (← fields "$list" alternatives).mapM fun w => do
          let [pat, e] ← fields "$tuple" w | none
          return (← Codec.pattern.dec pat, ← expr fuel e)
        pure (.case_ (← p scrutinee) bs)
      | "Eunseq", [es] => pure (.unseq (← (← fields "$list" es).mapM (expr fuel)))
      | "End", [es] => pure (.nd (← (← fields "$list" es).mapM (expr fuel)))
      | "Erun", [u, s, args] => do
        let _ ← Codec.unit.dec u
        pure (.run () (← Codec.sym.dec s) (← (← fields "$list" args).mapM p))
      | "Esave", [label, args, body] => do
        let label ← (tuple (Codec.sym ⊗ Codec.baseType)).dec label
        let args ← (← fields "$list" args).mapM (saved p)
        pure (.save label args (← expr fuel body))
      | _, _ => none
    return .mk (← annotations.dec ann) e

def decodeGlobal (w : Wire) : Option (Sym × Glob) := do
  let [s, g] ← fields "$tuple" w | none
  let [ty, body] ← fields "GlobalDef" g | none
  let (bt, ct) ← (tuple (Codec.baseType ⊗ Codec.ctype)).dec ty
  return (← Codec.sym.dec s, .definition (bt, ct) (← expr 128 body))

def decodeDecl (w : Wire) : Option (Sym × Decl) := do
  let [s, d] ← fields "$tuple" w | none
  let s ← Codec.sym.dec s
  if let some [l, marker, bt, params, body] := fields "Proc" d then
    return (s, .procedure (← Codec.loc.dec l) (← (option nat).dec marker) (← Codec.baseType.dec bt)
      (← Codec.params.dec params) (← expr 128 body))
  else if let some [bt, params, body] := fields "Fun" d then
    return (s, .function (← Codec.baseType.dec bt) (← Codec.params.dec params) (← pureExpr 128 body))
  else none

def decodeInfo (w : Wire) : Option (Sym × Info) := do
  let [s, i] ← fields "$tuple" w | none
  let [l, attrs, ty, params, variadic, proto] ← fields "$tuple" i | none
  return (← Codec.sym.dec s, ← Codec.loc.dec l, ← Codec.attributes.dec attrs, ← Codec.ctype.dec ty,
    ← (list (tuple (option Codec.sym ⊗ Codec.ctype))).dec params,
    ← Codec.boolean.dec variadic, ← Codec.boolean.dec proto)

/-- Retain both actual linkage entries, checking keys before `Map.ofList`. -/
def decodeExtern := list (tuple (Codec.identifier ⊗ tuple (list Codec.sym ⊗ Codec.linkingKind)))

def linkMatches (expected : Sym) : List Sym × LinkingKind → Bool
  | ([s], .normal target) => s.key == expected.key && target.key == expected.key
  | _ => false

structure Capture where
  wire : Wire
  file : TypedFile
  converter : Sym
  reader : Sym
  global : Selected
  wrapper : BodyRead.Wrapper.Shape
  selectedGlobal : Silmaril.Cerberus.Bmc.GlobalScalarInit.select file converter = some global
  selectedReader : BodyRead.Wrapper.select file converter reader = some wrapper

structure FileProjection where
  wire : Wire
  file : TypedFile
  converter : Sym
  reader : Sym
  global : Selected
  selectedGlobal : Silmaril.Cerberus.Bmc.GlobalScalarInit.select file converter = some global

def commit := "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"

/-- Check the pinned envelope and singleton declaration and linkage keys.
The caller must still select its admitted reader, even when unreachable. -/
def decodeFile (profile : Profile) (input : String) : Option FileProjection := do
  if input.utf8ByteSize > 131072 then none else
    let raw ← Silmaril.Formats.SExpEncoding.parseTagged? input
    if Silmaril.Formats.SExpEncoding.printTagged raw ++ "\n" != input then none else
    let w ← projectLocationsFor profile 256 raw
    let [.atom "1", pin, cc, g, reader, info, converter, links] ← fields profile.tag w | none
    let some [] := fields "Normal_callconv" cc | none
    if (← str.dec pin) != commit then none else
      let (g, glob) ← decodeGlobal g
      let (r, decl) ← decodeDecl reader
      let (i, metadata) ← decodeInfo info
      let (conv, std) ← decodeDecl converter
      let [(gi, gl), (ri, rl)] ← decodeExtern.dec links | none
      if gi.key != "g" || ri.key != "read_g" || !linkMatches g gl || !linkMatches r rl then none else
      let links := [(gi, gl), (ri, rl)]
      if g.description != .objectAddress "g" || r.description != .id "read_g" ||
          conv.description != .id "conv_loaded_int" || i.key != r.key || g.key == r.key ||
          conv.key == g.key || conv.key == r.key then none else
        let f : TypedFile := ⟨none, .normal, ∅, Map.ofList [(conv, std)], ∅, [(g, glob)],
          Map.ofList [(r, decl)], Map.ofList links, Map.ofList [(i, metadata)], ∅, ∅⟩
        match sg : Silmaril.Cerberus.Bmc.GlobalScalarInit.select f conv with
        | none => none
        | some global => some ⟨raw, f, conv, r, global, sg⟩

/-- Original v1 singleton profile. The branch envelope and its additional
constructor tags are not admitted here. -/
def decode (input : String) : Option Capture := do
  let p ← decodeFile .singleton input
  match sr : BodyRead.Wrapper.select p.file p.converter p.reader with
  | none => none
  | some wrapper => some ⟨p.wire, p.file, p.converter, p.reader, p.global, wrapper, p.selectedGlobal, sr⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile
