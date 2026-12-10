module

public import Silmaril.Logic.Lem.Library.Adapter.Source
public import Silmaril.Logic.Lem.Library.Lists.Sites
public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # The two pinned exhaustive families backed by existing values -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Patterns
open Core Elaboration

def publication : Publication := {metadata := ["pattern_match family"]}

/-- An exhaustive flag alone never authorizes a view. -/
def family (owner : Key) : Surface.DeclNode → Bool
  | .directive (.patternMatch .all true id [] [e, c] (some elim)) =>
    owner == ["String"] && components id == ["string"] && components e == ["empty_string"] &&
      components c == ["cons_string"] && components elim == ["string_case"]
  | .directive (.patternMatch .all true id [.ty a] [e, c] none) =>
    owner == ["Transform"] && components id == ["maybe"] && a.val == "a" &&
      components e == ["None"] && components c == ["Some"]
  | _ => false

def names (b : Surface.Binding Surface.Expr) : List String :=
  (Directives.Linker.paramsOf b).filterMap fun p => (simple p).map (·.1.val)

def ident (e : Surface.Expr) (x : String) : Bool :=
  match e.val with | .ident p => components p == [x] | _ => false

def constructorBody (x : String) : Surface.DeclNode → Bool
  | .value (.inline .all b) =>
    match x, names b, b.body.val with
    | "empty_string", [], .lit (.str "" "") => true
    | "cons_string", ["c", "s"], .app f ⟨_, .paren ⟨_, .cons c ⟨_, .app g s⟩⟩⟩ =>
      ident f "toString" && ident c "c" && ident g "toCharList" && ident s "s"
    | _, _, _ => false
  | .value (.transform .all b) =>
    (names b).isEmpty && ((x == "None" && ident b.body "Nothing") || (x == "Some" && ident b.body "Just"))
  | _ => false

def byteImports (ns : Namespace) : Bool :=
  [Scalar.External.toString.key, Scalar.External.toCharList.key, Recursion.Spine.Cons.key].all fun k =>
    ns.values.lookup (k.getLastD "") == some k && (Directives.Linker.annotations ns k).any (· matches .spec ..)

/-- Check free references at the definition, before any later opening
can change the meaning of a name. Leave the binding to Directives. -/
def importsOK (s : Scope) (d : Surface.DeclNode) : Bool :=
  match d with
  | .value (.inline .all b) | .value (.transform .all b) =>
    match (bindingRhs b).map (fun p => s.key p.1.val) with
    | some ["String", "cons_string"] => !constructorBody "cons_string" d || byteImports s.visible
    | some ["Transform", "None"] => !constructorBody "None" d ||
        s.visible.constructorAt ["Nothing"] == some ["Maybe", "Nothing"]
    | some ["Transform", "Some"] => !constructorBody "Some" d ||
        s.visible.constructorAt ["Just"] == some ["Maybe", "Just"]
    | _ => true
  | _ => true

def live (w : Frame) (s : Scope) (x : String) (scheme : Scheme) : Bool :=
  letI := Library.Adapter.sameScheme
  s.visible.values.lookup x == some (s.key x) &&
    (w.lookup (s.key x)).map Sigma.fst == some scheme && (w.bodyAt (s.key x)).isSome

def constructorSite (w : Frame) (s : Scope) (x : String) (scheme : Scheme) : Bool :=
  live w s x scheme && (s.exports.symbols.sources.lookup (s.key x)).any (constructorBody x)

def checked (w : Frame) (s : Scope) : Bool :=
  match s.path with
  | ["String"] =>
    s.visible.typeAt ["string"] == some (Scalar.head [] "string") &&
    s.visible.typeAt ["char"] == some (Scalar.head [] "char") && byteImports s.visible &&
    [Scalar.External.toString, .toCharList].all (fun e =>
      live w s (e.key.getLastD "") e.scheme && (s.exports.symbols.sources.lookup e.key).any (· matches .spec ..)) &&
    constructorSite w s "empty_string" ⟨0, Scalar.string⟩ &&
    constructorSite w s "cons_string" ⟨0, .arr Scalar.char (.arr Scalar.string Scalar.string)⟩ &&
    (Lists.site? .hol ["String", "string_case"]).any (fun e => live w s "string_case" e.scheme)
  | ["Transform"] =>
    let a : Ty 1 := .param 0
    let m := Indreln.Source.Adapter.maybeTy a
    s.visible.typeAt ["maybe"] == some Indreln.Source.Adapter.maybeHead &&
    s.visible.constructorAt ["Nothing"] == some ["Maybe", "Nothing"] &&
    s.visible.constructorAt ["Just"] == some ["Maybe", "Just"] &&
    constructorSite w s "None" ⟨1, m⟩ && constructorSite w s "Some" ⟨1, a.arr m⟩
  | _ => false

/-- Resolve the actual constructor at the use site, then require the
declaration in scope, also through a qualified import or re-export. -/
def registered? (ns : Namespace) (id : Surface.Path) : Option Key := do
  let k := (← (ns.resolve id.root.span (components id)).toOption).val
  guard (k.dropLast == ["String"] || k.dropLast == ["Transform"])
  guard ((Directives.Linker.sources ns id (k.dropLast ++ ["pattern_match family"])).any (family k.dropLast))
  return k

end Silmaril.Logic.Lem.Library.Strings.Patterns
