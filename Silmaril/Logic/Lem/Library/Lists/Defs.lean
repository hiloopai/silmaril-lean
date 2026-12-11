module

public import Silmaril.Logic.Lem.Library.Lists.Sites
public import Silmaril.Logic.Lem.Library.Strings.Pattern.Sites
public import Silmaril.Logic.Lem.Library.Transform.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Keep checked list printer obligations on the existing definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists
open Elaboration

def imports (t : Surface.Target) (k : Key) : List (List String) :=
  match t, k with
  | .hol, ["List"] => [["lemTheory", "listTheory", "rich_listTheory", "sortingTheory"]]
  | .isabelle, ["List"] => [["$LIB_DIR/Lem"]]
  | .hol, ["String_extra"] => [["stringLib"], ["ASCIInumbersTheory"]]
  | .hol, ["Show"] => [["lemTheory"]]
  | .hol, ["Sorting"] => [["sortingTheory", "permLib"]]
  | .isabelle, ["Sorting"] => [["HOL-Combinatorics.List_Permutation"], ["$LIB_DIR/Lem"]]
  | _, _ => []

def localName (e : Surface.Expr) (name : String) : Bool :=
  match e.val with
  | .ident id => components id == [name]
  | _ => false

/-- Consume application arguments from the outside in. -/
def applied (head : String) : List String → Surface.Expr → Bool
  | [], ⟨_, .backend token⟩ => token == head
  | x :: xs, ⟨_, .app f a⟩ => localName a x && applied head xs f
  | _, _ => false

def listSet : Surface.Expr → Bool
  | ⟨_, .paren e⟩ => applied "set" ["l"] e
  | _ => false

def Printer.accepts (p : Printer) (names : List String) (rhs : Surface.TermRep) : Bool :=
  match p, names, rhs with
  | .token h, [], .replacement e => applied h [] e
  | .op h, [], .operator .default text => h == text
  | .call xs h args, ys, .replacement e => xs == ys && applied h args.reverse e
  | .zipPair, ["l1", "l2"], .replacement ⟨_, .app f ⟨_, .tuple [x, y]⟩⟩ =>
    applied "ZIP" [] f && localName x "l1" && localName y "l2"
  | .subPair, ["l", "n"], .replacement ⟨_, .app f ⟨_, .tuple [x, y]⟩⟩ =>
    applied "SUB" [] f && localName x "l" && localName y "n"
  | .member, ["e", "l"], .replacement ⟨_, .app f s⟩ =>
    applied "Set.member" ["e"] f && listSet s
  | .quantify u, ["P", "l"],
      .replacement ⟨_, .paren ⟨_, .quant v [.set ⟨_, .app id []⟩ s] ⟨_, .app f x⟩⟩⟩ =>
    u == v && components id == ["x"] && listSet s && localName f "P" && localName x "x"
  | _, _, _ => false

/-- Separate metadata keeps the ordinary symbol and any checked inline
expansion. A printer never becomes an instruction to unfold a body. -/
def publication (k : Key) : Publication := {metadata := ["target_rep " ++ k.getLastD ""]}

def importPub (names : List String) : Publication :=
  {metadata := ["backend imports " ++ String.intercalate " " names]}

def free (s : Scope) (p : Publication) : Bool :=
  p.metadata.all fun name => (s.exports.symbols.sources.lookup (s.key name)).isNone

def matchesSite (t : Surface.Target) (s : Scope) (id : Surface.Path) (xs : List Surface.Name)
    (rhs : Surface.TermRep) (k : Key) (e : Site) : Bool :=
  k.dropLast == s.path && components id == [sourceName k] &&
    !Directives.Linker.locked t s.visible id k &&
    Directives.Linker.formalsOK s.visible (xs.map Directives.variablePattern) &&
    (!(e.printer matches .quantify _) || (s.visible.constructorAt ["x"]).isNone) &&
    e.printer.accepts (xs.map (·.val)) rhs

def typePublication (name : String) : Publication := {metadata := ["target_rep type " ++ name]}

inductive Records (t : Surface.Target) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Prop where
  | imports {ts ns} : selected t ts → ns ∈ imports t s.path →
      Records t w s (.backendModules .openImport ts ns) (importPub ns)
  | missing {x ty sig} : Transform.unavailable? t (s.key x.val) = some sig.scheme →
      SpecifiesIn s.visible ty sig → w.lookup (s.key x.val) = none →
      Records t w s (.spec x none ty) (Unavailable.specPub x.val none sig)
  | patterns {ts ex id ps cs elim} : (t == .hol || t == .isabelle) →
      Strings.Patterns.family s.path (.directive (.patternMatch ts ex id ps cs elim)) →
      Strings.Patterns.checked w s →
      Records t w s (.directive (.patternMatch ts ex id ps cs elim)) Strings.Patterns.publication
  | stringType {dst x span} : (t == dst) → (t == .hol || t == .isabelle) →
      s.path = ["String"] → x.val ∈ ["char", "string"] →
      TypeIn s.visible [] (.app ⟨x, []⟩ []) (Scalar.atom [] x.val) →
      Records t w s (.directive (.typeRep dst ⟨x, []⟩ [] ⟨span, .backend x.val []⟩)) (typePublication x.val)
  | rep {dst id xs rhs k e} : (t == dst) → s.visible.Resolves (components id) k →
      site? t k = some e → matchesSite t s id xs rhs k e →
      (w.lookup k).map Sigma.fst = some e.scheme →
      Records t w s (.directive (.termRep dst .function id xs rhs)) (publication k)

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := free s p ∧ Records t w s d.val p ∧ v = w

def plan (t : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) := do
  guard (active t d.val)
  unless Strings.Patterns.importsOK s d.val do
    return reject d.span "shadowed constructor dependency"
  match d.val with
  | .backendModules .openImport _ ns =>
    guard ((imports t s.path).contains ns)
    return .ok (importPub ns)
  | .spec x none _ =>
    guard (Transform.unavailable? t (s.key x.val)).isSome
    return (← Unavailable.propose t s false d.val).map Subtype.val
  | .directive (.patternMatch ..) =>
    guard (Strings.Patterns.family s.path d.val)
    return .ok Strings.Patterns.publication
  | .directive (.typeRep _ ⟨x, []⟩ [] ⟨_, .backend _ []⟩) =>
    guard (s.path == ["String"] && ["char", "string"].contains x.val)
    return .ok (typePublication x.val)
  | .directive (.termRep _ .function id xs rhs) =>
    let k ← (s.visible.resolve d.span (components id)).toOption
    let e ← site? t k.val
    if matchesSite t s id xs rhs k.val e then return .ok (publication k.val)
    else return reject d.span "unexpected list representation"
  | _ => none

def check (t : Surface.Target) (w : Frame) (s : Scope) (p : Publication) :
    (d : Surface.Decl) → Check (PLift (Records t w s d.val p))
  | ⟨l, .backendModules .openImport ts ns⟩ =>
    if h : selected t ts = true ∧ ns ∈ imports t s.path ∧ p = importPub ns then
      .ok ⟨h.2.2.symm ▸ .imports h.1 h.2.1⟩
    else reject l "unexpected list theory import"
  | ⟨l, .spec x none ty⟩ => do
    let ⟨sig, typed⟩ ← signatureIn s.visible (4 * ty.body.span.stop.offset + 1) ty
    match fresh : w.lookup (s.key x.val) with
    | none =>
      if h : Transform.unavailable? t (s.key x.val) = some sig.scheme ∧
          p = Unavailable.specPub x.val none sig then
        return ⟨h.2.symm ▸ .missing h.1 typed fresh⟩
      else reject l "incorrect unavailable Transform specification"
    | some _ => reject l "live Transform specification"
  | ⟨l, .directive (.patternMatch ts ex id ps cs elim)⟩ =>
    if h : (t == .hol || t == .isabelle) = true ∧
        Strings.Patterns.family s.path (.directive (.patternMatch ts ex id ps cs elim)) = true ∧
        Strings.Patterns.checked w s = true ∧ p = Strings.Patterns.publication then
      .ok ⟨h.2.2.2.symm ▸ .patterns h.1 h.2.1 h.2.2.1⟩
    else reject l "pattern_match requires the pinned constructor bodies and live schemes"
  | ⟨l, .directive (.typeRep dst ⟨x, []⟩ [] ⟨span, .backend name []⟩)⟩ => do
    let ⟨a, ha⟩ ← lowerTypeIn s.visible [] 2 ⟨x.span, .app ⟨x, []⟩ []⟩
    if ok : (t == dst) = true ∧ (t == .hol || t == .isabelle) = true ∧
        s.path = ["String"] ∧ x.val ∈ ["char", "string"] ∧
        a = Scalar.atom [] x.val ∧ name = x.val ∧ p = typePublication x.val then
      return ⟨by
        obtain ⟨on, prover, owner, member, ty, rfl, rfl⟩ := ok
        exact .stringType on prover owner member (ty ▸ ha)⟩
    else reject l "invalid string type representation"
  | ⟨l, .directive (.termRep dst .function id xs rhs)⟩ => do
    let ⟨k, resolves⟩ ← s.visible.resolve l (components id)
    match found : site? t k with
    | some e =>
      -- Nominal argument vectors can be equal only by extensionality.
      letI := Library.Adapter.sameScheme
      if h : (t == dst) = true ∧ matchesSite t s id xs rhs k e = true ∧
          (w.lookup k).map Sigma.fst = some e.scheme ∧ p = publication k then
        return ⟨h.2.2.2.symm ▸ .rep h.1 resolves found h.2.1 h.2.2.1⟩
      else reject l "list representation requires the pinned scheme and printer"
    | none => reject l "unknown list printer"
  | d => reject d.span "expected a list printer or theory import"

def adapter (t : Surface.Target) (D : Core.TypeModel) : Elaboration.Adapter (rules t) D :=
  fun r inc => {
    plan := plan
    install w hr _ s d p _ := if (plan t s d).isNone then none else some <|
      if h : free s p then
        (check t w.frame s p d).map fun proof =>
          ⟨w, .id _, r, hr, inc.rules.2.2.1 _ _ _ _ _ ⟨h, proof.down, rfl⟩⟩
      else reject d.span "duplicate list representation or theory import" }

end Silmaril.Logic.Lem.Library.Lists
