module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Terminals

/-! # Numbered Lem productions and their interpretations in Surface

The order within and between groups is the order in the pinned parser.mly.
Each alternative records the exact RHS and a partial function on its
immediate children's values. No action receives the candidate tree.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate
open Lexer

/-- The semantic values of terminals and nonterminals. -/
inductive Value where
  | tok (t : Token)
  | name (x : Name)
  | path (x : Path)
  | param (x : Param)
  | ty (x : Ty)
  | tys (xs : List Ty)
  | len (x : Length)
  | lit (x : Literal)
  | pat (x : Pattern)
  | pats (xs : List Pattern)
  | fpat (x : Path × Pattern)
  | fpats (xs : List (Path × Pattern))
  | expr (x : Expr)
  | exprs (xs : List Expr)
  | binders (xs : List (Binder Expr))
  | lambda (ps : List Pattern) (body : Expr)
  | annotation (t : Option Ty)
  | arms (xs : List (Pattern × Expr))
  | fexp (x : Path × Expr)
  | fexps (xs : List (Path × Expr))
  | binding (x : Binding Expr)
  | bindings (xs : List (Binding Expr))
  | typedNames (xs : List (Name × Option Ty))
  | rule (x : Rule)
  | rules (xs : List Rule)
  | optName (x : Option Name)
  | nameTy (x : Name × Ty)
  | nameTys (xs : List (Name × Ty))
  | relation (x : Relation)
  | relations (xs : List Relation)
  | params (xs : List Param)
  | constraint (x : Path × Param)
  | constraints (xs : List (Path × Param))
  | range (x : RangeConstraint)
  | ranges (xs : List RangeConstraint)
  | scheme (x : Scheme)
  | inst (q : Option Quantification) (cls : Path) (arg : Ty)
  | method (x : Method)
  | methods (xs : List Method)
  | target (x : Target)
  | targets (xs : List Target)
  | selector (x : Targets)
  | component (x : Component)
  | setting (b : Bool)
  | elim (x : Option Path)
  | fixity (x : Fixity)
  | rep (x : TermRep)
  | names (xs : List Name)
  | sort (x : Option String)
  | sorts (xs : List (Option String))
  | claim (x : ClaimKind)
  | defn (x : ValueDef)
  | defns (xs : List ValueDef)
  | modules (x : ModuleAction)
  | decl (x : Decl)
  | decls (xs : List Decl)
  | ctor (x : Name × List Ty)
  | ctors (xs : List (Name × List Ty))
  | body (x : TypeBody)
  | sectionName (x : Name × String)
  | td (x : TypeDef)
  | tds (xs : List TypeDef)
  | paths (xs : List Path)
  | strings (xs : List String)

abbrev Production := String × List String
abbrev Action := Span → List Value → Option Value

def group (lhs : String) (alts : List (List String × Action)) : List (Production × Action) :=
  alts.map fun (rhs, f) => ((lhs, rhs), f)

-- Only the grammar interpreter checks symbol names. An underscore in an
-- action discards a delimiter after the interpreter has checked it.
local macro "act% " s:ident xs:term:max " => " out:term : term =>
  `(fun $s args => match args with | $xs => some $out | _ => none)

def pass : Action := act% _s [v] => v

def prefixName : Action
  | s, [_, .tok ⟨.sym op, _, .adjacent⟩, .tok ⟨_, _, .adjacent⟩] => some (.name ⟨s, op⟩)
  | s, [_, .tok ⟨.sym op, _, .space⟩, .tok ⟨_, _, .space⟩] =>
    if op.startsWith "*" || op.endsWith "*" then some (.name ⟨s, op⟩) else none
  | _, _ => none

def literal : Action := act% _s [.tok ⟨.literal l, _, _⟩] => .lit l

def binary : Action
  | _, [.expr x, .tok ⟨.sym op, p, _⟩, .expr y] =>
    (Precedence.terminal? op).map fun t => .expr (t.build ⟨p, op⟩ x y)
  | _, _ => none

def reference (id : Path) : Expr :=
  ⟨⟨id.root.span.start, (id.rest.getLast?.getD id.root).span.stop⟩, .ident id⟩

def letHead (p : Pattern) : BindingHead :=
  match p.val with
  | .app ⟨f, []⟩ (arg :: args) => .function f (arg :: args)
  | _ => .value p

def instanceConstraint : Action
  | _, [.path cls, .ty ⟨s, .var x⟩] => some (.constraint (cls, .ty ⟨s, x⟩))
  | _, _ => none

def target : Action
  | _, [.tok ⟨.name x, _, _⟩] =>
    match x with
    | "hol" => some (.target .hol)
    | "isabelle" => some (.target .isabelle)
    | "ocaml" => some (.target .ocaml)
    | "coq" => some (.target .coq)
    | "tex" => some (.target .tex)
    | "html" => some (.target .html)
    | "lem" => some (.target .lem)
    | _ => none
  | _, _ => none

def fixity (make : Nat → Fixity) : Action
  | _, [_, .tok ⟨.literal (.num _ n), _, _⟩] =>
    if n ≤ maxOCamlInt then some (.fixity (make n)) else none
  | _, _ => none

def moduleDef : Action
  | s, [_, .name x, _, _, .decls ds, _] =>
    if x.val.toList.head?.any Char.isUpper then some (.decl ⟨s, .moduleDef x ds⟩) else none
  | _, _ => none

def moduleAlias : Action
  | s, [_, .name x, _, .path id] =>
    if x.val.toList.head?.any Char.isUpper then some (.decl ⟨s, .moduleAlias x id⟩) else none
  | _, _ => none

/-- Rules 1–60. -/
def atoms : List (Production × Action) :=
  group "x" [
    (["X"], act% _s [.tok ⟨.name x, p, _⟩] => .name ⟨p, x⟩),
    (["Lparen", "Eq", "Rparen"], prefixName),
    (["Lparen", "IN", "Rparen"], prefixName),
    (["Lparen", "MEM", "Rparen"], prefixName),
    (["Lparen", "MinusMinusGt", "Rparen"], prefixName),
    (["Lparen", "AmpAmp", "Rparen"], prefixName),
    (["Lparen", "BarBar", "Rparen"], prefixName),
    (["Lparen", "ColonColon", "Rparen"], prefixName),
    (["Lparen", "Star", "Rparen"], prefixName),
    (["Lparen", "Plus", "Rparen"], prefixName),
    (["Lparen", "GtEq", "Rparen"], prefixName),
    (["Lparen", "PlusX", "Rparen"], prefixName),
    (["Lparen", "StarX", "Rparen"], prefixName),
    (["Lparen", "GtEqX", "Rparen"], prefixName),
    (["Lparen", "EqualX", "Rparen"], prefixName),
    (["Lparen", "StarstarX", "Rparen"], prefixName),
    (["Lparen", "At", "Rparen"], prefixName),
    (["Lparen", "AtX", "Rparen"], prefixName)] ++
  group "id" [
    (["id_help"], pass)] ++
  group "id_help" [
    (["x"], act% _s [.name x] => .path ⟨x, []⟩),
    (["x", "Dot", "id_help"], act% _s [.name x, _, .path y] => .path ⟨x, y.root :: y.rest⟩)] ++
  group "tnvar" [
    (["Tyvar"], act% s [.tok ⟨.tyvar x, _, _⟩] => .param (.ty ⟨s, x⟩)),
    (["Nvar"], act% s [.tok ⟨.nvar x, _, _⟩] => .param (.length ⟨s, x⟩))] ++
  group "atomic_typ" [
    (["Under"], act% s [_] => .ty ⟨s, .wild⟩),
    (["Tyvar"], act% s [.tok ⟨.tyvar x, _, _⟩] => .ty ⟨s, .var x⟩),
    (["id"], act% s [.path x] => .ty ⟨s, .app x []⟩),
    (["BacktickString"], act% s [.tok ⟨.backend x, _, _⟩] => .ty ⟨s, .backend x []⟩),
    (["Lparen", "typ", "Rparen"], act% s [_, .ty t, _] => .ty ⟨s, .paren t⟩)] ++
  group "appt_typ" [
    (["atomic_typ"], pass),
    (["atomic_nexp"], act% s [.len n] => .ty ⟨s, .length n⟩)] ++
  group "atomic_typs" [
    (["appt_typ"], act% _s [.ty t] => .tys [t]),
    (["appt_typ", "atomic_typs"], act% _s [.ty t, .tys ts] => .tys (t :: ts))] ++
  group "app_typ" [
    (["atomic_typ"], pass),
    (["id", "atomic_typs"], act% s [.path x, .tys ts] => .ty ⟨s, .app x ts⟩),
    (["BacktickString", "atomic_typs"],
      act% s [.tok ⟨.backend x, _, _⟩, .tys ts] => .ty ⟨s, .backend x ts⟩)] ++
  group "star_typ_list" [
    (["app_typ"], act% _s [.ty t] => .tys [t]),
    (["app_typ", "Star", "star_typ_list"], act% _s [.ty t, _, .tys ts] => .tys (t :: ts))] ++
  group "star_typ" [
    (["star_typ_list"], act% s [.tys ts] => .ty (match ts with | [t] => t | _ => ⟨s, .tuple ts⟩))] ++
  group "typ" [
    (["star_typ"], pass),
    (["star_typ", "Arrow", "typ"], act% s [.ty x, _, .ty y] => .ty ⟨s, .arrow x y⟩)] ++
  group "atomic_nexp" [
    (["Nvar"], act% s [.tok ⟨.nvar x, _, _⟩] => .len ⟨s, .var x⟩),
    (["Num"], act% s [.tok ⟨.literal (.num _ n), _, _⟩] => .len ⟨s, .const n⟩),
    (["Lparen", "nexp", "Rparen"], act% s [_, .len n, _] => .len ⟨s, .paren n⟩)] ++
  group "star_nexp" [
    (["atomic_nexp"], pass),
    (["atomic_nexp", "Star", "star_nexp"], act% s [.len x, _, .len y] => .len ⟨s, .times x y⟩)] ++
  group "nexp" [
    (["star_nexp"], pass),
    (["star_nexp", "Plus", "nexp"], act% s [.len x, _, .len y] => .len ⟨s, .plus x y⟩)] ++
  group "lit" [
    (["True"], literal),
    (["False"], literal),
    (["Num"], literal),
    (["BinNum"], literal),
    (["OctNum"], literal),
    (["HexNum"], literal),
    (["String"], literal),
    (["Char"], literal),
    (["Lparen", "Rparen"], act% _s [_, _] => .lit .unit),
    (["HashZero"], literal),
    (["HashOne"], literal),
    (["Bin"], fun _ _ => none),
    (["Hex"], fun _ _ => none)]

/-- Rules 61–94. -/
def patterns : List (Production × Action) :=
  group "atomic_pat" [
    (["Under"], act% s [_] => .pat ⟨s, .wild⟩),
    (["id"], act% s [.path x] => .pat ⟨s, .app x []⟩),
    (["Lparen", "pat", "Colon", "typ", "Rparen"], act% s [_, .pat p, _, .ty t, _] => .pat ⟨s, .typed p t⟩),
    (["LtBar", "fpats", "BarGt"], act% s [_, .fpats fs, _] => .pat ⟨s, .record fs⟩),
    (["BraceBar", "semi_pats_atomic", "BarBrace"], act% s [_, .pats ps, _] => .pat ⟨s, .vector ps⟩),
    (["BraceBar", "atomic_pats_two", "BarBrace"], act% s [_, .pats ps, _] => .pat ⟨s, .vectorConcat ps⟩),
    (["Lparen", "comma_pats", "Rparen"], act% s [_, .pats ps, _] => .pat ⟨s, .tuple ps⟩),
    (["Lparen", "pat", "Rparen"], act% s [_, .pat p, _] => .pat ⟨s, .paren p⟩),
    (["Lsquare", "semi_pats", "Rsquare"], act% s [_, .pats ps, _] => .pat ⟨s, .list ps⟩),
    (["lit"], act% s [.lit l] => .pat ⟨s, .lit l⟩),
    (["Lparen", "pat", "As", "x", "Rparen"], act% s [_, .pat p, _, .name x, _] => .pat ⟨s, .alias p x⟩),
    (["x", "Plus", "Num"], act% s [.name x, _, .tok ⟨.literal (.num _ n), _, _⟩] => .pat ⟨s, .add x n⟩)] ++
  group "atomic_pats" [
    (["atomic_pat"], act% _s [.pat p] => .pats [p]),
    (["atomic_pat", "atomic_pats"], act% _s [.pat p, .pats ps] => .pats (p :: ps))] ++
  group "atomic_pats_two" [
    (["atomic_pat", "atomic_pat"], act% _s [.pat p, .pat q] => .pats [p,q]),
    (["atomic_pat", "atomic_pats_two"], act% _s [.pat p, .pats ps] => .pats (p :: ps))] ++
  group "app_pat" [
    (["atomic_pat"], pass),
    (["id", "atomic_pats"], act% s [.path x, .pats ps] => .pat ⟨s, .app x ps⟩)] ++
  group "pat" [
    (["app_pat"], pass),
    (["app_pat", "ColonColon", "pat"], act% s [.pat p, _, .pat q] => .pat ⟨s, .cons p q⟩)] ++
  group "semi_pats_atomic" [
    (["atomic_pat"], act% _s [.pat p] => .pats [p]),
    (["atomic_pat", "Semi"], act% _s [.pat p, _] => .pats [p]),
    (["atomic_pat", "Semi", "semi_pats_atomic"], act% _s [.pat p, _, .pats ps] => .pats (p :: ps))] ++
  group "semi_pats_help" [
    (["pat"], act% _s [.pat p] => .pats [p]),
    (["pat", "Semi"], act% _s [.pat p, _] => .pats [p]),
    (["pat", "Semi", "semi_pats_help"], act% _s [.pat p, _, .pats ps] => .pats (p :: ps))] ++
  group "semi_pats" [
    ([], act% _s [] => .pats []),
    (["semi_pats_help"], pass)] ++
  group "comma_pats" [
    (["pat", "Comma", "pat"], act% _s [.pat p, _, .pat q] => .pats [p,q]),
    (["pat", "Comma", "comma_pats"], act% _s [.pat p, _, .pats ps] => .pats (p :: ps))] ++
  group "fpat" [
    (["id", "Eq", "pat"], act% _s [.path x, _, .pat p] => .fpat (x,p))] ++
  group "fpats" [
    (["fpat"], act% _s [.fpat f] => .fpats [f]),
    (["fpat", "Semi"], act% _s [.fpat f, _] => .fpats [f]),
    (["fpat", "Semi", "fpats"], act% _s [.fpat f, _, .fpats fs] => .fpats (f :: fs))]

/-- Rules 95–128. -/
def expressions : List (Production × Action) :=
  group "atomic_exp" [
    (["LtBar", "fexps", "BarGt"], act% s [_, .fexps fs, _] => .expr ⟨s, .record none fs⟩),
    (["LtBar", "at_exp", "With", "fexps", "BarGt"],
      act% s [_, .expr x, _, .fexps fs, _] => .expr ⟨s, .record (some x) fs⟩),
    (["Lparen", "exp", "Colon", "typ", "Rparen"],
      act% s [_, .expr x, _, .ty t, _] => .expr ⟨s, .typed x t⟩),
    (["BraceBar", "semi_exps", "BarBrace"], act% s [_, .exprs xs, _] => .expr ⟨s, .vector xs⟩),
    (["Lsquare", "semi_exps", "Rsquare"], act% s [_, .exprs xs, _] => .expr ⟨s, .list xs⟩),
    (["Lparen", "comma_exps", "Rparen"], act% s [_, .exprs xs, _] => .expr ⟨s, .tuple xs⟩),
    (["Lparen", "exp", "Rparen"], act% s [_, .expr x, _] => .expr ⟨s, .paren x⟩),
    (["Begin_", "exp", "End"], act% s [_, .expr x, _] => .expr ⟨s, .block x⟩),
    (["lit"], act% s [.lit l] => .expr ⟨s, .lit l⟩),
    (["BacktickString"], act% s [.tok ⟨.backend x, _, _⟩] => .expr ⟨s, .backend x⟩),
    (["Nvar"], act% s [.tok ⟨.nvar x, _, _⟩] => .expr ⟨s, .lengthVar x⟩),
    (["Lcurly", "exp", "Bar", "exp", "Rcurly"],
      act% s [_, .expr x, _, .expr y, _] => .expr ⟨s, .comprehension false x [] y⟩),
    (["Lcurly", "exp", "Bar", "Forall", "quant_bindings", "Bar", "exp", "Rcurly"],
      act% s [_, .expr x, _, _, .binders bs, _, .expr y, _] => .expr ⟨s, .comprehension false x bs y⟩),
    (["Lcurly", "semi_exps", "Rcurly"], act% s [_, .exprs xs, _] => .expr ⟨s, .set xs⟩),
    (["Lsquare", "exp", "Bar", "Forall", "quant_bindings", "Bar", "exp", "Rsquare"],
      act% s [_, .expr x, _, _, .binders bs, _, .expr y, _] => .expr ⟨s, .comprehension true x bs y⟩),
    (["Function_", "patexps", "End"], act% s [_, .arms as_, _] => .expr ⟨s, .cases none as_⟩),
    (["Function_", "Bar", "patexps", "End"], act% s [_, _, .arms as_, _] => .expr ⟨s, .cases none as_⟩),
    (["Match", "exp", "With", "patexps", "End"],
      act% s [_, .expr x, _, .arms as_, _] => .expr ⟨s, .cases (some x) as_⟩),
    (["Match", "exp", "With", "Bar", "patexps", "End"],
      act% s [_, .expr x, _, _, .arms as_, _] => .expr ⟨s, .cases (some x) as_⟩),
    (["Do", "id", "do_exps", "In", "exp", "End"],
      act% s [_, .path m, .arms bs, _, .expr x, _] => .expr ⟨s, .doBlock m bs x⟩)] ++
  group "field_exp" [
    (["atomic_exp"], pass),
    (["atomic_exp", "Dot", "id"], act% s [.expr x, _, .path f] => .expr ⟨s, .field x f⟩),
    (["atomic_exp", "DotBrace", "nexp", "Rsquare"],
      act% s [.expr x, _, .len a, _] => .expr ⟨s, .access x a none⟩),
    (["atomic_exp", "DotBrace", "nexp", "Dot", "Dot", "nexp", "Rsquare"],
      act% s [.expr x, _, .len a, _, _, .len b, _] => .expr ⟨s, .access x a (some b)⟩),
    (["id", "DotBrace", "nexp", "Rsquare"],
      act% s [.path x, _, .len a, _] => .expr ⟨s, .access (reference x) a none⟩),
    (["id", "DotBrace", "nexp", "Dot", "Dot", "nexp", "Rsquare"],
      act% s [.path x, _, .len a, _, _, .len b, _] => .expr ⟨s, .access (reference x) a (some b)⟩),
    (["id"], act% s [.path x] => .expr ⟨s, .ident x⟩)] ++
  group "app_exp" [
    (["field_exp"], pass),
    (["app_exp", "field_exp"], act% s [.expr f, .expr x] => .expr ⟨s, .app f x⟩)] ++
  group "right_atomic_exp" [
    (["Forall", "quant_bindings", "Dot", "exp"],
      act% s [_, .binders bs, _, .expr x] => .expr ⟨s, .quant true bs x⟩),
    (["Exists", "quant_bindings", "Dot", "exp"],
      act% s [_, .binders bs, _, .expr x] => .expr ⟨s, .quant false bs x⟩),
    (["If_", "exp", "Then", "exp", "Else", "exp"],
      act% s [_, .expr x, _, .expr y, _, .expr z] => .expr ⟨s, .ite x y z⟩),
    (["Fun_", "patsexp"], act% s [_, .lambda ps x] => .expr ⟨s, .lambda ps x⟩),
    (["Let_", "letbind", "In", "exp"], act% s [_, .binding b, _, .expr x] => .expr ⟨s, .letIn b x⟩)]

/-- Translate a precedence level into the corresponding nonterminal. -/
def tier (p : Nat) (ext : Bool) : String :=
  if p = 10 then (if ext then "right_atomic_exp" else "app_exp") else
    let name := ["imp","or","and","eq","at","cons","plus","star","starstar"][p-1]?.getD ""
    name ++ if ext then "_right_atomic_exp" else "_exp"

/-- Rules 129–180 reuse exactly the two families from the precedence grammar. -/
def operators : List (Production × Action) :=
  Precedence.productions.map fun
    | .pass p ext => ((tier p ext, [tier (p+1) ext]), pass)
    | .bin p ext a t b => ((tier p ext, [tier a false, operatorTag t, tier b ext]), binary)
    | .exp ext => (("exp", [tier 1 ext]), pass)

/-- Rules 181–211. -/
def bindings : List (Production × Action) :=
  group "comma_exps" [
    (["exp", "Comma", "exp"], act% _s [.expr x, _, .expr y] => .exprs [x,y]),
    (["exp", "Comma", "comma_exps"], act% _s [.expr x, _, .exprs xs] => .exprs (x :: xs))] ++
  group "semi_exps_help" [
    (["exp"], act% _s [.expr x] => .exprs [x]),
    (["exp", "Semi"], act% _s [.expr x, _] => .exprs [x]),
    (["exp", "Semi", "semi_exps_help"], act% _s [.expr x, _, .exprs xs] => .exprs (x :: xs))] ++
  group "semi_exps" [
    ([], act% _s [] => .exprs []),
    (["semi_exps_help"], pass)] ++
  group "quant_bindings" [
    (["x"], act% _s [.name x] => .binders [.name x]),
    (["Lparen", "pat", "IN", "exp", "Rparen"], act% _s [_, .pat p, _, .expr x, _] => .binders [.set p x]),
    (["Lparen", "pat", "MEM", "exp", "Rparen"],
      act% _s [_, .pat p, _, .expr x, _] => .binders [.list p x]),
    (["x", "quant_bindings"], act% _s [.name x, .binders bs] => .binders (.name x :: bs)),
    (["Lparen", "pat", "IN", "exp", "Rparen", "quant_bindings"],
      act% _s [_, .pat p, _, .expr x, _, .binders bs] => .binders (.set p x :: bs)),
    (["Lparen", "pat", "MEM", "exp", "Rparen", "quant_bindings"],
      act% _s [_, .pat p, _, .expr x, _, .binders bs] => .binders (.list p x :: bs))] ++
  group "patsexp" [
    (["atomic_pats1", "Arrow", "exp"], act% _s [.pats ps, _, .expr x] => .lambda ps x)] ++
  group "opt_typ_annot" [
    ([], act% _s [] => .annotation none),
    (["Colon", "typ"], act% _s [_, .ty t] => .annotation (some t))] ++
  group "atomic_pats1" [
    (["atomic_pat"], act% _s [.pat p] => .pats [p]),
    (["atomic_pat", "atomic_pats1"], act% _s [.pat p, .pats ps] => .pats (p :: ps))] ++
  group "patexps" [
    (["pat", "Arrow", "exp"], act% _s [.pat p, _, .expr x] => .arms [(p,x)]),
    (["pat", "Arrow", "exp", "Bar", "patexps"],
      act% _s [.pat p, _, .expr x, _, .arms bs] => .arms ((p,x) :: bs))] ++
  group "fexp" [
    (["id", "Eq", "exp"], act% _s [.path x, _, .expr y] => .fexp (x,y))] ++
  group "fexps" [
    (["fexps_help"], pass)] ++
  group "fexps_help" [
    (["fexp"], act% _s [.fexp x] => .fexps [x]),
    (["fexp", "Semi"], act% _s [.fexp x, _] => .fexps [x]),
    (["fexp", "Semi", "fexps_help"], act% _s [.fexp x, _, .fexps xs] => .fexps (x :: xs))] ++
  group "letbind" [
    (["pat", "opt_typ_annot", "Eq", "exp"],
      act% _s [.pat p, .annotation t, _, .expr x] => .binding ⟨letHead p, t, x⟩)] ++
  group "do_exps" [
    ([], act% _s [] => .arms []),
    (["pat", "LeftArrow", "exp", "Semi", "do_exps"],
      act% _s [.pat p, _, .expr x, _, .arms bs] => .arms ((p,x) :: bs))] ++
  group "funcl" [
    (["x", "atomic_pats1", "opt_typ_annot", "Eq", "exp"],
      act% _s [.name f, .pats ps, .annotation t, _, .expr x] => .binding ⟨.function f ps, t, x⟩)] ++
  group "funcls" [
    (["x", "atomic_pats1", "opt_typ_annot", "Eq", "exp"],
      act% _s [.name f, .pats ps, .annotation t, _, .expr x] => .bindings [⟨.function f ps, t, x⟩]),
    (["funcl", "And", "funcls"], act% _s [.binding b, _, .bindings bs] => .bindings (b :: bs))]

/-- Rules 212–231. -/
def relations : List (Production × Action) :=
  group "name_ts" [
    ([], act% _s [] => .typedNames []),
    (["x", "name_ts"], act% _s [.name x, .typedNames xs] => .typedNames ((x,none) :: xs)),
    (["Lparen", "x", "Colon", "typ", "Rparen", "name_ts"],
      act% _s [_, .name x, _, .ty t, _, .typedNames xs] => .typedNames ((x,some t) :: xs))] ++
  group "exps" [
    ([], act% _s [] => .exprs []),
    (["field_exp", "exps"], act% _s [.expr x, .exprs xs] => .exprs (x :: xs))] ++
  group "indreln_clause" [
    (["x", "Colon", "Forall", "name_ts", "Dot", "exp", "EqEqGt", "x", "exps"],
      act% _s [.name r, _, _, .typedNames bs, _, .expr x, _, .name f, .exprs xs] =>
        .rule ⟨r, bs, x, f, xs⟩)] ++
  group "and_indreln_clauses" [
    (["indreln_clause"], act% _s [.rule r] => .rules [r]),
    (["indreln_clause", "And", "and_indreln_clauses"],
      act% _s [.rule r, _, .rules rs] => .rules (r :: rs))] ++
  group "witness_clause" [
    (["Witness", "Type", "x", "Semi"], act% _s [_, _, .name x, _] => .optName (some x)),
    (["Semi"], act% _s [_] => .optName none)] ++
  group "check_clause" [
    (["Check", "x", "Semi"], act% _s [_, .name x, _] => .optName (some x)),
    ([], act% _s [] => .optName none)] ++
  group "functions_clause" [
    (["x", "Colon", "typ"], act% _s [.name x, _, .ty t] => .nameTys [(x,t)]),
    (["x", "Colon", "typ", "Semi", "functions_clause"],
      act% _s [.name x, _, .ty t, _, .nameTys ts] => .nameTys ((x,t) :: ts))] ++
  group "indreln_name" [
    (["Lsquare", "x", "Colon", "typschm", "Rsquare"],
      act% _s [_, .name x, _, .scheme t, _] => .relation ⟨x, t, none, none, []⟩),
    (["Lsquare", "x", "Colon", "typschm", "witness_clause", "Rsquare"],
      act% _s [_, .name x, _, .scheme t, .optName w, _] => .relation ⟨x, t, w, none, []⟩),
    (["Lsquare", "x", "Colon", "typschm", "witness_clause", "check_clause", "Rsquare"],
      act% _s [_, .name x, _, .scheme t, .optName w, .optName c, _] => .relation ⟨x, t, w, c, []⟩),
    (["Lsquare", "x", "Colon", "typschm", "witness_clause", "check_clause", "functions_clause", "Rsquare"],
      act% _s [_, .name x, _, .scheme t, .optName w, .optName c, .nameTys fs, _] =>
        .relation ⟨x, t, w, c, fs⟩)] ++
  group "and_indreln_names" [
    (["indreln_name"], act% _s [.relation r] => .relations [r]),
    (["indreln_name", "And", "and_indreln_names"],
      act% _s [.relation r, _, .relations rs] => .relations (r :: rs))]

/-- Rules 232–259. -/
def schemes : List (Production × Action) :=
  group "tnvs" [
    ([], act% _s [] => .params []),
    (["tnvar", "tnvs"], act% _s [.param p, .params ps] => .params (p :: ps))] ++
  group "c" [
    (["id", "tnvar"], act% _s [.path x, .param p] => .constraint (x,p))] ++
  group "cs" [
    (["c"], act% _s [.constraint c] => .constraints [c]),
    (["c", "Comma", "cs"], act% _s [.constraint c, _, .constraints cs] => .constraints (c :: cs))] ++
  group "c2" [
    (["id", "typ"], instanceConstraint)] ++
  group "cs2" [
    (["c2"], act% _s [.constraint c] => .constraints [c]),
    (["c2", "Comma", "cs2"], act% _s [.constraint c, _, .constraints cs] => .constraints (c :: cs))] ++
  group "range" [
    (["nexp", "Eq", "nexp"], act% _s [.len x, _, .len y] => .range (.fixed x y)),
    (["nexp", "GtEq", "nexp"], act% _s [.len x, _, .len y] => .range (.bounded x y))] ++
  group "ranges" [
    (["range"], act% _s [.range r] => .ranges [r]),
    (["range", "Comma", "ranges"], act% _s [.range r, _, .ranges rs] => .ranges (r :: rs))] ++
  group "typschm" [
    (["typ"], act% _s [.ty t] => .scheme ⟨none, t⟩),
    (["Forall", "tnvs", "Dot", "typ"],
      act% _s [_, .params ps, _, .ty t] => .scheme ⟨some ⟨ps, [], []⟩, t⟩),
    (["Forall", "tnvs", "Dot", "cs", "EqGt", "typ"],
      act% _s [_, .params ps, _, .constraints cs, _, .ty t] => .scheme ⟨some ⟨ps, cs, []⟩, t⟩),
    (["Forall", "tnvs", "Dot", "ranges", "EqGt", "typ"],
      act% _s [_, .params ps, _, .ranges rs, _, .ty t] => .scheme ⟨some ⟨ps, [], rs⟩, t⟩),
    (["Forall", "tnvs", "Dot", "cs", "Semi", "ranges", "EqGt", "typ"],
      act% _s [_, .params ps, _, .constraints cs, _, .ranges rs, _, .ty t] =>
        .scheme ⟨some ⟨ps, cs, rs⟩, t⟩)] ++
  group "insttyp" [
    (["typ"], pass),
    (["nexp"], act% s [.len n] => .ty ⟨s, .length n⟩)] ++
  group "instschm" [
    (["Lparen", "id", "insttyp", "Rparen"], act% _s [_, .path c, .ty t, _] => .inst none c t),
    (["Forall", "tnvs", "Dot", "Lparen", "id", "insttyp", "Rparen"],
      act% _s [_, .params ps, _, _, .path c, .ty t, _] => .inst (some ⟨ps, [], []⟩) c t),
    (["Forall", "tnvs", "Dot", "cs2", "EqGt", "Lparen", "id", "insttyp", "Rparen"],
      act% _s [_, .params ps, _, .constraints cs, _, _, .path c, .ty t, _] =>
        .inst (some ⟨ps, cs, []⟩) c t)] ++
  group "val_spec" [
    (["Val", "x", "Colon", "typschm"], act% s [_, .name x, _, .scheme t] => .decl ⟨s, .spec x none t⟩),
    (["Val", "x", "Lsquare", "BacktickString", "Rsquare", "Colon", "typschm"],
      act% s [_, .name x, _, .tok ⟨.backend a, _, _⟩, _, _, .scheme t] => .decl ⟨s, .spec x (some a) t⟩)] ++
  group "class_val_spec" [
    (["Val", "targets_opt", "x", "Colon", "typ"],
      act% _s [_, .selector ts, .name x, _, .ty t] => .method ⟨ts, x, none, t⟩),
    (["Val", "targets_opt", "x", "Lsquare", "BacktickString", "Rsquare", "Colon", "typ"],
      act% _s [_, .selector ts, .name x, _, .tok ⟨.backend a, _, _⟩, _, _, .ty t] =>
        .method ⟨ts, x, some a, t⟩)] ++
  group "class_val_specs" [
    (["class_val_spec"], act% _s [.method m] => .methods [m]),
    (["class_val_spec", "class_val_specs"], act% _s [.method m, .methods ms] => .methods (m :: ms))]

/-- Rules 260–296. -/
def selectors : List (Production × Action) :=
  group "target" [
    (["X"], target)] ++
  group "targets" [
    (["target"], act% _s [.target t] => .targets [t]),
    (["target", "Semi", "targets"], act% _s [.target t, _, .targets ts] => .targets (t :: ts))] ++
  group "targets_opt" [
    ([], act% _s [] => .selector .all),
    (["Lcurly", "Rcurly"], act% _s [_, _] => .selector (.only [])),
    (["Lcurly", "targets", "Rcurly"], act% _s [_, .targets ts, _] => .selector (.only ts)),
    (["NegLcurly", "targets", "Rcurly"], act% _s [_, .targets ts, _] => .selector (.except ts)),
    (["NonExec"], act% _s [_] => .selector .nonExec)] ++
  group "component_term" [
    (["Function_"], act% _s [_] => .component .function),
    (["Field"], act% _s [_] => .component .field)] ++
  group "component_type" [
    (["Type"], act% _s [_] => .component .ty)] ++
  group "component" [
    (["component_term"], pass),
    (["component_type"], pass),
    (["Module_"], act% _s [_] => .component .mod)] ++
  group "termination_setting" [
    (["Automatic"], act% _s [_] => .setting true),
    (["Manual"], act% _s [_] => .setting false)] ++
  group "exhaustivity_setting" [
    (["Exhaustive"], act% _s [_] => .setting true),
    (["Inexhaustive"], act% _s [_] => .setting false)] ++
  group "elim_opt" [
    ([], act% _s [] => .elim none),
    (["id"], act% _s [.path x] => .elim (some x))] ++
  group "tnvar_list" [
    ([], act% _s [] => .params []),
    (["tnvar", "tnvar_list"], act% _s [.param p, .params ps] => .params (p :: ps))] ++
  group "fixity_decl" [
    (["RightAssoc", "Num"], fixity .right),
    (["LeftAssoc", "Num"], fixity .left),
    (["NonAssoc", "Num"], fixity .nonAssoc),
    ([], act% _s [] => .fixity .default)] ++
  group "target_rep_rhs_term" [
    ([], act% _s [] => .rep .undefined),
    (["Infix", "fixity_decl", "BacktickString"],
      act% _s [_, .fixity f, .tok ⟨.backend x, _, _⟩] => .rep (.operator f x)),
    (["exp"], act% _s [.expr x] => .rep (.replacement x)),
    (["Special", "String", "exps"],
      act% _s [_, .tok ⟨.literal (.str x _), _, _⟩, .exprs xs] => .rep (.special x xs))] ++
  group "target_rep_rhs_type" [
    (["typ"], pass)] ++
  group "x_ls" [
    ([], act% _s [] => .names []),
    (["X", "x_ls"], act% _s [.tok ⟨.name x, p, _⟩, .names xs] => .names (⟨p, x⟩ :: xs))] ++
  group "sort" [
    (["Under"], act% _s [_] => .sort none),
    (["BacktickString"], act% _s [.tok ⟨.backend x, _, _⟩] => .sort (some x))] ++
  group "sorts" [
    ([], act% _s [] => .sorts []),
    (["sort", "sorts"], act% _s [.sort a, .sorts xs] => .sorts (a :: xs))]

/-- Rules 297–310. -/
def directives : List (Production × Action) :=
  group "declaration" [
    (["Declare", "targets_opt", "CompileMessage", "id", "Eq", "String"],
      act% s [_, .selector ts, _, .path x, _, .tok ⟨.literal (.str m _), _, _⟩] =>
        .decl ⟨s, .directive (.compileMessage ts x m)⟩),
    (["Declare", "targets_opt", "Rename", "Module_", "Eq", "x"],
      act% s [_, .selector ts, _, _, _, .name x] => .decl ⟨s, .directive (.renameModule ts x)⟩),
    (["Declare", "targets_opt", "Rename", "component", "id", "Eq", "x"],
      act% s [_, .selector ts, _, .component c, .path x, _, .name y] =>
        .decl ⟨s, .directive (.rename ts c x y)⟩),
    (["Declare", "targets_opt", "AsciiRep", "component", "id", "Eq", "BacktickString"],
      act% s [_, .selector ts, _, .component c, .path x, _, .tok ⟨.backend y, _, _⟩] =>
        .decl ⟨s, .directive (.asciiRep ts c x y)⟩),
    (["Declare", "target", "TargetRep", "component_term", "id", "x_ls", "Eq", "target_rep_rhs_term"],
      act% s [_, .target t, _, .component c, .path x, .names ps, _, .rep r] =>
        .decl ⟨s, .directive (.termRep t c x ps r)⟩),
    (["Declare", "target", "TargetRep", "component_type", "id", "tnvs", "Eq", "target_rep_rhs_type"],
      act% s [_, .target t, _, _, .path x, .params ps, _, .ty r] =>
        .decl ⟨s, .directive (.typeRep t x ps r)⟩),
    (["Declare", "target", "TargetSorts", "id", "Eq", "sorts"],
      act% s [_, .target t, _, .path x, _, .sorts xs] => .decl ⟨s, .directive (.sorts t x xs)⟩),
    (["Declare", "SetFlag", "x", "Eq", "x"],
      act% s [_, _, .name x, _, .name y] => .decl ⟨s, .directive (.flag x y)⟩),
    (["Declare", "targets_opt", "TerminationArgument", "id", "Eq", "termination_setting"],
      act% s [_, .selector ts, _, .path x, _, .setting b] => .decl ⟨s, .directive (.termination ts x b)⟩),
    (["Declare", "targets_opt", "PatternMatch", "exhaustivity_setting", "id", "tnvar_list", "Eq", "Lsquare", "semi_ids", "Rsquare", "elim_opt"],
      act% s [_, .selector ts, _, .setting b, .path x, .params ps, _, _, .paths cs, _, .elim e] =>
        .decl ⟨s, .directive (.patternMatch ts b x ps cs e)⟩)] ++
  group "lemma_typ" [
    (["Lemma"], act% _s [_] => .claim .lemma),
    (["Theorem"], act% _s [_] => .claim .theorem),
    (["Assert"], act% _s [_] => .claim .assertion)] ++
  group "lemma" [
    (["lemma_typ", "targets_opt", "x", "Colon", "exp"],
      act% s [.claim k, .selector ts, .name x, _, .expr e] => .decl ⟨s, .claim k ts x e⟩)]

/-- Rules 311–335. -/
def declarations : List (Production × Action) :=
  group "val_def" [
    (["Let_", "targets_opt", "letbind"], act% _s [_, .selector ts, .binding b] => .defn (.plain ts b)),
    (["Let_", "Rec", "targets_opt", "funcls"],
      act% _s [_, _, .selector ts, .bindings bs] => .defn (.recursive ts bs)),
    (["Let_", "Inline", "targets_opt", "letbind"],
      act% _s [_, _, .selector ts, .binding b] => .defn (.inline ts b)),
    (["Let_", "Lem_transform", "targets_opt", "letbind"],
      act% _s [_, _, .selector ts, .binding b] => .defn (.transform ts b))] ++
  group "val_defs" [
    (["val_def"], act% _s [.defn d] => .defns [d]),
    (["val_def", "val_defs"], act% _s [.defn d, .defns ds] => .defns (d :: ds))] ++
  group "open_import" [
    (["Open_"], act% _s [_] => .modules .openOnly),
    (["Include_"], act% _s [_] => .modules .includeOnly),
    (["Import_"], act% _s [_] => .modules .importOnly),
    (["Open_", "Import_"], act% _s [_, _] => .modules .openImport),
    (["Include_", "Import_"], act% _s [_, _] => .modules .includeImport)] ++
  group "def" [
    (["Type", "tds"], act% s [_, .tds ds] => .decl ⟨s, .types ds⟩),
    (["val_def"], act% s [.defn d] => .decl ⟨s, .value d⟩),
    (["Module_", "x", "Eq", "Struct", "defs", "End"], moduleDef),
    (["Module_", "x", "Eq", "id"], moduleAlias),
    (["open_import", "targets_opt", "backtickstrings"],
      act% s [.modules m, .selector ts, .strings xs] => .decl ⟨s, .backendModules m ts xs⟩),
    (["open_import", "ids"], act% s [.modules m, .paths xs] => .decl ⟨s, .modules m xs⟩),
    (["Indreln", "targets_opt", "and_indreln_names", "and_indreln_clauses"],
      act% s [_, .selector ts, .relations ns, .rules rs] => .decl ⟨s, .relations ts ns rs⟩),
    (["val_spec"], pass),
    (["Class_", "Lparen", "x", "tnvar", "Rparen", "class_val_specs", "End"],
      act% s [_, _, .name x, .param p, _, .methods ms, _] => .decl ⟨s, .classDef false x p ms⟩),
    (["Class_", "Inline", "Lparen", "x", "tnvar", "Rparen", "class_val_specs", "End"],
      act% s [_, _, _, .name x, .param p, _, .methods ms, _] => .decl ⟨s, .classDef true x p ms⟩),
    (["Inst", "instschm", "val_defs", "End"],
      act% s [_, .inst q c t, .defns ds, _] => .decl ⟨s, .instanceDef false q c t ds⟩),
    (["Inst_default", "instschm", "val_defs", "End"],
      act% s [_, .inst q c t, .defns ds, _] => .decl ⟨s, .instanceDef true q c t ds⟩),
    (["lemma"], pass),
    (["declaration"], pass)]

/-- Rules 336–356. -/
def typeGroups : List (Production × Action) :=
  group "xtyp" [
    (["x", "Colon", "typ"], act% _s [.name x, _, .ty t] => .nameTy (x,t))] ++
  group "xtyps" [
    (["xtyp"], act% _s [.nameTy f] => .nameTys [f]),
    (["xtyp", "Semi"], act% _s [.nameTy f, _] => .nameTys [f]),
    (["xtyp", "Semi", "xtyps"], act% _s [.nameTy f, _, .nameTys fs] => .nameTys (f :: fs))] ++
  group "ctor_texp" [
    (["x", "Of", "star_typ_list"], act% _s [.name x, _, .tys ts] => .ctor (x,ts)),
    (["x"], act% _s [.name x] => .ctor (x,[]))] ++
  group "ctor_single_texp" [
    (["x", "Of", "star_typ_list"], act% _s [.name x, _, .tys ts] => .ctor (x,ts))] ++
  group "ctor_texps" [
    (["ctor_texp"], act% _s [.ctor c] => .ctors [c]),
    (["ctor_texp", "Bar", "ctor_texps"], act% _s [.ctor c, _, .ctors cs] => .ctors (c :: cs))] ++
  group "texp" [
    (["typ"], act% _s [.ty t] => .body (.abbrev t)),
    (["LtBar", "xtyps", "BarGt"], act% _s [_, .nameTys fs, _] => .body (.record fs)),
    (["Bar", "ctor_texps"], act% _s [_, .ctors cs] => .body (.variant cs)),
    (["ctor_texp", "Bar", "ctor_texps"], act% _s [.ctor c, _, .ctors cs] => .body (.variant (c :: cs))),
    (["ctor_single_texp"], act% _s [.ctor c] => .body (.variant [c]))] ++
  group "name_sect" [
    (["Lsquare", "x", "Eq", "String", "Rsquare"],
      act% _s [_, .name x, _, .tok ⟨.literal (.str a _), _, _⟩, _] => .sectionName (x,a))] ++
  group "td" [
    (["x", "tnvs"], act% _s [.name x, .params ps] => .td ⟨x, ps, none, .opaque⟩),
    (["x", "tnvs", "name_sect"],
      act% _s [.name x, .params ps, .sectionName a] => .td ⟨x, ps, some a, .opaque⟩),
    (["x", "tnvs", "Eq", "texp"], act% _s [.name x, .params ps, _, .body t] => .td ⟨x, ps, none, t⟩),
    (["x", "tnvs", "name_sect", "Eq", "texp"],
      act% _s [.name x, .params ps, .sectionName a, _, .body t] => .td ⟨x, ps, some a, t⟩)] ++
  group "tds" [
    (["td"], act% _s [.td t] => .tds [t]),
    (["td", "And", "tds"], act% _s [.td t, _, .tds ts] => .tds (t :: ts))]

/-- Rules 357–376. -/
def files : List (Production × Action) :=
  group "semi_ids_help" [
    (["id"], act% _s [.path x] => .paths [x]),
    (["id", "Semi"], act% _s [.path x, _] => .paths [x]),
    (["id", "Semi", "semi_ids_help"], act% _s [.path x, _, .paths xs] => .paths (x :: xs))] ++
  group "semi_ids" [
    ([], act% _s [] => .paths []),
    (["semi_ids_help"], pass)] ++
  group "semi_backtickstrings_help" [
    (["BacktickString"], act% _s [.tok ⟨.backend x, _, _⟩] => .strings [x]),
    (["BacktickString", "Semi"], act% _s [.tok ⟨.backend x, _, _⟩, _] => .strings [x]),
    (["BacktickString", "Semi", "semi_backtickstrings_help"],
      act% _s [.tok ⟨.backend x, _, _⟩, _, .strings xs] => .strings (x :: xs))] ++
  group "semi_backtickstrings" [
    ([], act% _s [] => .strings []),
    (["semi_backtickstrings_help"], pass)] ++
  group "ids" [
    (["id"], act% _s [.path x] => .paths [x]),
    (["id", "ids"], act% _s [.path x, .paths xs] => .paths (x :: xs))] ++
  group "backtickstrings" [
    (["BacktickString"], act% _s [.tok ⟨.backend x, _, _⟩] => .strings [x]),
    (["BacktickString", "backtickstrings"],
      act% _s [.tok ⟨.backend x, _, _⟩, .strings xs] => .strings (x :: xs))] ++
  group "defs_help" [
    (["def"], act% _s [.decl d] => .decls [d]),
    (["def", "SemiSemi"], act% _s [.decl d, _] => .decls [d]),
    (["def", "defs_help"], act% _s [.decl d, .decls ds] => .decls (d :: ds)),
    (["def", "SemiSemi", "defs_help"], act% _s [.decl d, _, .decls ds] => .decls (d :: ds))] ++
  group "defs" [
    (["defs_help"], pass)] ++
  group "file" [
    (["defs", "Eof"], act% _s [.decls ds, _] => .decls ds)]

/-- Source productions only. The synthetic accept and entry rules are excluded. -/
def rows : List (Production × Action) :=
  [atoms, patterns, expressions, operators, bindings, relations, schemes,
   selectors, directives, declarations, typeGroups, files].flatten

def table : Array (Production × Action) := rows.toArray

def grammar : Array Production := (rows.map Prod.fst).toArray

end Silmaril.Logic.Lem.Surface.Parser.Certificate
