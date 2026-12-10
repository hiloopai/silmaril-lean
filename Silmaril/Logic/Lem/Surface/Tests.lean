module

import Silmaril.Logic.Lem.Surface.Defs
import Silmaril.Logic.Lem.Surface.Lexer.Defs
meta import Silmaril.Logic.Lem.Surface.Defs
meta import Silmaril.Logic.Lem.Surface.Lexer.Defs

/-!
# Lem parser regressions

The differential test replays the two lists below through the pinned upstream parser.
The recursive-function fixture is covered by the notice in NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Surface.Tests

public def positive : List String := [
  "module A = struct include import M.N P;; module B = Q.R end open A.B",
  "module M = struct val f : t -> t let rec {hol;isabelle} f x = g x and g x = x;; " ++
    "lemma refl : forall y. f y = y end;; open M assert {} p : f 0 = 0",
  "open import {coq;hol;isabelle} `B` `C` include ~{ocaml} `B` import {} `X`",
  "type t [name = \"n\\\\|m\"] and u = t and v = | C and w = X | Y of t * (u -> v)",
  "type t = <| fld : _; |> and s = (t * t) -> _",
  "val f [`fun`] : forall 'a ''n. M.C 'a, D ''n; ''n >= 1, 2 * ''n = 8 => vec 'a (''n + 1)",
  "val v : forall ''n . (''n + 1) = 32 => vec ''n",
  "val a : forall 't . M.C 't val b : forall 't . M.C 't => M.C 't",
  "class inline (C ''n) val {hol} (>=+) [`cmp`] : v ''n end",
  "default_instance (C (1 + 2)) let f = 0 end",
  "instance forall 'a . M.C 'a => (C (list 'a)) let f x = x end",
  "let rec {lem} f (x+2) : int = g x and g [x;] = x",
  "let inline ~{tex;html} ([| a b |] as p) = z let lem_transform _ = ()",
  "let non_exec f [| a |] [| b; c; |] = ([| a; b; |].[0], (v).[1..2], x.[''n], ''n)",
  "let (C x) = x let M.C y = y let C z = z",
  "let f = function | <| A.f = (a,b); |> -> <| g x @ y with A.f = a; b = b |> end",
  "let inline f ((x as y) : t) = ((x : t), y) let lem_transform g (x, y) = (x)",
  "let f = do M (a,b) <- act; in (a,b) end",
  "let f = ([x | forall (x MEM xs) | x MEM ys], {x | forall z . R x z})",
  "lemma p : forall x (y IN s). exists z. x --> y || z && true",
  "assert {} p : true theorem non_exec p : false",
  "indreln [r : t;] and [s : t; f : t; g : u] c : forall (x:t) y. true ==> r x y",
  "indreln [r : forall 'a . C 'a] rr : forall (x:t) y. f x = y ==> r (f x) y and ss : forall. true ==> r",
  "indreln [r : t witness type W; check ok; f : t] c : forall. true ==> r",
  "declare set_flag a = b declare {hol} rename module = A",
  "declare rename module A = B declare ascii_rep type T = `T`",
  "declare coq target_sorts t = _ `Set` declare termination_argument f = manual",
  "declare pattern_match inexhaustive t = [] elim declare compile_message g = \"msg\\n\"",
  "declare hol target_rep field f = infix left_assoc 5 `+`",
  "declare hol target_rep function g = infix non_assoc 6 `=`",
  "declare hol target_rep function f = infix right_assoc 4611686018427387903 `x`",
  "module A = struct declare hol target_rep function M.f x = let y = x in y let z = f 0 end",
  "declare hol target_rep function h = ;; let y = y",
  "declare ocaml target_rep function f x = special \"fmt %e\" (g x)",
  "let f = ( * ) ( ** ) (+) (>=+) (IN) (MEM) (union) (div) (lsl)",
  "let _ = (x >=+ y, a @ b, a @ b :: c ^ d, x --> y --> z)",
  "let _ = (f x ** y ** z * a / b + c - d = e < f, x mod y lsl z, x \\ y)",
  "let f = (1, 0007, 0xAf, 0B011, 0o17, 123456789012345678901234567890)",
  "let f = (#0, #1)",
  "let f = (#'a', #'\\xAB', #'\\255', #'\\999', \"\\195\\169\\n\")",
  "let f = \"λ\\\n  μ\n\\x00\"",
  "let \\\\type = \\\\λ ",
  "let f \"\\xC3\\\n \t\\169\" = \"é\\x00\\xf0\\159\\x98\\128\"",
  "let f = (#'\\xFF', \"\\\"\\'\\\\\\n\\r\\t\\b\")",
  "(* a (* b *) c *) let f = #1 \"origin.lem\"\n  4",
  "let _ = a >= b = if c then d else e"
] ++ ["**", "*", "div", "+", "-", "::", "@", "^", "=", "<", "IN", "MEM", "&&", "||", "-->"].map
  (fun op => "let f = x " ++ op ++ " if c then a else b")

public def negative : List String := [
  "", "(* nested (* comment *)", ";;", "let x = 1;;;;", "let x = 1 end", "let x = 1;",
  "module m = M", "module M = struct end", "module M = struct type t",
  "module M = struct let rec f x = x;; and g y = y end", "lemma p : forall x. x = ;; let x = 1",
  "open", "import {coq} A", "include ~{} `A`", "open {coq;} `m`", "import A `B`",
  "let {lean} f = x", "let rec f = x", "let f = x and g = y", "let _ = let rec f x = x in f",
  "type t = |", "type t = A of u -> v", "type t = <| |>", "val v : ''n",
  "val v : forall 'a . C 'a, => t", "val v : forall ''n . ''n < 2 => vec ''n",
  "instance forall ''n . D ''n => (C ''n) let x = 0 end", "val v : forall 'a . C 'a; => 'a",
  "class (C 'a) end", "instance (C t) end", "instance forall 'a. D t => (C 'a) let x = 0 end",
  "let inline lem_transform f = 0", "let lem_transform inline f = 0",
  "let (x as : y) = y", "let (x as , y) = x", "let (x as :, y) = x",
  "let (x : ,t) = x", "let x = (y : ,t)",
  "let f [| |] = 0", "let f [| a; b c |] = 0", "let (C + 0x2) = 3",
  "let x = if a then b", "let x = let f = g", "let x = f if a then b else c",
  "let x = match y with | z -> z", "let x = function end", "let x = fun -> x",
  "let x = [x | p]", "let x = {x | forall | true}", "let x = forall (a : t) . a",
  "let x = do M y <- act in y end", "let x = a.[n]", "let x = a.[1..]",
  "let x = a.[0].b", "let x = <| (a) = b |>", "let x = <| a = b with f = x |>",
  "let x = a >= if b then c else d", "let x = a >=+ b + fun x -> x",
  "let x = ( + )", "let x = (  *  )", "let x = (* *)", "let x = a ==> b",
  "let x = \"+\\q\"", "let x = \"\\255\"", "let x = \"unterminated", "let x = \"\\\nx\"",
  "let x = \"\\xFF\"", "let x = \"\\xC3\"", "let x = \"\\256\"", "let x = \"\\xG0\"",
  "let x = #'ab'", "let x = `a\nb`", "let x = #0\n", "let x = 1\r\n",
  "# 4611686018427387904\nlet x = 1", "let x = \"\\999\"",
  "declare hol target_rep function f = infix left_assoc 4611686018427387904 `x`",
  "indreln [r : forall 'a . C 'a;] rr : forall. true ==> r",
  "indreln [r : t; f : u;] rr : forall. true ==> r",
  "indreln [r : t]", "indreln [r : t check k;] r0 : forall. true ==> r",
  "declare hol target_rep function f = let g x = x", "declare {hol} target_rep type t = u",
  "declare hol target_rep function f (+) = true",
  "declare hol target_rep field f = infix left_assoc 0x1 `+`",
  "declare coq target_rep module M = `m`", "declare rename f = g", "lemma p = false"
]

#guard positive.all fun s => (parseFile s).isOk
#guard negative.all fun s => !(parseFile s).isOk

-- The byte reader works before source validation. Raw U+00FF and an
-- escaped 0xFF have different widths. A decimal escape consumes three digits.
#guard (Lexer.readStringBytes? "ÿ\\xFF\\2550\\x00").map (·.data.toList) ==
  some [0xc3, 0xbf, 0xff, 0xff, 0x30, 0]
#guard ["\"", "\\", "\\x", "\\xG0", "\\12", "\\256", "\\\nx"].all
  fun s => (Lexer.readStringBytes? s).isNone

private def stringPayload : Bool := Id.run do
  let .ok f := parseFile "let x = \"λ\\xC3\\\n \t\\169\\000\"" | return false
  let [d] := f.decls | return false
  let .value (.plain _ b) := d.val | return false
  let .lit (.str raw decoded) := b.body.val | return false
  return raw == "λ\\xC3\\169\\000" && Literal.stringBytes decoded == [0xce,0xbb,0xc3,0xa9,0] &&
    b.body.span.start.offset == 8 && b.body.span.stop.offset == f.source.utf8ByteSize

#guard stringPayload

private def recursiveFixture : Bool := Id.run do
  let .ok f := parseFile (include_str "Fixtures/let_rec.lem") | return false
  let [_, a, b] := f.decls | return false
  let .value (.recursive .all [counter]) := a.val | return false
  let .function n [_] := counter.head | return false
  let .cases (some _) [_, _] := counter.body.val | return false
  let .value (.recursive .all [fix]) := b.val | return false
  let .function m [_, _] := fix.head | return false
  let .letIn _ body := fix.body.val | return false
  return n.val == "counter" && m.val == "fix" && fix.annotation.isSome &&
    (body.val matches .ite ..) && f.imports.map (·.root.val) == ["Pervasives_extra"]

#guard recursiveFixture

private def scope : Bool := Id.run do
  let .ok f := parseFile "import A.B open C include import A.D open import `E`
    module X = struct import Y end let f x = A.B.x let (f x) = (x).a"
    | return false
  let [a,b] := f.imports | return false
  let [_,_,_,_,_,fn,v] := f.decls | return false
  let .value (.plain _ f1) := fn.val | return false
  let .value (.plain _ f2) := v.val | return false
  return a.rest.map (·.val) == ["B"] && b.rest.map (·.val) == ["D"] &&
    (f1.head matches .function ..) && (f2.head matches .value _) &&
    (f1.body.val matches .ident ⟨_, [_,_]⟩) && (f2.body.val matches .field ..)

#guard scope

private def grouping : Bool := Id.run do
  let .ok f := parseFile "type t = C and u = | C let x = a - b - f c ** d ** e"
    | return false
  let [ts,d] := f.decls | return false
  let .types [t,u] := ts.val | return false
  let .value (.plain _ b) := d.val | return false
  let .binop l op r := b.body.val | return false
  let .binop _ minus _ := l.val | return false
  let .binop app pow rr := r.val | return false
  let .binop _ pow2 _ := rr.val | return false
  return (t.body matches .abbrev _) && (u.body matches .variant _) &&
    op.val == "-" && minus.val == "-" && pow.val == "**" && pow2.val == "**" &&
    (app.val matches .app ..)

#guard grouping

private def locations : Bool := Id.run do
  let text := "(*λ*)\n# 71 \"a.lem\"\nlet x = \"é\";;"
  let .ok f := parseFileNamed "pre.lem" text | return false
  let [d] := f.decls | return false
  let .error diag := parseFileNamed "pre.lem" (text ++ "\nval y :") | return false
  let p := diag.span.start
  return f.source == text && d.span.start == ⟨"a.lem",20,71,1⟩ &&
    d.span.stop == ⟨"a.lem",32,71,13⟩ && p == ⟨"a.lem",42,72,8⟩ && diag.span.stop == p &&
    diag.message == "expected a type, found end of file"

#guard locations

-- After a preprocessor directive, columns count UTF-8 bytes from the
-- physical line start. Even discarded splice indentation occupies columns.
private def splicedLocations : Bool := Id.run do
  let .ok ts := Lexer.tokenize "" "#0 \"源\"\n\"λ\\\n \tμ\" x" | return false
  let [s,x,e] := ts.toList | return false
  return s.kind == .literal (.str "λμ" "λμ") && s.gap == .adjacent &&
    s.span == ⟨⟨"源",9,0,1⟩,⟨"源",19,1,6⟩⟩ && x.gap == .space &&
    x.span.start == ⟨"源",20,1,7⟩ && e.span.stop == ⟨"源",21,1,8⟩

#guard splicedLocations

private def faultAt (source message : String) (lo hi : Nat) : Bool :=
  match parseFile source with
  | .ok _ => false
  | .error d => d.span.start.offset == lo && d.span.stop.offset == hi && d.message == message

#guard faultAt ";; (*😀(*λ*)" "unterminated comment" 3 15
#guard faultAt "`λ\n" "unterminated backend name" 0 3
#guard faultAt "\"λ" "unterminated string literal" 0 3
#guard faultAt "\"😀\\q\"" "invalid string escape" 5 6
#guard faultAt "\"λ\\256\"" "string escape exceeds 255" 3 7
#guard faultAt "\"λ\\xFF\"" "string literal is not valid UTF-8" 0 8
#guard faultAt " #4611686018427387904\n" "line directive number exceeds the OCaml int range" 1 2
#guard faultAt ";; 😀" s!"invalid Lem token starting with {repr '😀'}" 3 7

end Silmaril.Logic.Lem.Surface.Tests
