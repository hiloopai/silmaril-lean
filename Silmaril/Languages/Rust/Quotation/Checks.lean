module

import Silmaril.Languages.Rust.Quotation.Defs
meta import Silmaril.Languages.Rust.Quotation.Defs
meta import Lean.Elab.GuardMsgs

namespace Silmaril.Languages.Rust.Quotation

open scoped Silmaril.Languages.Rust.Quotation

private def multiline : File := rust%[file| r#"
fn f() { let x = 1; (x) }
fn g() {}
"#]

example : multiline.span = ⟨0, 37⟩ := rfl
example : multiline.items.map (fun fn => (fn.name.text, fn.name.span)) =
    [("f", ⟨4, 5⟩), ("g", ⟨30, 31⟩)] := rfl
example : multiline.items.map (fun fn => fn.body.tail) =
    [some (.paren ⟨21, 24⟩ (.path ⟨22, 23⟩ ⟨⟨22, 23⟩, "x", false⟩ [])), none] := rfl

-- The raw-string fence can be longer than a Rust raw literal inside the quote.
private def macroItem : Decorated Item := rust%[item| r##"m!{r#"a\b"#}"##]

example : (match macroItem.value with
    | .macroItem item => item.invocation.payload.trees
    | _ => []) = [.leaf ⟨3, 11⟩ (.literal .rawString "r#\"a\\b\"#")] := rfl

-- Rust spellings and generated constructor names are independent of Lean locals.
example (Expr Span f x : Nat) :
    (fun _ : Nat => (rust%[expr| r#"f((x))"#] : Rust.Expr)) (Expr + Span + f + x) =
      .call ⟨0, 6⟩ (.path ⟨0, 1⟩ ⟨⟨0, 1⟩, "f", false⟩ [])
        [.paren ⟨2, 5⟩ (.path ⟨3, 4⟩ ⟨⟨3, 4⟩, "x", false⟩ [])] := rfl

example : (rust%[stmt| r#"let x = 1;"#] : Stmt) =
    .letBind ⟨0, 10⟩ ⟨⟨4, 5⟩, ⟨⟨4, 5⟩, "x", false⟩, .immutable⟩ none
      (.natLit ⟨8, 9⟩ "1") := rfl

example : (rust%[ty| r#"&[u8; 2]"#] : Ty) =
    .ref ⟨0, 8⟩ none .immutable (.array ⟨1, 8⟩ ⟨1, 2⟩
      (.path ⟨2, 4⟩ ⟨⟨2, 4⟩, "u8", false⟩ []) ⟨4, 5⟩ ⟨6, 7⟩ "2" ⟨7, 8⟩) := rfl

example : (rust%[pat| r#"Some(_, )"#] : Pattern) =
    .tupleStruct ⟨⟨0, 4⟩, "Some", false⟩ ⟨4, 5⟩ [.wildcard ⟨5, 6⟩] [⟨6, 7⟩] ⟨8, 9⟩ := rfl

example : (rust%[rangeExpr| r#"1..2"#] : RangeEnabledExpr) =
    .range ⟨some (.natLit ⟨0, 1⟩ "1"), ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩,
      some (.natLit ⟨3, 4⟩ "2")⟩ := rfl

/-- error: rust%[expr] group error at Rust bytes [4, 5) (related [3, 4)): mismatched closing delimiter -/
#guard_msgs in
example : Expr := rust%[expr| r#"fø(]"#]

/-- error: rust%[item] parse error at Rust bytes [10, 12): trailing input -/
#guard_msgs in
example : Decorated Item := rust%[item| r#"fn f() {} fn g() {}"#]

/-- error: rust%[stmt] parse error at Rust bytes [11, 14): trailing input -/
#guard_msgs in
example : Stmt := rust%[stmt| r#"let x = 1; let y = 2;"#]

/-- error: rust%[ty] parse error at Rust bytes [2, 3): trailing input -/
#guard_msgs in
example : Ty := rust%[ty| r#"u8, u16"#]

/-- error: rust%[pat] parse error at Rust bytes [2, 3): trailing input -/
#guard_msgs in
example : Pattern := rust%[pat| r#"x | y"#]

-- A block tail, a range in legacy mode, and ordinary addition are outside these productions.
/-- error: rust%[stmt] parse error at Rust bytes [0, 3): expected a statement (a block tail is an expression) -/
#guard_msgs in
example : Stmt := rust%[stmt| r#"f()"#]

/-- error: rust%[expr] parse error at Rust bytes [1, 2): trailing input -/
#guard_msgs in
example : Expr := rust%[expr| r#"1..2"#]

/-- error: rust%[expr] parse error at Rust bytes [4, 5): trailing input -/
#guard_msgs in
example : Expr := rust%[expr| r#"f(x)+1"#]

/-- error: rust%[rangeExpr] parse error at Rust bytes [4, 5): trailing input -/
#guard_msgs in
example : RangeEnabledExpr := rust%[rangeExpr| r#"1..2;"#]

/-- error: rust%[expr] expects a Lean raw string (r#"…"#) -/
#guard_msgs in
example : Expr := rust%[expr| "f()"]

end Silmaril.Languages.Rust.Quotation
