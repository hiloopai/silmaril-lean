module

import Silmaril.Languages.Rust.Frontend.Defs
import Silmaril.Languages.Rust.Frontend.Items
meta import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Extern statements through the ordinary Rust function and block parsers -/

namespace Silmaril.Languages.Rust.Frontend

#guard match parseFile "fn outer() { unsafe extern { fn f<'a>(_: &'a u8) where 'a: 'static; } let x = (); x } fn next() {}" with
  | .ok ⟨_, [outer, following]⟩ =>
    match outer.body.stmts, outer.body.tail with
    | [.externBlock [] block, .letBind letSpan _ none _], some (.path tail _ []) =>
      match block.items with
      | [⟨_, [], none, .function header, semi, none⟩] =>
        semi == ⟨66, 67⟩ && block.span == ⟨13, 69⟩ && letSpan == ⟨70, 81⟩ &&
        tail == ⟨82, 83⟩ && following.span == ⟨86, 98⟩ &&
        match header.lifetimeParams, header.lifetimeWhere with
        | some ⟨opening, [⟨⟨[], binder, none⟩, none⟩], closing⟩,
          some ⟨whereSpan, [⟨⟨subject, ⟨colon, [⟨bound, none⟩]⟩⟩, none⟩]⟩ =>
          opening == ⟨33, 34⟩ && binder.span == ⟨34, 36⟩ && closing == ⟨36, 37⟩ &&
          whereSpan == ⟨49, 54⟩ && subject.span == ⟨55, 57⟩ &&
          colon == ⟨57, 58⟩ && bound.span == ⟨59, 66⟩ && bound.spelling == "static"
        | _, _ => false
      | _ => false
    | _, _ => false
  | _ => false

#guard match parseFile "fn f() { unsafe extern {} let x = (); (); x } fn g() {}" with
  | .ok ⟨_, [first, following]⟩ =>
    match first.body.stmts, first.body.tail with
    | [.externBlock [] block, .letBind letSpan name none (.unit value), .exprSemi statement (.unit unit)],
        some (.path tail result []) =>
      block.span == ⟨9, 25⟩ && block.unsafeSpan == ⟨9, 15⟩ && block.externSpan == ⟨16, 22⟩ &&
      block.openBrace == ⟨23, 24⟩ && block.closeBrace == ⟨24, 25⟩ && block.abi.isNone &&
      block.members.isEmpty && letSpan == ⟨26, 37⟩ && name.name.text == "x" && value == ⟨34, 36⟩ &&
      statement == ⟨38, 41⟩ && unit == ⟨38, 40⟩ && tail == ⟨42, 43⟩ && result.text == "x" &&
      first.body.span == ⟨7, 45⟩ && following.span == ⟨46, 55⟩
    | _, _ => false
  | _ => false

#guard match parseFile "/*é*/ fn f() { #[a] unsafe extern r#\"C\"# { #![b] pub safe fn g(); m!{} }; () }" with
  | .ok ⟨_, [item]⟩ =>
    match item.body.stmts, item.body.tail with
    | [stmt@(.externBlock [attr] block), .empty semi], some (.unit tail) =>
      match block.abi, block.innerAttrs, block.members with
      | some abi, [inner], [.declaration f, .macroInvocation m] =>
        stmt.span == ⟨21, 73⟩ && abi.spelling == "r#\"C\"#" && abi.span == ⟨35, 41⟩ &&
        attr.span == ⟨16, 20⟩ && attr.path.head.spelling == "a" &&
        inner.span == ⟨44, 49⟩ && inner.path.head.spelling == "b" &&
        f.visibility == some (.pub ⟨50, 53⟩) && f.span == ⟨54, 66⟩ &&
        (match f.safety with | some (.safe span) => span == ⟨54, 58⟩ | _ => false) &&
        m.invocation.path.head.spelling == "m" && m.span == ⟨67, 71⟩ &&
        semi == ⟨73, 74⟩ && tail == ⟨75, 77⟩
      | _, _, _ => false
    | _, _ => false
  | _ => false

#guard match parseItemFile
    "mod m { fn f() { { unsafe extern { unsafe static mut X: u8; } () }; () } struct Tail; } struct End;" with
  | .ok ⟨_, _, [⟨_, .modItem m⟩, ⟨_, .structItem ending⟩]⟩ =>
    match m.body with
    | .inline _ _ _ [⟨_, .fnItem f⟩, ⟨_, .structItem following⟩] =>
      match f.body.stmts, f.body.tail with
      | [.exprSemi span (.block inner)], some (.unit outerTail) =>
        match inner.stmts, inner.tail with
        | [.externBlock [] block], some (.unit innerTail) =>
          span == ⟨17, 67⟩ && inner.span == ⟨17, 66⟩ && block.span == ⟨19, 61⟩ &&
          block.openBrace == ⟨33, 34⟩ && block.closeBrace == ⟨60, 61⟩ &&
          (match block.members with
            | [.declaration ⟨_, _, some (.«unsafe» safety), .static keyword (some mutSpan) name _ _, semi, _⟩] =>
              safety == ⟨35, 41⟩ && keyword == ⟨42, 48⟩ && mutSpan == ⟨49, 52⟩ &&
              name.text == "X" && semi == ⟨58, 59⟩
            | _ => false) &&
          innerTail == ⟨62, 64⟩ && outerTail == ⟨68, 70⟩ &&
          following.span == ⟨73, 85⟩ && ending.span == ⟨88, 99⟩
        | _, _ => false
      | _, _ => false
    | _ => false
  | _ => false

#guard match parseFile "fn f() { let x = (); (); /// é\n unsafe extern {} x }" with
  | .ok ⟨_, [item]⟩ =>
    match item.body.stmts, item.body.tail with
    | [.letBind .., .exprSemi .., .externBlock [attr] _], some (.path _ name []) =>
      attr.path.head.spelling == "doc" && attr.span == ⟨25, 31⟩ && name.text == "x"
    | _, _ => false
  | _ => false

#guard match parseFile "fn f() { unsafe extern { fn g(#[a] _: u8, #[b] ...); } let x = (); x }" with
  | .ok ⟨_, [item]⟩ =>
    match item.body.stmts, item.body.tail with
    | [.externBlock [] block, .letBind letSpan _ none _], some (.path tail _ []) =>
      match block.members with
      | [.declaration ⟨_, _, _, .function header, _, _⟩] =>
        match header.params, header.variadic with
        | [⟨span, .wildcard _, _, _, some comma, [a]⟩], some marker =>
          span == ⟨35, 40⟩ && comma == ⟨40, 41⟩ && a.span == ⟨30, 34⟩ &&
          marker.span == ⟨47, 50⟩ && marker.binder.isNone && marker.commaSpan.isNone &&
          (marker.outerAttrs.any fun b => b.span == ⟨42, 46⟩ && b.path.head.spelling == "b") &&
          letSpan == ⟨55, 66⟩ && tail == ⟨67, 68⟩
        | _, _ => false
      | _ => false
    | _, _ => false
  | _ => false

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match parseFile source with
  | .error e => some (e.phase, e.code, e.span)
  | .ok _ => none

#guard issue "fn f() { unsafe extern \"C\" } fn g() {}" == some (.parse, .expected, ⟨27, 27⟩)
#guard issue "fn f() { unsafe extern { fn g() } let x = (); x }" == some (.parse, .expected, ⟨32, 32⟩)

#guard match issue "fn f(){unsafe extern {" with
  | some (.group, .unclosedGroup, _) => true
  | _ => false

#guard [
    "fn f() { pub(crate) unsafe extern {} }", "fn f() { safe extern {} }",
    "fn f() { extern \"C\" {} }", "fn f() { unsafe extern () }",
    "fn f() { let x = unsafe extern {}; }", "fn f() { sink(unsafe extern {}); }",
    "fn f() { (unsafe extern {}) }", "fn f() { r#unsafe extern {} }",
    "fn f() { unsafe extern { type T; } }", "fn f() { unsafe extern {} fn local() {} }",
    "fn f() { unsafe extern \"C\" fn local() {} }", "fn f() { extern crate core; }",
    "fn f() { #![a] unsafe extern {} }",
    "fn f() { #[a] let x = (); x }"].all fun source => (issue source).any (·.1 == .parse)

#guard match parseExpr "unsafe extern {}" with
  | .error e => e.phase == .parse
  | .ok _ => false

#guard match parseFile "fn f() { let r#unsafe = (); r#unsafe }" with
  | .ok ⟨_, [f]⟩ =>
    match f.body.stmts, f.body.tail with
    | [.letBind _ binder none _], some (.path _ name []) => binder.name.raw && name.raw
    | _, _ => false
  | _ => false

end Silmaril.Languages.Rust.Frontend
