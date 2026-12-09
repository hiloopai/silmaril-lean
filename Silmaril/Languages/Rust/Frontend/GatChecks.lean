module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.Gat.Defs
meta import Silmaril.Languages.Rust.Grammar.Gat.Defs
import Silmaril.Languages.Rust.Grammar.Gat.Thms
import Silmaril.Languages.Rust.Grammar.AssociatedItem.Thms
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Source.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Frontend.Items

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def decl := "#[allow(dead_code)] trait Family<X> where X: Copy { #![allow(dead_code)] #[allow(dead_code)] type Out<'a, Y: Copy, const N: usize>: Copy where Self: 'a, Y: 'a; fn witness(); }"
private def assign := "impl<X> Family<X> for S<X> where X: Copy { #[allow(dead_code)] type Out<'a, Y: Copy, const N: usize>=&'a Y where Self: 'a, Y: 'a; fn witness() {} }"

private def byte (n : Nat) : Span := ⟨n,n+1⟩
private def idAt (n : Nat) (s : String) : Ident := ⟨⟨n,n+s.utf8ByteSize⟩, s, false⟩
private def leaf (n : Nat) (s : String) : TokenTree := .leaf (idAt n s).span (.word s)
private def ty (n : Nat) (s : String) : Ty := .path (idAt n s).span (idAt n s) []
private def life (n : Nat) : Lifetime := ⟨⟨n,n+2⟩,"a"⟩
private def bound (n : Nat) : GenericBound :=
  .trait ⟨⟨n,n+4⟩, none, none, ⟨⟨⟨n,n+4⟩, none, ⟨.ident (idAt n "Copy"), none⟩, []⟩,
    [leaf n "Copy"]⟩⟩
private def copy (n : Nat) : BoundsClause GenericBound := ⟨⟨n,n+6⟩, byte n, [⟨bound (n+2), none⟩]⟩
private def allowAttr (n : Nat) (inner : Bool := false) : Attribute :=
  let op := n + (if inner then 2 else 1)
  ⟨⟨n,op+18⟩, byte n, if inner then .inner (byte (n+1)) else .outer, byte op, byte (op+17), none,
    ⟨⟨op+1,op+6⟩, none, ⟨⟨op+1,op+6⟩, "allow"⟩, []⟩,
    .delimited .paren (byte (op+6)) (byte (op+16)) [leaf (op+7) "dead_code"]⟩
private def headerParams (n : Nat) : GenericParams :=
  ⟨⟨n,n+3⟩, byte n, [⟨.type (byte (n+1)) (idAt (n+1) "X") none, none⟩], byte (n+2)⟩
private def headerWhere (n : Nat) : WhereClause :=
  ⟨⟨n,n+13⟩, ⟨n,n+5⟩, [⟨.type ⟨n+6,n+13⟩ ⟨ty (n+6) "X", [leaf (n+6) "X"]⟩ (copy (n+7)), none⟩]⟩
private def gatParams (n : Nat) : GenericParams :=
  ⟨⟨n,n+29⟩, byte n,
    [⟨.lifetime ⟨n+1,n+3⟩ (life (n+1)) none, some (byte (n+3))⟩,
     ⟨.type ⟨n+5,n+12⟩ (idAt (n+5) "Y") (some (copy (n+6))), some (byte (n+12))⟩,
     ⟨.const ⟨n+14,n+28⟩ ⟨n+14,n+19⟩ (idAt (n+20) "N") (byte (n+21))
        ⟨ty (n+23) "usize", [leaf (n+23) "usize"]⟩, none⟩], byte (n+28)⟩
private def gatWhere (n : Nat) : WhereClause :=
  let lbound := fun c => (⟨⟨c,c+4⟩, byte c, [⟨.lifetime (life (c+2)), none⟩]⟩ : BoundsClause GenericBound)
  let selfSpan : Span := ⟨n+6,n+10⟩
  let selfTy := Ty.sourcePath ⟨selfSpan, none, ⟨.keyword selfSpan .selfType, none⟩, []⟩
  ⟨⟨n,n+21⟩, ⟨n,n+5⟩,
    [⟨.type ⟨n+6,n+14⟩ ⟨selfTy, [leaf (n+6) "Self"]⟩ (lbound (n+10)), some (byte (n+14))⟩,
     ⟨.type ⟨n+16,n+21⟩ ⟨ty (n+16) "Y", [leaf (n+16) "Y"]⟩ (lbound (n+17)), none⟩]⟩
private def fnHead (n : Nat) : AssociatedFnHeader :=
  ⟨⟨n,n+2⟩, idAt (n+3) "witness", byte (n+10), byte (n+11), [], none⟩

private def expectedDecl : Decorated GatItem :=
  ⟨⟨[allowAttr 0], none⟩, .traitItem ⟨20,25⟩ ⟨idAt 26 "Family", some (headerParams 32), some (headerWhere 36)⟩
    ⟨byte 50, byte 174, [allowAttr 52 true],
      [⟨⟨[allowAttr 73], none⟩, .gat ⟨⟨93,97⟩, idAt 98 "Out", gatParams 101,
        .required (some (copy 130)) (some (gatWhere 137)) (byte 158)⟩⟩,
       ⟨⟨[], none⟩, .ordinary (.function ⟨⟨160,173⟩, fnHead 160, .declaration (byte 172)⟩)⟩]⟩⟩
private def expectedAssign : Decorated GatItem :=
  ⟨⟨[], none⟩, .implItem ⟨0,4⟩
    ⟨some (headerParams 4), ⟨.path ⟨8,17⟩ (idAt 8 "Family") [ty 15 "X"], ⟨18,21⟩⟩,
      .path ⟨22,26⟩ (idAt 22 "S") [ty 24 "X"], some (headerWhere 27)⟩
    ⟨byte 41, byte 146, [],
      [⟨⟨[allowAttr 43], none⟩, .gat ⟨⟨63,67⟩, idAt 68 "Out", gatParams 71,
        .assigned (byte 100) (.ref ⟨101,106⟩ (some (life 102)) .immutable (ty 105 "Y"))
          (some (gatWhere 107)) (byte 128)⟩⟩,
       ⟨⟨[], none⟩, .ordinary (.function ⟨⟨130,145⟩, fnHead 130,
         .definition (byte 143) (byte 144) ⟨⟨143,145⟩, [], none⟩⟩)⟩]⟩⟩

example : parseGatItem decl = .ok expectedDecl := by cbv
example : parseGatItem assign = .ok expectedAssign := by cbv

private def sourcePrefix (s : String) := do
  let g ← group (← lex s)
  parseGatItemPrefix g.eofByte g.trees

example : sourcePrefix (decl ++ " Next") = .ok (expectedDecl, [leaf 176 "Next"]) := by cbv
example : sourcePrefix (assign ++ " Next") = .ok (expectedAssign, [leaf 148 "Next"]) := by cbv

private def issue (s : String) : Option (String × Span) :=
  match parseGatItem s with
  | .error d => some (d.message, d.span)
  | .ok _ => none

example : issue (assign ++ " Next") = some ("expected end of input", ⟨148,152⟩) := by cbv
example : issue "impl T for S { type A<U> ; fn later() {} }" = some ("expected =", byte 25) := by cbv
example : issue "impl T for S { type A<U>==u8; fn later() {} }" = some ("expected =", byte 24) := by cbv
example : issue "impl T for S { type A<U>=; fn later() {} }" = some ("expected identifier", byte 25) := by cbv
example : issue "impl T for S { type A<U>=u8 } Next" = some ("expected ;", ⟨28,28⟩) := by cbv
example : issue "trait T { type A<U> } Next" = some ("expected ;", ⟨20,20⟩) := by cbv
example : (issue "trait T { type A<U=Z>; fn later(); }").isSome = true := by cbv
example : (issue "impl T for S { type A<U> where U: Copy = U; }").isSome = true := by cbv
example : (issue "trait T { type A<U> = U; }").isSome = true := by cbv
example : (issue "impl S { type A<U> = U; }").isSome = true := by cbv
example : (parseGatItem "trait T { r#type!{} type A<> where; type B; }").isOk = true := by cbv
example : (Frontend.parseItemFile decl).isOk = false := by cbv
example : (Frontend.parseItemFile assign).isOk = false := by cbv

#print axioms parseAssociated_entries_iff
#print axioms parseGatMemberPrefix_iff
#print axioms parseGatBodyPrefix_iff

end Silmaril.Languages.Rust.Grammar
