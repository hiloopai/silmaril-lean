module

public import Silmaril.Prelude.Bytes.Literal.Thms
public meta import Lean.Elab.Term
public meta import Silmaril.Prelude.Bytes.Literal.Defs
public meta import Silmaril.Prelude.Bytes.Defs
public meta import Silmaril.Prelude.Bytes.Elab.Defs

/-! # Scoped byte literal syntax (`b"..."`)

Open the scope with `open scoped Silmaril.ByteLiteral` to write concise byte literals with
a single user-visible escape layer:

```lean
open scoped Silmaril.ByteLiteral

def sample : ByteArray := b"\x00\xFF hello\x01"
def octets : List UInt8 := b"\x00\xFF hello\x01"
def kernel : Silmaril.KBytes := b"\x00\xFF hello\x01"
def wfKernel : {t : Silmaril.KBytes // t.wf = true} := b"\x00\xFF hello\x01"
```

## Parsing, escaping, and Lean lexer interaction

* The parser matches the non-reserved token `b` immediately adjacent (`noWs`) to a
  quoted string. Ordinary binders, applications such as `b "arg"`, and other scoped
  prefix notations such as `tag"arg"` retain their meanings.
* Lean's string lexer (`str`) lexes the quoted token and rejects malformed escapes such as
  `\x0`, `\xGG`, `\0`, and `\q` at parse time.
* The elaborator inspects the **raw source text** of the `str` token (never `decodeStrLit`)
  and passes it directly to the single checked frontend `Silmaril.ByteLiteral.parseRawLit`.
  This keeps `\xFF` (`[0xFF]`) distinct from raw Unicode `ÿ` (UTF-8 `[0xC3, 0xBF]`),
  supports `\"` (`0x22`), `\\` (`0x5C`), and exact two-hex-digit `\xHH`, and rejects Lean
  string escapes outside the byte-literal grammar (`\n`, `\r`, `\t`, `\'`, `\uHHHH`,
  string gaps `\<newline>`, and raw strings `r"..."`).

## Typed construction and partial types

* Concrete expected types `ByteArray`, `List UInt8`, `KBytes`, and `{t : KBytes // t.wf = true}`
  elaborate directly to their canonical representations (definitionally equal to
  `OfBytes.ofBytes`), so `KBytes` literals emit packed little-endian `leaf`/`node` trees
  directly for kernel reduction.
* Polymorphic or inferred contexts elaborate through `Silmaril.ByteLiteral.OfBytes.ofBytes`,
  defaulting unconstrained literals to `ByteArray` via `@[default_instance]`.
* Partial carriers whose byte domain is a proper subset of `List UInt8` have no `OfBytes`
  instance and are rejected by typeclass synthesis rather than receiving a blanket total
  constructor.
-/

@[expose] public section

namespace Silmaril.ByteLiteral

/-- Match the literal prefix while keeping `b` available as an identifier. -/
meta def byteLiteralPrefix : Lean.ParserDescr :=
  .nonReservedSymbol "b" (includeIdent := true)

/-- Scoped byte literal syntax `b"..."`. Active only when `open scoped Silmaril.ByteLiteral`
is in effect; does not reserve `b` as a keyword. -/
scoped syntax:max (name := byteLit) (priority := high) byteLiteralPrefix noWs str : term

section Elab

open Lean Elab Term Meta

/-- Direct `List UInt8` kernel expression for concrete bytes. -/
meta def mkByteListExpr (bs : List UInt8) : Expr :=
  let u8 := Lean.mkConst ``UInt8
  let ofNat := Lean.mkConst ``UInt8.ofNat
  let nil := mkApp (Lean.mkConst ``List.nil [0]) u8
  let cons := Lean.mkConst ``List.cons [0]
  bs.foldr (init := nil) fun b acc =>
    mkApp3 cons u8 (mkApp ofNat (mkRawNatLit b.toNat)) acc

/-- Direct `ByteArray` expression `ByteArray.mk (Array.mk bs)`. -/
meta def mkByteArrayExpr (bs : List UInt8) : Expr :=
  mkApp (Lean.mkConst ``ByteArray.mk)
    (mkApp2 (Lean.mkConst ``Array.mk [0]) (Lean.mkConst ``UInt8) (mkByteListExpr bs))

/-- Direct canonical packed `KBytes` tree (4 KiB chunks), definitionally equal to
`KBytes.ofList bs`. -/
meta def mkKBytesExpr (bs : List UInt8) : Expr :=
  let ba : ByteArray := ByteArray.mk ⟨bs⟩
  let c := KBytes.defaultChunkSize
  let lits := (KBytes.Elab.chunksOf ba c).map mkNatLit
  (KBytes.Elab.treeExpr c lits 0 lits.size ba.size).1

/-- Predicate `fun t : KBytes => t.wf = true` for `{t : KBytes // t.wf = true}`. -/
meta def kbytesWfPredExpr : Expr :=
  .lam `t (Lean.mkConst ``KBytes)
    (mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool)
      (mkApp (Lean.mkConst ``KBytes.wf) (.bvar 0))
      (Lean.mkConst ``Bool.true))
    .default

/-- Direct `{t : KBytes // t.wf = true}` expression `⟨tree, rfl⟩`. -/
meta def mkWfKBytesExpr (bs : List UInt8) : Expr :=
  let tree := mkKBytesExpr bs
  let refl := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  mkApp4 (Lean.mkConst ``Subtype.mk [1]) (Lean.mkConst ``KBytes) kbytesWfPredExpr tree refl

/-- Elaborate decoded bytes in the expected carrier, using `OfBytes` when the carrier
is inferred or supplied by a typeclass instance. -/
meta def elabBytes (bs : List UInt8) (expectedType? : Option Expr) : TermElabM Expr := do
  if let some expTy := expectedType? then
    let expTy ← instantiateMVars expTy
    if !expTy.hasExprMVar then
      let ty ← withReducible (whnf expTy)
      if ty.isConstOf ``ByteArray then
        return mkByteArrayExpr bs
      else if ty.isAppOfArity ``List 1 && ty.appArg!.isConstOf ``UInt8 then
        return mkByteListExpr bs
      else if ty.isConstOf ``KBytes then
        return mkKBytesExpr bs
      else if ty.isAppOfArity ``Subtype 2 && ty.appFn!.appArg!.isConstOf ``KBytes then
        let wfTy := mkApp2 (Lean.mkConst ``Subtype [1]) (Lean.mkConst ``KBytes) kbytesWfPredExpr
        if ← withReducible (isDefEq ty wfTy) then
          return mkWfKBytesExpr bs
  let listStx ← Term.exprToSyntax (mkByteListExpr bs)
  elabTerm (← `(Silmaril.ByteLiteral.OfBytes.ofBytes $listStx)) expectedType?

/-- Elaborator for scoped `b"..."` byte literals. Reuses `Silmaril.ByteLiteral.parseRawLit`
as the single checked frontend and constructs canonical typed terms. -/
@[term_elab byteLit]
meta def elabByteLit : TermElab := fun stx expectedType? => do
  let lit := stx[1]
  let raw ← match lit with
    | .node _ _ #[.atom _ raw] => pure raw
    | .atom _ raw => pure raw
    | _ => throwUnsupportedSyntax
  let bs ← match Silmaril.ByteLiteral.parseRawLit raw with
    | .ok bs => pure bs
    | .error err => throwErrorAt lit "{err.message}"
  withRef lit <| elabBytes bs expectedType?

end Elab

end Silmaril.ByteLiteral
