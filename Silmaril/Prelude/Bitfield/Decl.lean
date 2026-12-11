module

public import Silmaril.Prelude.Bitfield.Thms

/-! # Ordered declarations of standard-width words

Entries run from the least to the most significant bit. `x @ i` is a flag,
`x : i + n` a field and `_ : i + n` a reserved span. A field can list
named codes in braces. The generated Value type still admits every n-bit code.
-/

public section

namespace Silmaril.Bitfield

open Lean

syntax bitCode := ident " = " num
declare_syntax_cat bitEntry
syntax ident " @ " num : bitEntry
syntax ident " : " num " + " num (" {" bitCode,* "}")? : bitEntry
syntax "_" " : " num " + " num : bitEntry

syntax "bitset_decl " ident " : " num " {" bitEntry,* "}" : command

private meta def child (parent : Ident) (name : Name) : Ident :=
  mkIdentFrom parent (parent.getId ++ name)

macro_rules
  | `(bitset_decl $ty:ident : $width:num { $entries:bitEntry,* }) => do
    let w := width.getNat
    let uint ← match w with
      | 8 => `(UInt8)
      | 16 => `(UInt16)
      | 32 => `(UInt32)
      | 64 => `(UInt64)
      | _ => Macro.throwErrorAt width "expected width 8, 16, 32 or 64"
    let mut cmds := #[← `(command| structure $ty where
      bits : BitVec $width
      deriving DecidableEq, Repr)]
    let toWord := child ty `toWord
    let ofWord := child ty `ofWord
    cmds := cmds.push (← `(command| def $toWord (x : $ty) : $uint := Native.word x.bits))
    cmds := cmds.push (← `(command| def $ofWord (x : $uint) : $ty := ⟨Native.bits x⟩))
    cmds := cmds.push (← `(command|
      @[simp] theorem $(child ty `to_ofWord) (x : $uint) : $toWord ($ofWord x) = x := rfl))
    cmds := cmds.push (← `(command|
      @[simp] theorem $(child ty `of_toWord) (x : $ty) : $ofWord ($toWord x) = x := rfl))
    let mut spans := #[]
    let mut next := 0
    let mut names := []
    for entry in entries.getElems do
      let (id?, lo, size, flag, codes) ← match entry with
        | `(bitEntry| _ : $i:num + $n:num) => pure (none, i, n, false, #[])
        | `(bitEntry| $id:ident @ $i:num) => pure (some id, i, quote 1, true, #[])
        | `(bitEntry| $id:ident : $i:num + $n:num) => pure (some id, i, n, false, #[])
        | `(bitEntry| $id:ident : $i:num + $n:num { $cs:bitCode,* }) =>
          pure (some id, i, n, false, cs.getElems)
        | _ => Macro.throwUnsupported
      unless size.getNat > 0 && lo.getNat + size.getNat ≤ w do
        Macro.throwErrorAt entry "empty or out-of-bounds span"
      unless lo.getNat == next do
        Macro.throwErrorAt entry s!"expected span starting at bit {next}"
      next := lo.getNat + size.getNat
      let role ← match id? with
        | none => `(Role.reserved)
        | some id => `(Role.named $(quote id.getId.toString))
      spans := spans.push (← `(Span.mk $role $lo $size))
      if let some id := id? then
        if names.contains id.getId then
          Macro.throwErrorAt id "duplicate field name"
        names := id.getId :: names
        let getter := child ty id.getId
        let setter := child getter `set
        let law := child getter `get_set
        let range := child getter `range
        cmds := cmds.push (← `(command|
          def $range : Slice $width $size := ⟨$lo, by decide, by decide⟩))
        if flag then
          cmds := cmds.push (← `(command| def $getter (x : $ty) : Bool := x.bits.getLsbD $lo))
          cmds := cmds.push (← `(command|
            def $setter (x : $ty) (v : Bool) : $ty := ⟨Slice.write $range x.bits (BitVec.ofBool v)⟩))
          cmds := cmds.push (← `(command|
            @[simp] theorem $law (x : $ty) (v : Bool) : $getter ($setter x v) = v :=
              Slice.flag_write $range x.bits v))
        else
          let valTy := child getter `Value
          cmds := cmds.push (← `(command| structure $valTy where
            bits : BitVec $size
            deriving DecidableEq, Repr))
          cmds := cmds.push (← `(command|
            def $getter (x : $ty) : $valTy := ⟨Slice.read $range x.bits⟩))
          cmds := cmds.push (← `(command|
            def $setter (x : $ty) (v : $valTy) : $ty := ⟨Slice.write $range x.bits v.bits⟩))
          cmds := cmds.push (← `(command|
            @[simp] theorem $law (x : $ty) (v : $valTy) : $getter ($setter x v) = v :=
              congrArg $(child valTy `mk) (Slice.read_write $range x.bits v.bits)))
          for code in codes do
            let `(bitCode| $key:ident = $k:num) := code | Macro.throwUnsupported
            unless k.getNat < 2 ^ size.getNat do
              Macro.throwErrorAt k "code does not fit field"
            let c := child valTy key.getId
            cmds := cmds.push (← `(command|
              def $c : $valTy := ⟨BitVec.ofNatLT $k (by decide)⟩))
    unless next == w do
      Macro.throwErrorAt ty s!"missing coverage starting at bit {next}"
    let layout := child ty `layout
    let reserved := child ty `reserved
    cmds := cmds.push (← `(command|
      def $layout : Layout $width := ⟨[$spans,*], by decide⟩))
    cmds := cmds.push (← `(command|
      def $reserved (x : $ty) : BitVec $width := x.bits &&& Layout.reservedMask $layout))
    return mkNullNode (cmds.map (·.raw))

/-- A table-only description. Gaps are marked unlisted. The same kernel
    partition check applies as for a declaration. -/
macro "bit_layout% " width:num " {" entries:bitEntry,* "}" : term => do
  let mut spans := #[]
  let mut next := 0
  let mut names := []
  for entry in entries.getElems do
    let (id?, lo, size) ← match entry with
      | `(bitEntry| _ : $i:num + $n:num) => pure (none, i, n)
      | `(bitEntry| $id:ident @ $i:num) => pure (some id, i, quote 1)
      | `(bitEntry| $id:ident : $i:num + $n:num) => pure (some id, i, n)
      | _ => Macro.throwErrorAt entry "named codes require a bitset declaration"
    if lo.getNat < next || size.getNat == 0 || lo.getNat + size.getNat > width.getNat then
      Macro.throwErrorAt entry "overlapping, empty or out-of-bounds span"
    if next < lo.getNat then
      spans := spans.push (← `(Span.mk Role.unlisted $(quote next) $(quote (lo.getNat - next))))
    next := lo.getNat + size.getNat
    let mut role ← `(Role.reserved)
    if let some id := id? then
      if names.contains id.getId then
        Macro.throwErrorAt id "duplicate field name"
      names := id.getId :: names
      role ← `(Role.named $(quote id.getId.toString))
    spans := spans.push (← `(Span.mk $role $lo $size))
  if next < width.getNat then
    spans := spans.push (← `(Span.mk Role.unlisted $(quote next) $(quote (width.getNat - next))))
  `((⟨[$spans,*], by decide⟩ : Layout $width))

end Silmaril.Bitfield
