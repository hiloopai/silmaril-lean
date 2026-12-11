module

import Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Decimal.Defs
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Check original Num and Num_extra declarations in the mathematical interpretation -/

open Silmaril.Logic.Lem Core Elaboration Library Library.Numbers
open Tests.Numbers (reals predicates)

private def link (t : Surface.Target) (fs : List Surface.File) :=
  Standard.linkFiles t fs (some predicates) (some (reals t))

private theorem link_eq (t : Surface.Target) (fs : List Surface.File) :
    link t fs = Standard.linkFiles t fs (some Standard.fullPredicates) (some (Standard.fullReals t)) := by
  rw [link, Tests.Numbers.predicates_eq, Tests.Numbers.reals_eq]

-- A partial replay can omit a selected power group and its dependents.
-- Isabelle's word powers do not use gen_pow.
private def omitted (t : Surface.Target) (keep : List String) (d : Surface.Decl) : Bool :=
  let i := d.span.start.line
  let gen := (366 ≤ i && i ≤ 381) || (t == .hol &&
    ((903 ≤ i && i ≤ 911) || (1096 ≤ i && i ≤ 1104) || i == 1895 || i == 1925))
  let rat := (1505 ≤ i && i ≤ 1520) || (1990 ≤ i && i ≤ 1993)
  let real := (1686 ≤ i && i ≤ 1703) || (2028 ≤ i && i ≤ 2031)
  (gen && !keep.contains "gen_pow_aux") || (rat && !keep.contains "rationalPowInteger") ||
    (real && !keep.contains "realPowInteger")

private def labels (t : Surface.Target) (owner : String) (f : Surface.File) :=
  f.decls.filterMap fun d => match d.val with
    | .claim .assertion ts name e =>
      if selected t ts then some ([owner, name.val], e.span.start.offset, e.span.stop.offset) else none
    | _ => none

-- Include the whole numerical prelude and its selected directives.
-- Retain just the downstream assertions for the chosen power groups.
private def powerTests := [1895, 1925, 1990, 1991, 1992, 1993, 2028, 2029, 2030, 2031]

private def recursions := [("gen_pow_aux", 367), ("rationalPowInteger", 1506), ("realPowInteger", 1687)]

private def powerSites {t r fs} (p : Standard.Prepared t) (d : DevelopmentWith r p.types fs)
    (keep : List String) : Check Unit := do
  let _ := Library.Adapter.sameScheme
  let verifyScheme (name : String) (s : Scheme) (ordinary : Bool) : Check Unit := do
    let key := ["Num", name]
    unless decide ((d.world.lookup key).map Sigma.fst = some s) do
      reject default s!"missing or mistyped {key}"
    if ordinary then
      unless (d.world.bodyAt key).isSome && (p.numbers.lookup key).isNone do
        reject default s!"expected a saved ordinary definition of {key}"
  let mut automatic := []
  if keep.contains "gen_pow_aux" then
    automatic := [("gen_pow_aux", 375)]
    let a : Ty 1 := .param 0
    let mul := a.arr (a.arr a)
    verifyScheme "gen_pow_aux" ⟨1, mul.arr (a.arr (a.arr (.arr .nat a)))⟩ false
    verifyScheme "gen_pow" ⟨1, a.arr (mul.arr (a.arr (.arr .nat a)))⟩ true
  let mut sites := []
  for (key, ty, line) in [("int32Pow", FixedTypes.int32, 905), ("int64Pow", FixedTypes.int64, 1098)] do
    if t == .isabelle || keep.contains "gen_pow_aux" then
      verifyScheme key ⟨0, power ty⟩ (t == .hol)
      if t == .isabelle then sites := sites ++ [(key, line)]
  for (kind, ty) in [("rational", Rational.ty), ("real", Printers.numTy "real")] do
    let signed := kind ++ "PowInteger"
    if keep.contains signed then
      let nat := kind ++ "PowNat"
      verifyScheme signed ⟨0, ty.arr (Scalar.integer.arr ty)⟩ false
      verifyScheme nat ⟨0, power ty⟩ true
      if t == .isabelle then
        automatic := automatic ++ [(signed, if kind == "rational" then 1511 else 1693)]
        sites := sites ++ [(nat, if kind == "rational" then 1515 else 1697)]
      else if kind == "real" then sites := sites ++ [(nat, 1699)]
  let names := ["int32Pow", "int64Pow", "rationalPowNat", "realPowNat"]
  let jobs := d.files.jobs
  let bodies := jobs.filterMap fun job => match job with
    | .install s ⟨span, .value (.recursive _ [_])⟩ pub =>
      if s.path == ["Num"] then some (span.start.line, pub) else none
    | _ => none
  let expected := recursions.filter (fun (k, _) => keep.contains k)
  for (k, _) in expected do
    unless (p.numbers.lookup ["Num", k]).isNone do
      reject default s!"recursive definition {k} shadowed by a primitive"
  unless bodies == expected.map (fun (k, line) => (line, {values := [k]})) do
    reject default "unexpected recursive power installations"
  let terminations := jobs.filterMap fun job => match job with
    | .install s ⟨span, .directive (.termination _ x true)⟩ pub =>
      if s.path == ["Num"] && pub == {} then some (x.root.val, span.start.line) else none
    | _ => none
  unless terminations == automatic do
    reject default s!"unexpected automatic termination requests {repr terminations}"
  let printers := jobs.filterMap fun job => match job with
    | .install s ⟨span, .directive (.termRep target .function x ..)⟩ pub =>
      if s.path == ["Num"] && target == t && names.contains x.root.val then
        some (x.root.val, span.start.line, pub == Printers.termSite x.root.val)
      else none
    | _ => none
  unless printers == sites.map (fun (k, line) => (k, line, true)) do
    reject default s!"unexpected selected power printers {repr printers}"

-- Recover the original casts and absolute values through the public
-- interface. They use the Ord and NumNegate factories, but do not call
-- the comparator field, structural equality or a mathematical real.
private def casts {t r fs} (p : Standard.Prepared t) (d : DevelopmentWith r p.types fs) : Check Unit := do
  let h := Numbers.Realizes.eq_types ⟨p.scalars, p.words⟩
  let rt := d.world.runtimeAt (d.files.extension.types_eq.trans h.symm)
  let get (name : String) (a b : Ty 0) : Check (@Val 0 (types p.types) Fin.elim0 (.arr a b)) := do
    let key := ["Num", name]
    unless (p.numbers.lookup key).isNone && (d.world.bodyAt key).isSome do
      reject default s!"expected ordinary definition {key}"
    let u ← d.exported ⟨⟨default, "Num"⟩, [⟨default, name⟩]⟩ (.arr a b)
    return @Term.value _ (types p.types) _ _ rt u.term Fin.elim0
  let a := FixedTypes.int32 (n := 0)
  let b := FixedTypes.int64 (n := 0)
  let f : Int → BitVec 32 ← get "int32FromInteger" Scalar.integer a
  let g : Int → BitVec 64 ← get "int64FromInteger" Scalar.integer b
  let f' : Int → BitVec 32 ← get "int32FromInt" Scalar.int a
  let g' : Int → BitVec 64 ← get "int64FromInt" Scalar.int b
  let up : BitVec 32 → BitVec 64 ← get "int64FromInt32" a b
  let down : BitVec 64 → BitVec 32 ← get "int32FromInt64" b a
  let abs32 : BitVec 32 → BitVec 32 ← get "int32Abs" a a
  let abs64 : BitVec 64 → BitVec 64 ← get "int64Abs" b b
  for n in [0, 31, 32, 63, 64, 96] do
    for sign in [-1, 1] do
      for offset in [-1, 0, 1] do
        let i := sign * (2 : Int)^n + offset
        let x := f i
        let y := g i
        unless x == BitVec.ofInt 32 i && y == BitVec.ofInt 64 i && f' i == x && g' i == y &&
            up x == x.signExtend 64 && down y == y.signExtend 32 &&
            abs32 x == x.abs && abs64 y == y.abs do
          reject default s!"incorrect word conversion at {i}"

-- The signed recursion checker validates the original guard and both
-- branches. Its integer recursion is executable even though the source
-- equality dictionary uses full predicate quantification.
private def rationalPowers {t r fs} (p : Standard.Prepared t) (d : DevelopmentWith r p.types fs) :
    Check Unit := do
  let rt := d.world.runtimeAt (d.files.extension.types_eq.trans p.rationals.eq_types.symm)
  let get (name : String) (i : Ty 0) :
      Check (@Val 0 (Rational.types p.types) Fin.elim0 (Rational.ty.arr (i.arr Rational.ty))) := do
    let ty := Rational.ty.arr (i.arr Rational.ty)
    let v ← d.exported ⟨⟨default, "Num"⟩, [⟨default, name⟩]⟩ ty
    return @Term.value _ (Rational.types p.types) _ _ rt v.term Fin.elim0
  let signed : Rat → Int → Rat ← get "rationalPowInteger" Scalar.integer
  let natural : Rat → Nat → Rat ← get "rationalPowNat" .nat
  for b in ([0, -1, 2, -(2 / 3), 5 / 7] : List Rat) do
    for n in List.range 9 do
      unless natural b n == b ^ n && signed b n == b ^ n && signed b (-(n : Int)) == (1 / b) ^ n do
        reject default s!"incorrect rational power at base {b} and exponent ±{n}"

private def extraSites {t r fs} (p : Standard.Prepared t) (d : DevelopmentWith r p.types fs)
    (extra : Surface.File) : Check Unit := do
  let _ := Library.Adapter.sameScheme
  let claims := d.claims.filter fun c => c.key.head? == some "Num_extra"
  let actual := claims.map fun c => (c.key, c.source.span.start.offset, c.source.span.stop.offset)
  unless extra.decls.length == 31 && actual == labels t "Num_extra" extra && claims.length == 2 do
    reject default s!"unexpected Num_extra assertion set ({claims.length})"
  let names := Tests.Numbers.extraPrimitives
  for x in names do
    let key := ["Num_extra", x]
    let some ty := Sites.unavailable .isabelle key | reject default s!"no expected scheme for {key}"
    let found := (d.world.lookup key).map Sigma.fst
    let expected : Option Scheme := if t == .isabelle then none else some ⟨0, ty⟩
    unless decide (found = expected) do reject default s!"unexpected Num_extra specification {key}"
  let jobs := d.files.jobs.filterMap fun job => match job with
    | .install s ⟨span, .value (.recursive _ [_])⟩ pub =>
      if s.path == ["Num_extra"] then
        some (span.start.line, pub == {values := ["integerOfStringHelper"]}) else none
    | .install s ⟨span, .directive (.termRep dst .function x ..)⟩ pub =>
      if s.path == ["Num_extra"] && dst == t then
        some (span.start.line, pub == Printers.termSite x.root.val) else none
    | .install s ⟨span, .directive (.termination _ _ true)⟩ pub =>
      if s.path == ["Num_extra"] then some (span.start.line, pub == {}) else none
    | .install s ⟨span, .spec x ..⟩ pub =>
      if s.path == ["Num_extra"] && t == .isabelle && names.contains x.val then
        let expected := (Sites.unavailable t (s.key x.val)).map (Sites.missingSite x.val)
        some (span.start.line, some pub == expected) else none
    | _ => none
  let lines := if t == .hol then [20, 45, 68, 73, 78] else [16, 45, 50, 66, 71, 76]
  unless jobs == lines.map (fun i => (i, true)) do
    reject default s!"unexpected Num_extra jobs {repr jobs}"

  let rt := d.world.runtimeAt (d.files.extension.types_eq.trans p.scalars.eq_types.symm)
  let get (x : String) (a : Ty 0) : Check (@Val 0 (Scalar.types p.types) Fin.elim0 (a.arr Scalar.integer)) := do
    let key := ["Num_extra", x]
    unless (p.numbers.lookup key).isNone && (d.world.bodyAt key).isSome do
      reject default s!"expected ordinary definition {key}"
    let v ← d.exported ⟨⟨default, "Num_extra"⟩, [⟨default, x⟩]⟩ (a.arr Scalar.integer)
    return @Term.value _ (Scalar.types p.types) _ _ rt v.term Fin.elim0
  let digit : UInt8 → Int ← get "integerOfChar" Scalar.char
  let helper : List UInt8 → Int ← get "integerOfStringHelper" (.list Scalar.char)
  let signed : List UInt8 → Int ← get "integerOfString" Scalar.string
  for n in List.range 256 do
    unless digit n.toUInt8 == Decimal.ofChar 0 n.toUInt8 do reject default s!"incorrect digit at {n}"
  for text in ["", "-", "4096", "-4096", "0123", "f?A1", "-f?A1", "--4", "12345678901234567890123456789"] do
    let bs := text.toUTF8.data.toList
    let expected := if t == .hol then Decimal.hol bs else Decimal.isabelle 0 bs
    unless helper bs == Decimal.helper 0 bs && signed bs == expected do
      reject default s!"incorrect Num_extra conversion of {repr text}"

private def checkNum (t : Surface.Target) (keep : List String) (bool cls num : Surface.File)
    (before rest : List Surface.File) (extra : Option Surface.File) :
    Check (Nat × Nat × Nat) :=
  let focus := keep.contains "--focus"
  let full := !focus && recursions.all (fun (k, _) => keep.contains k)
  let f := if full then num else
    {num with decls := num.decls.filter fun d =>
      !omitted t keep d && (!focus || d.span.start.line < 1753 || powerTests.contains d.span.start.line)}
  let fs := [bool, cls] ++ before ++ [f] ++ rest ++ extra.toList
  (link t fs).bind fun ⟨p, d⟩ => do
    unless d.separated do reject default "overlapping registry"
    let claims := d.claims.filter (fun c => c.key.head? == some "Num")
    let actual := claims.map fun c => (c.key, c.source.span.start.offset, c.source.span.stop.offset)
    let excluded := (if t == .hol && !keep.contains "gen_pow_aux" then 2 else 0) +
      (if keep.contains "rationalPowInteger" then 0 else 4) +
      (if keep.contains "realPowInteger" then 0 else 4)
    unless actual == labels t "Num" f && (labels t "Num" num).length == 367 &&
        claims.length + excluded == (if focus then powerTests.length else 367) do
      reject default s!"unexpected assertion set ({claims.length})"
    unless num.decls.length == 1428 do reject default "unexpected Num declaration count"
    powerSites p d keep
    if keep.contains "rationalPowInteger" then rationalPowers p d
    if focus then return (f.decls.length, claims.length, 0)
    let ops := (p.numbers.operations.filter (·.owner == "Num")).map (fun op => (op.key, op.ty))
    let scalars := (Scalar.externals.filter (fun e => e.key.head? == some "Num")).map (fun e => (e.key, e.ty))
    let specs := ops ++ scalars
    unless (specs.map Prod.fst).eraseDups.length == specs.length &&
        specs.length == (if t == .hol then 111 else 109) do
      reject default "unexpected primitive catalogue"
    for (key, ty) in specs do
      letI := Library.Adapter.sameScheme
      unless decide ((d.world.lookup key).map Sigma.fst = some ⟨0, ty⟩) do
        reject default s!"missing or mistyped {key}"
    if let some x := extra then extraSites p d x
    casts p d
    return (f.decls.length, claims.length, specs.length)

public def main (args : List String) : IO Unit := do
  let dir :: keep := args | throw (IO.userError "expected a pinned Lem library directory")
  let read (name : String) := do
    let path := System.FilePath.mk dir / name
    IO.ofExcept ((Surface.parseFileNamed name (← IO.FS.readFile path)).mapError toString)
  let bool ← read "bool.lem"
  let cls ← read "basic_classes.lem"
  let num ← read "num.lem"
  let mut before := []
  let mut rest := []
  let mut extra := none
  if keep.contains "--extra" || keep.contains "--full-imports" then
    before := [← read "function.lem", ← read "maybe.lem"]
    let ls ← read "list.lem"
    -- Keep the complete List prefix through the concat examples, and
    -- replicate with its printers for String.makeString. All imports
    -- and the other nine files are passed to the linker unchanged.
    let lists := if keep.contains "--full-imports" then ls else
      {ls with decls := ls.decls.filter fun d =>
        let i := d.span.start.line
        i < 372 || (593 ≤ i && i ≤ 602)}
    rest := [← read "tuple.lem", lists, ← read "string.lem", ← read "assert_extra.lem"]
    extra := some (← read "num_extra.lem")
    IO.println s!"Replay with {lists.decls.length}/{ls.decls.length} List declarations"
  let mut failed := false
  for t in [Surface.Target.hol, .isabelle] do
    match checkNum t keep bool cls num before rest extra with
    | .error e =>
      failed := true
      IO.eprintln s!"{repr t} {e}"
    | .ok (nodes, claims, prim) =>
      if keep.contains "--focus" then
        IO.println s!"{repr t} checked {nodes} Num nodes and {claims} downstream power assertions"
      else
        IO.println s!"{repr t} checked {nodes}/{num.decls.length} Num nodes, {claims}/367 assertions and {prim} primitive schemes"
        if let some x := extra then
          IO.println s!"{repr t} checked all {x.decls.length} Num_extra nodes, both assertion sites and the decimal exports"
  if failed then throw (IO.userError "Num replay failed")
