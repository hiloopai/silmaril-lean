module

import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Trees
meta import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Trees
import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.OperatorLaws
meta import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.OperatorLaws
import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Thms
meta import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Thms
import Silmaril.Logic.Lem.Surface.Lexer.Defs
meta import Silmaril.Logic.Lem.Surface.Lexer.Defs

/-! Compare the actual selected obligations of the two independent
eleven-file links. No mathematical supply is evaluated. -/

open Silmaril.Logic.Lem Elaboration CrossTarget Library.Word Agreement.Selected

private def preset (t : Surface.Target) : Standard.Profile t :=
  { Tests.Standard.mathematical t with words? := some Tests.Words.release }

private theorem profile_eq (t : Surface.Target) :
    preset t = { Standard.mathematical t with words? := some Configuration.release } := by
  unfold preset
  rw [Tests.Standard.mathematical_eq t, Tests.Words.release_eq]

private def expected (t : Surface.Target) (fs : List Surface.File) (owner : String) : List Key :=
  fs.flatMap fun f => if moduleName f != some owner then [] else f.decls.filterMap fun d => do
    let .claim _ _ x _ := d.val | none
    guard (active t d.val)
    return [owner,x.val]

private def literals (ss : Sources) : List Nat :=
  (ss.flatMap fun (path,text) =>
    (((Surface.Lexer.tokenize path text).toOption.getD #[]).toList.filterMap fun x =>
      match x.kind with | .literal (.num _ n) => some n | _ => none)).eraseDups

private def fields := [["Machine_word","extract_concat_test"], ["Machine_word","update_test"]]

open Schemas.Printed in
private def machineRows {ss t} (d : Standard.Linked t ss) (c : Schemas.Linked.Certificate d)
    (rd : Observations.Reader d) (path : String) : IO Unit := do
  let rows := (← IO.FS.lines path).toList.map (·.splitOn " ")
  let n := if t == .hol then 50 else 51
  unless rows.length == n do throw (IO.userError "unexpected Machine_word count")
  let _ ← IO.ofExcept (Machine.check d c rd rows)
  let tab := Machine.table d c
  let row := fun k => rows.find? (fun xs => xs[3]? == some k)
  let rejectedTrue := fun k xs =>
    match Machine.decode d tab k xs with
    | some p => Machine.value d c p.val && (Machine.match? d c rd tab k xs).isNone
    | none => false
  for (k, z) in [("extract_concat_test", 1234#16), ("update_test", 1106#16)] do
    let some xs := row k | throw (IO.userError k)
    let some m := Machine.match? d c rd tab k xs | throw (IO.userError k)
    let q := m.source.claim
    unless (Machine.pair? d c rd (Directives.Linker.beta q.term) (Machine.reduced d m.printed)).isSome &&
        (Observations.field? d rd q z).isSome do throw (IO.userError s!"unmatched printed field operands at {k}")
  -- On identical operands signed and unsigned strict order have the
  -- same result. Preserve the operands and change the entire relation.
  let name := "signedLess_test_3"
  let some xs := row name | throw (IO.userError name)
  let op := Machine.orderName (t == .isabelle)
  let wrong := String.intercalate " " (op .unsignedLess)
  let bad := ((String.intercalate " " xs).replace (String.intercalate " " (op .signedLess)) wrong).splitOn " "
  unless rejectedTrue name bad do
    throw (IO.userError "confused signed and unsigned order")
  -- Both field equations are true and have the same relation and width.
  -- Substituting the other proposition changes both operand values.
  let expected := "update_test"
  let some xs := row "extract_concat_test" | throw (IO.userError "missing extraction")
  let bad := xs.map (fun x => if x == "extract_concat_test" then expected else x)
  unless rejectedTrue expected bad do
    throw (IO.userError "accepted different field operands")
  IO.println s!"{if t == .hol then "hol" else "isa"} matched {n} Machine_word propositions and rejected two true substitutes"

open Schemas.Printed in
private def readback {ss t} (d : Standard.Linked t ss) (c : Schemas.Linked.Certificate d)
    (path : String) (machine : Option String) : IO Unit := do
  let rows := (← IO.FS.lines path).toList.map (·.splitOn " ")
  unless rows.length == 216 do throw (IO.userError "expected all 216 Word claims")
  let assertions := rows.take 211
  let some C := Schemas.Linked.ctors? d c.shapes | throw (IO.userError "missing constructors")
  let some es := Observations.imports? d | throw (IO.userError "missing word methods")
  let rd := Observations.get d es
  let _ ← IO.ofExcept (Assertions.check d c C rd assertions)
  for (a, xs) in Schemas.laws.zip (rows.drop 211) do
    unless (decode (t == .isabelle) a xs).isSome do throw (IO.userError s!"unmatched {a.name}")
  -- Both strict comparisons on equal operands are false. Their negations
  -- are true, so agreement of final truth values cannot detect this edit.
  let changes := [("bitSequence_test12", "bitSeqLess", "bitSeqGreater"),
    ("int64_bittest1", "word64", "word32"),
    ("bitSequence_test5", if t == .hol then "BIT2" else "num.Bit0", if t == .hol then "BIT1" else "num.Bit1")]
  for (k, old, wrong) in changes do
    let some row := assertions.find? (fun xs => xs[3]? == some k) | throw (IO.userError s!"missing {k}")
    let bad := row.map (fun x => if x == old then wrong else x)
    if bad == row || (Assertions.match? d c C (Assertions.retained t assertions) rd (Assertions.roles d c) k bad).isSome then
      throw (IO.userError s!"undetected edit of {k}")
  IO.println s!"{if t == .hol then "hol" else "isa"} matched all 216 stored Word propositions and rejected three changes"

  if let some file := machine then machineRows d c rd file

private def equations {ss t} (d : Standard.Linked t ss) (file machine : Option String) : IO Unit := do
  let some c := Schemas.Linked.verify? d | throw (IO.userError "unverified Word methods or equations")
  if let some path := file then readback d c path machine
  let some ops := Schemas.Linked.Operators.check? d c
    | throw (IO.userError "unverified Word arithmetic")
  let div := ops.binary (.division .quot)
  let rem := ops.binary (.division .rem)
  let deps := [Schemas.Linked.Operators.binaryKey, ["Num", "integerDiv"], ["Num", "integerMod"]]
  unless (Schemas.Reduction.matches? d deps (Schemas.mono div.symbol) (Schemas.mono rem.symbol)).isNone do
    throw (IO.userError "confused quotient with remainder")
  let noExponent : Schemas.Closed (world d).frag Schemas.Linked.Operators.powTy := .lam (.lam (.var 1))
  unless (Schemas.Reduction.matches? d [Schemas.Linked.Operators.unaryKey]
      (Schemas.mono ops.power.symbol) noExponent).isNone do
    throw (IO.userError "accepted power that ignores the exponent")
  let e := c.exports
  let some rs := Schemas.lookup d Schemas.Linked.sizeKey ⟨0, Schemas.Linked.sizeTy⟩
    | throw (IO.userError "missing resizeBitSeq")
  let bad : Schemas.Closed (world d).frag Schemas.Linked.sizeTy := .lam (.lam (.var 0))
  unless (Schemas.Reduction.matches? d Schemas.Linked.sizeDeps (Schemas.mono rs) bad).isNone do
    throw (IO.userError "accepted a resize that ignores the requested width")
  unless (ToIsabelle.Tuple.compareMatrix (world d).symbolEq
      (Schemas.form d (Schemas.matrix e .integer)) (Schemas.form d (Schemas.matrix e .unbounded))).isNone do
    throw (IO.userError "confused the two inverse equations on integers")

private def operands {ss t} (d : Standard.Linked t ss) : IO Unit := do
  let some atom := Observations.prepare? d | throw (IO.userError "missing comparison methods")
  let v := Observations.visit d (fun r => Observations.machine? d r <|> atom r)
  for (k,z) in fields.zip [1234#16,1106#16] do
    let some q := d.development.claim? k | throw (IO.userError "missing field assertion")
    let es := (ToHOL.refs q.term).foldl (fun xs r => v xs 40 r) []
    let rd := Observations.get d es
    unless (Observations.field? d rd q z).isSome &&
        (Observations.field? d rd q (z+1)).isNone do
      throw (IO.userError s!"unexpected operands at {k}")

private def trees {ss} (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (types : (world h).types = (world i).types) (t : Table (world h) (world i)) : IO Unit := do
  let lhs := Schemas.Linked.definitionKeys h
  let rhs := Schemas.Linked.definitionKeys i
  unless lhs.length == 72 && lhs.eraseDups.length == 72 && lhs.all (·.head? == some "Word") &&
      rhs == lhs ++ [["Machine_word", "wordToHex"]] do
    throw (IO.userError "unexpected ordinary definition inventory")
  let _ ← IO.ofExcept ((Schemas.Linked.definitions h i types t).mapError toString)
  unless Schemas.Linked.readable h 96 && Schemas.Linked.readable i 96 do
    throw (IO.userError "missing original claim tree")
  IO.println "paired 72 original Word definitions and read 266 HOL4 and 267 Isabelle word claims"

private def replay (files : List String) {ss} (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (l : Standard.linkSources .hol ss (profile := preset .hol) = .ok h)
    (r : Standard.linkSources .isabelle ss (profile := preset .isabelle) = .ok i) : IO Unit := do
  let hs := h.development.obligations
  let is := i.development.obligations
  let a := hs.map (·.key)
  let b := is.map (·.key)
  unless Schemas.Linked.complete h && Schemas.Linked.complete i do
    throw (IO.userError "duplicate key or uncovered word claim")
  let words := expected .hol h.source.inputs "Word"
  let machine := expected .hol h.source.inputs "Machine_word"
  let only := ["Machine_word","size_test"]
  unless words.length == 216 && machine.length == 50 &&
      expected .isabelle i.source.inputs "Word" == words &&
      expected .isabelle i.source.inputs "Machine_word" == only :: machine do
    throw (IO.userError "unexpected source selections")
  let keys := words ++ machine
  let root := Schemas.Linked.wordKey
  unless a.filter root == keys && b.filter root == words ++ only :: machine do
    throw (IO.userError "unexpected linked word obligations")
  if ls : h.prepared.layouts.isEmpty && i.prepared.layouts.isEmpty then
    have layouts : h.prepared.layouts = i.prepared.layouts := by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at ls
      exact ls.1.trans ls.2.symm
    if on : h.prepared.reals?.isSome = i.prepared.reals?.isSome then
      let types := linked_types_eq l r layouts (by rfl)
      let base := basis h i types (size_eq h i l r rfl) on (literals ss)
      let some inj := Injection.pair? h i types base.pairs | throw (IO.userError "wordFromNatural")
      let some u := Table.withDigits? h i types base | throw (IO.userError "boolListFromNatural")
      let deps := ((hs.filter (fun q => root q.key)).flatMap fun o => uses _ o.sentence.body).eraseDups
      let ps := (Table.mk (Injection.natural.key :: u.keep) (inj.val :: u.pairs)).load types deps
      trees h i types ps
      equations h files[0]? files[2]?
      equations i files[1]? files[3]?
      let _ ← IO.ofExcept ((Schemas.methods ps.pairs).mapError toString)
      let normalized := ["Word","bitSeqFromBoolList_nothing"]
      let some a := lookup h hs rfl normalized | throw (IO.userError "missing null lemma")
      let some b := lookup i is rfl normalized | throw (IO.userError "missing null lemma")
      unless (Compound.sentence? ps.pairs types a.claim.sentence b.claim.sentence).isNone &&
          (null? types [] a.claim.sentence b.claim.sentence).isNone do
        throw (IO.userError "unchecked null expansion")
      let _ ← IO.ofExcept ((Agreement.Selected.check h i types ps
        (keys.filter (!fields.contains ·))).mapError toString)
      unless (hs.filter Observations.selected).length == 261 && (is.filter Observations.selected).length == 262 do
        throw (IO.userError "unexpected closed assertion counts")
      match l : Observations.verify h, r : Observations.verify i with
      | .error e, _ | _, .error e => throw (IO.userError (toString e))
      | .ok _, .ok _ =>
        for key in fields do
          let some x := lookup h hs rfl key | throw (IO.userError "missing HOL4 claim")
          let some y := lookup i is rfl key | throw (IO.userError "missing Isabelle claim")
          if (compare? h i types ps x y).isSome then throw (IO.userError s!"unexpected unrestricted match {key}")
          if hx : Observations.selected x.claim ∧ Observations.selected y.claim then
            let m := Observations.matched h i types (by rw [l]; rfl) (by rw [r]; rfl) x y hx.1 hx.2
            unless m.left.claim.key == key && m.right.claim.key == key do
              throw (IO.userError "missing closed assertion comparison")
          else throw (IO.userError "unselected field claim")
      operands h
      operands i
      for key in keys do
        let kind := if fields.contains key then "field" else if normalized == key then "inline" else "paired"
        let closed := (hs.find? (·.key == key)).any Observations.selected
        IO.println s!"{String.intercalate "." key} {kind} {if closed then "true" else "lemma true"}"
      IO.println "Machine_word.size_test Isabelle-only true"
    else throw (IO.userError "incompatible Num profiles")
  else throw (IO.userError "unexpected witness layouts")

public def main (args : List String) : IO Unit := do
  let dir :: files := args | throw (IO.userError "expected the pinned checkout")
  unless [0, 2, 4].contains files.length do throw (IO.userError "expected both HOL4 and Isabelle readbacks")
  let names := ["bool","basic_classes","function","maybe","num","tuple","list","string","show","word","machine_word"]
  let ss ← names.mapM fun n => do
    let name := n ++ ".lem"
    return (name, ← IO.FS.readFile (System.FilePath.mk dir / "library" / name))
  match h : Standard.linkSources .hol ss (profile := preset .hol),
      i : Standard.linkSources .isabelle ss (profile := preset .isabelle) with
  | .ok l, .ok r => replay files l r h i
  | .error e, _ | _, .error e => throw (IO.userError (toString e))
