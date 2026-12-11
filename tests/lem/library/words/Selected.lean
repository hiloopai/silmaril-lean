module

import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Thms
meta import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Thms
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

/-- Materialize the transported obligations once. The certificate still
identifies exactly the result of the linker's full canonical lookup. -/
private def lookup {t ss} (d : Standard.Linked t ss)
    (os : List (Obligation (world d))) (eq : d.development.obligations = os) (k : Key) :
    Option (Shallow.NamedObligation d.development k) :=
  match h : os.find? (·.key == k) with
  | none => none
  | some o => some ⟨o, by rw [Build.obligation?, eq, h]⟩

private def fields := [["Machine_word","extract_concat_test"], ["Machine_word","update_test"]]

private def replay {ss} (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (l : Standard.linkSources .hol ss (profile := preset .hol) = .ok h)
    (r : Standard.linkSources .isabelle ss (profile := preset .isabelle) = .ok i) : IO Unit := do
  let hs := h.development.obligations
  let is := i.development.obligations
  let a := hs.map (·.key)
  let b := is.map (·.key)
  unless a.Nodup && b.Nodup do throw (IO.userError "duplicate claim key")
  let words := expected .hol h.source.inputs "Word"
  let machine := expected .hol h.source.inputs "Machine_word"
  let only := ["Machine_word","size_test"]
  unless words.length == 216 && machine.length == 50 &&
      expected .isabelle i.source.inputs "Word" == words &&
      expected .isabelle i.source.inputs "Machine_word" == only :: machine do
    throw (IO.userError "unexpected source selections")
  let keys := words ++ machine
  let root (k : Key) := k.head? == some "Word" || k.head? == some "Machine_word"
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
      for key in keys do
        let some x := lookup h hs rfl key | throw (IO.userError "missing HOL4 claim")
        let some y := lookup i is rfl key | throw (IO.userError "missing Isabelle claim")
        let ok := (compare? h i types ps x y).isSome
        unless ok == !fields.contains key do throw (IO.userError s!"unexpected comparison of {key}")
        IO.println s!"{String.intercalate "." key} {if ok then "paired" else "field"}"
      IO.println "Machine_word.size_test Isabelle-only"
    else throw (IO.userError "incompatible Num profiles")
  else throw (IO.userError "unexpected witness layouts")

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the pinned checkout")
  let names := ["bool","basic_classes","function","maybe","num","tuple","list","string","show","word","machine_word"]
  let ss ← names.mapM fun n => do
    let name := n ++ ".lem"
    return (name, ← IO.FS.readFile (System.FilePath.mk dir / "library" / name))
  match h : Standard.linkSources .hol ss (profile := preset .hol),
      i : Standard.linkSources .isabelle ss (profile := preset .isabelle) with
  | .ok l, .ok r => replay l r h i
  | .error e, _ | _, .error e => throw (IO.userError (toString e))
