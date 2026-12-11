module

import Silmaril.Logic.Lem.Indreln.Examples.Checkers
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Indreln.Examples.Checkers

/-! # Witness field order in the original OCaml Light input and its imports -/

open Silmaril.Logic.Lem Indreln.Source.Adapter

private abbrev caml := ["Caml_typedef"]
private abbrev ty (x : String) : Core.Ty 0 := named caml x

-- The order is that of the quantified variables, even in EB_pc and EB_tr.
private def expected : List (List (Core.Ty 0)) :=
  [[], [ty "value_name", ty "typescheme"], [ty "constr_name", ty "typeconstr"],
   [.list (ty "typexpr"), ty "constr_name", ty "type_params_opt", ty "typeconstr"],
   [ty "typeconstr_name", .nat], [ty "type_params_opt", ty "typeconstr_name", ty "typexpr"],
   [.list (ty "field_name"), ty "typeconstr_name", .nat],
   [ty "field_name", ty "type_params_opt", ty "typeconstr_name", ty "typexpr"], [.nat, ty "typexpr"]]

private def layout : Layout :=
  ⟨1, ⟨expected.length, fun j =>
    let ts := expected.get j
    ⟨0, ⟨ts.length, ts.get⟩, 0, Fin.elim0⟩⟩, 0⟩

private def casesEB := [
  ("type_param", "tv", "tv"), ("value_name", "vn", "vn"),
  ("const_constr_name", "cc", "cn"), ("constr_name", "pc", "cn"),
  ("opaque_typeconstr_name", "td", "tcn"), ("trans_typeconstr_name", "ta", "tcn"),
  ("record_typeconstr_name", "tr", "tcn"), ("record_field_name", "fn", "fn"), ("location", "l", "l")]

private def read {t ss} (d : Standard.Linked t ss) (key : Elaboration.Key) (a : Core.Ty 0) :
    Except String (@Core.Val 0 d.prepared.types Fin.elim0 a) := do
  let w := d.development.world
  let some ⟨s, c⟩ := w.lookup key | throw s!"missing {key}"
  if h : s = ⟨0, a⟩ then return w.runtimeAt d.development.files.extension.types_eq _ (h ▸ c) Fin.elim0
  else throw s!"wrong scheme for {key}"

private def tagged {t} (P : Standard.Prepared t) (key : Elaboration.Key)
    (a : Core.Ty 0) (x : @Core.Val 0 P.types Fin.elim0 a) : Bool := Id.run do
  let some ⟨g, i, c⟩ := P.groups.lookupCtor rfl key | return false
  let some args := Datatype.Adapter.arguments? (g.law.head i) a | return false
  let b := g.focus i c args.sizes args.args
  let y : @Core.Val 0 P.types Fin.elim0 b.self := cast (congrArg (@Core.Val 0 P.types Fin.elim0) args.subst_eq.symm) x
  return b.law.test b.index b.sizes (b.params Fin.elim0) b.tag (cast (b.self_carrier Fin.elim0) y)

-- These are leaves with literal true guards. No predicate or symbolic
-- equality is evaluated. Exercise the values installed under the source keys.
private def observe {t ss} (d : Standard.Linked t ss) : Except String Unit := do
  let some R := d.prepared.results? | throw "missing Maybe carrier"
  let W := ty "JdomEBwitness"
  let pair := Core.Ty.prod (ty "environment_binding") (ty "name")
  let chk ← read d (caml ++ ["JdomEBcheck"]) (.arr W (maybeTy pair))
  unless casesEB.length == expected.length do throw "missing case"
  for ((suffix, eb, name), ts) in casesEB.zip expected do
    let c ← read d (caml ++ ["JdomEB_" ++ suffix ++ "_witness"]) (Core.Ty.arrows ts.get W)
    let v :=
      letI := d.prepared.types
      Core.Curried.uncurry Fin.elim0 ts.get W c (fun j => ((ts.get j).denote Fin.elim0).point)
    let some (x, y) := (R.maybeAt Fin.elim0 pair).symm (chk v) | throw ("rejected " ++ suffix)
    unless tagged d.prepared (caml ++ ["EB_" ++ eb]) (ty "environment_binding") x &&
        tagged d.prepared (caml ++ ["Name_" ++ name]) (ty "name") y do throw ("wrong head for " ++ suffix)

private def validate {t ss} (d : Standard.Linked t ss) : Except String Unit := do
  let some R := d.prepared.results? | throw "missing result carrier"
  let b := named ["A"] "binding" (n := 0)
  let yes ← read d ["A", "yes"] (maybeTy b)
  let no ← read d ["A", "no"] (maybeTy b)
  let payload ← read d ["A", "payload"] (.arr b .bool)
  unless ((R.maybeAt Fin.elim0 b).symm yes).any payload &&
      ((R.maybeAt Fin.elim0 b).symm no).isNone do throw "incorrect guard evaluation"

private def examples (t : Surface.Target) : IO Unit := do
  let some f := Indreln.Examples.Checkers.input.val.head? | throw (IO.userError "missing fixture")
  let src := f.source
  let run (s : String) := Standard.linkSources t [("a.lem", s)] (profile := Tests.Standard.mathematical t)
  let client := "
    let yes = chk (pair_witness true (Bit true))
    let no = chk (pair_witness false (Bit true))
    val payload : binding -> bool
    let payload v = match v with Pair (Bit x) flag -> x | Empty -> false end"
  match run (src ++ client) with
  | .error e => throw (IO.userError (toString e))
  | .ok d =>
    IO.ofExcept (validate d)
    -- Both orders typecheck, but the selected nominal tree fixes a single order.
    let swap := src.replace "forall flag x" "forall x flag"
    unless (run swap).isOk do throw (IO.userError "reordered source did not link")
    match d.prepared.start [("a.lem", swap)] with
    | .ok _ => throw (IO.userError "accepted a stale witness layout")
    | .error e => unless e.message.contains "unrealized" do throw (IO.userError (toString e))
  let missing := src.replace "Pair x flag" "Unknown x flag"
  let later := (src.replace "Pair x flag" "later x flag") ++ "\nlet later x flag = Pair x flag"
  let mode := src.replace "check chk;" "check chk; rows : input -> list W"
  for (text, reason) in [(missing, "unbound value"), (later, "unbound value"), (mode, "argument equality")] do
    match run text with
    | .ok _ => throw (IO.userError "accepted an unsupported request or a nonlexical value")
    | .error e => unless e.message.contains reason do throw (IO.userError (toString e))
  if (Standard.linkSources t [("a.lem", src)]).isOk then
    throw (IO.userError "accepted nominal predicate without a full model")

private theorem here {d : Surface.Decl} {ds : List Surface.Decl} (h : d ∈ ds) :
    Elaboration.Occurs d.val caml ds caml := by
  induction h with
  | head => cases d; exact .head
  | tail _ _ ih => exact .tail ih

private def certificate {t ss} (d : Standard.Linked t ss) :
    Option (PLift (∃ ts r rules, r.name.val = "JdomEB" ∧ rules.length = 9 ∧
      Elaboration.InSources d.source.inputs caml (.relations ts [r] rules) ∧
      Realized d.development.world caml [r] rules)) :=
  match hf : d.source.inputs.head? with
  | none => none
  | some f =>
    if hn : Elaboration.moduleName f = some "Caml_typedef" then
      f.decls.attach.findSome? fun site =>
        match hd : site.val.val with
        | .relations ts [r] rules =>
          if h : r.name.val = "JdomEB" ∧ rules.length = 9 ∧ Elaboration.selected t ts then
            have hit : Elaboration.InSources d.source.inputs caml (.relations ts [r] rules) :=
              ⟨f, List.mem_of_head? hf, _, hn, hd ▸ here site.property⟩
            some ⟨ts, r, rules, h.1, h.2.1, hit, d.relations hit h.2.2⟩
          else none
        | _ => none
    else none

private def check (t : Surface.Target) (fs : List Surface.File) (focus : Elaboration.Sources) : IO Unit := do
  match Standard.prepare t fs (profile := Tests.Standard.mathematical t) with
  | .error e => throw (IO.userError (toString e))
  | .ok p =>
    unless fs.length == 18 && p.layouts.length == 38 do
      throw (IO.userError "expected Caml_typedef and 17 imports with 38 witness heads")
    unless (p.layouts.lookup (nullary caml "JdomEBwitness")).any (fun r => r.layout == layout) do
      throw (IO.userError "wrong JdomEB layout")
    match p.start focus with
    | .error e => throw (IO.userError (toString e))
    | .ok d =>
      unless (certificate d).isSome do throw (IO.userError "missing active JdomEB occurrence")
      IO.ofExcept <| observe d

public def main (paths : List String) : IO Unit := do
  let slice :: root :: imports := paths | throw (IO.userError "expected focused and original files")
  let ss ← imports.mapM fun (p : String) => do return (p, ← IO.FS.readFile p)
  let fs ← IO.ofExcept <| Elaboration.parseSources ((root, ← IO.FS.readFile root) :: ss)
  let focus := (root, ← IO.FS.readFile slice) :: ss
  for t in [Surface.Target.hol, .isabelle] do
    examples t
    check t fs focus
  IO.println "Both targets prepared 18 unchanged files and checked nine JdomEB witness constructors on the focused link."
