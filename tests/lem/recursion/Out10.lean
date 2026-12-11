module

import Lean.Data.Json
import Silmaril.Logic.Lem.Recursion.Examples.Out10.Targets
import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Thms
meta import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Examples.Out10.Checked
import Silmaril.Logic.Lem.Recursion.Spine.Search.Site
meta import Silmaril.Logic.Lem.Recursion.Spine.Search.Site
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

/-! # Replay the unmodified Out10 closure without forcing a full quantifier -/

open Silmaril.Logic.Lem Core Elaboration Recursion.Examples.Out10
open Library.Lists.Inline.Check (resolve)

private abbrev wit : Ty 0 := Indreln.Source.Adapter.named ["Out10"] "reduce_witness"
private abbrev ctx := tm.arr (tm.arr (tm.arr (wit.arr wit)))

private def witnesses {t fs} {p : Standard.Prepared t} (r : Refutation p fs) : Option Bool := do
  let b := r.development
  let w := b.world
  let _ := w.types
  let ⟨z, cap⟩ ← r.site.capture?
  let pred ← resolve w (key "reduce") reduction
  let _ := r.site.capture_step pred cap
  let _ := (r.site.exact z pred).noSelector (r.site.noTotal z)
  let _ := (r.site.exact z pred).targets
  let _ := cap.targets
  let _ := cap.refutes
  let some R := p.results? | none
  let codec := (b.files.extension.types_eq.symm ▸ R : Indreln.Source.Adapter.Results w.types)
  let make ← resolve w (key "ax_app_witness") (str.arr (tm.arr (tm.arr wit)))
  let l ← resolve w (key "ctx_app_fun_witness") ctx
  let g ← resolve w (key "ctx_app_arg_witness") ctx
  let chk ← resolve w (key "reduce_check") (wit.arr (Indreln.Source.Adapter.maybeTy (tm.prod tm)))
  let check (v : Val Fin.elim0 wit) : Option (Value w.types × Value w.types) :=
    (codec.maybeAt Fin.elim0 (tm.prod tm)).symm (chk.value Fin.elim0 v)
  let _ := termEq (Site.scalars (b := b)) r.site.old r.site.constructors.layout
  let x := byte (b := b) 120
  let y := byte (b := b) 121
  let a := variableOf z x
  let u := lambda z x (variableOf z y)
  let arg := lambda z y a
  let src := applyTerm z (lambda z x arg) u
  let dst := lambda z y u
  let base := make.value Fin.elim0 x arg u
  return substitute z u x (lambda z x a) == lambda z x a &&
    substitute z u x (applyTerm z a (variableOf z y)) == applyTerm z u (variableOf z y) &&
    check base == some (src, dst) &&
    check (l.value Fin.elim0 src a dst base) == some (applyTerm z src a, applyTerm z dst a) &&
    check (g.value Fin.elim0 u src dst base) == some (applyTerm z u src, applyTerm z u dst) &&
    (check (g.value Fin.elim0 u src u base)).isNone &&
    (check (g.value Fin.elim0 a src dst base)).isNone &&
    (check (make.value Fin.elim0 x arg a)).isNone

/-- Recheck in the original predecessor, where the new names are still
fresh. In the third rule the second premise alone drops the value guard. -/
private def clauses {t fs} {p : Standard.Prepared t} (r : Refutation p fs) : Check Unit := do
  let b := r.development
  let some ⟨q, _⟩ := Recursion.Spine.Search.Site.find? (key "reduce") b.files |
    reject default "missing reduction installation"
  let .relations ts ms [ax, l, g] := q.decl.val | reject default "different relation job"
  unless (inspect t q.before q.scope q.decl).isOk do reject q.decl.span "cannot recheck original job"
  for rs in [[ax,l], [ax,g,l], [ax,l,{g with premise := l.premise}]] do
    let d : Surface.Decl := ⟨q.decl.span, .relations ts ms rs⟩
    unless (Indreln.Source.Adapter.checkBatch t q.before q.scope d (publication q.scope d)).isOk do
      reject q.decl.span "altered rules should still type-check"
    if (inspect t q.before q.scope d).isOk then reject q.decl.span "accepted altered reduction rules"

private def verify {t fs} {p : Standard.Prepared t} (r : Refutation p fs) : Check Lean.Json := do
  let b := r.development
  let a := r.site
  let _ := a.written
  let _ := Written.hol4 a Silmaril.Logic.HOL4.FromLem.Family.generated
  let _ := Written.isabelle a
  let rd := Written.bundle p
  let counts := (CrossTarget.Scheduled.sites b.files).filterMap fun z =>
    if (rd.install (z.through.rules_eq.symm.trans b.files.extension.rules_eq)
        (z.through.types_eq.symm.trans b.files.extension.types_eq) z.install).isSome then
      some (z.scope.path, z.decl.span.start.line, (Reconstruction.Whole.operands z.decl.val).length)
    else none
  unless counts == [(["Out10"], 29, 1), (["Out10"], 38, 9)] do
    reject a.loc "the substitution and all three reduction premises and six arguments must align"
  let _ := a.realized
  let _ := r.absent
  unless a.loc.start.line == 38 && a.recursive.loc.start.line == 29 && b.order.length == 18 &&
      a.pub.values == ["reduce", "reduce_check", "ax_app_witness", "ctx_app_fun_witness", "ctx_app_arg_witness"] &&
      a.clauses.length == 3 && b.separated do reject a.loc "wrong Out10 sites or symbols"
  unless witnesses r == some true do reject a.loc "incorrect substitution or witness result"
  clauses r
  let hooks := (adapter p).hooks
  let client ← parseSources [("client.lem","open import Out10\nlet ok (x : var) = reduce_check (ax_app_witness x (T_var x) (T_lam x (T_var x)))")]
  unless (linkAfter hooks b client).toOption.any (fun v => (site? p v).isSome) do
    reject default "cannot use the exported witness or retain the refutation"
  for fn in ["eval", "Out10.eval"] do
    let bad ← parseSources [("bad.lem","open import Out10\nlet unused (x : term) : term = " ++ fn ++ " x")]
    if (linkAfter hooks b bad).isOk then reject default "accepted unavailable eval"
  return .mkObj [("files", Lean.toJson (b.order.map (·.filename))), ("jobs", Lean.toJson b.files.jobs.length),
    ("readings", Lean.toJson counts), ("exports", Lean.toJson a.pub.values),
    ("refuted", .str "Out10.eval"), ("capturesValue", .bool true)]

private def test (t : Surface.Target) (fs : List Surface.File) : Check Lean.Json :=
  (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
    (linkRefuted p fs).bind verify

public def main (args : List String) : IO Unit := do
  let dir :: paths := args | throw (IO.userError "expected a Lem checkout and relative paths")
  let files ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readFile (System.FilePath.mk dir / p))
  let fs ← IO.ofExcept (parseSources files)
  let h := Task.spawn fun _ => test .hol fs
  let i := Task.spawn fun _ => test .isabelle fs
  IO.println (Lean.Json.mkObj [("hol", ← IO.ofExcept h.get), ("isabelle", ← IO.ofExcept i.get)]).compress
