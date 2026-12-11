module

import Silmaril.Logic.Lem.Indreln.Source.Chain.Thms
import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Indreln.Source.Chain.Thms
meta import Silmaril.Logic.Lem.Standard.Thms

/-! # Two different orders of recursive and earlier children -/

namespace Silmaril.Logic.Lem.Indreln.Source.Chain.Tests

open Elaboration

private def input := "
  indreln [P : bool -> bool witness type W; check pc;]
  p : forall x. true ==> P x
  indreln [Q : list bool -> bool witness type V; check qc;]
  nil : forall. true ==> Q []
  and lhs : forall x. Q [] && P x ==> Q [x]
  and rhs : forall x. P x && Q [] ==> Q [x]
  let a = lhs_witness true nil_witness (p_witness true)
  let b = rhs_witness false (p_witness false) nil_witness
  let badLeft = lhs_witness true a (p_witness true)
  let badRight = rhs_witness false (p_witness true) nil_witness
  let answers = [qc a; qc b; qc badLeft; qc badRight]"

private def read (t : Surface.Target) (src : String) : Check (List (Option (List Bool))) :=
  (Surface.parseFileNamed "a.lem" src).bind fun f =>
  (Chain.check f 0 2).bind fun c =>
  (Standard.linkFiles t [c.file]).bind fun ⟨p, d⟩ => do
    let some R := p.results? | reject default "missing result carriers"
    let a := Core.Ty.list .bool (n := 0)
    let some ⟨s, v⟩ := d.world.lookup ["A", "answers"] | reject default "missing results"
    if h : s = ⟨0, .list (Adapter.maybeTy a)⟩ then
      let vs := d.world.runtimeAt d.files.extension.types_eq ⟨0, .list (Adapter.maybeTy a)⟩ (h ▸ v) Fin.elim0
      return List.map (R.maybeAt Fin.elim0 a).symm vs
    else reject default "wrong result type"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (read t input).toOption == some [some [true], some [false], none, none]

-- An unbatched witnessed dependency must not silently lose its child.
#guard !(Standard.linkSources .hol [("a.lem", (input.splitOn "let a").headD "")]).isOk

#guard [("true ==> P", "Q [] ==> P"), ("Q [] && P x", "P (P x)"),
  ("==> P x", "==> Q [x]"), ("check pc;", "check pc; rows : input -> list W"),
  ("indreln [Q", "let pause = true indreln [Q"), ("Q [] && P x", "pc x")].all fun (a,b) =>
    !(read .hol (input.replace a b)).isOk

end Silmaril.Logic.Lem.Indreln.Source.Chain.Tests
