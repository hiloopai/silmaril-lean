module

import Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap.Thms
meta import Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap.Thms

/-! # The supply is local to one qualified declaration -/

namespace Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap
open Core Elaboration

private def texts {ss} (_ : Parsed ss) := ss
private def file := "manual/display43.lem"
private def text := ((texts display).headD ("", "")).2
private def accepts (t : Surface.Target) (src : String) :=
  (link t [(file, src)]).isOk

private def imported (t : Surface.Target) : Bool := Id.run do
  let .ok d := link t [("use.lem", "import Display43 module M = Display43
    val keep : M.map bool nat -> M.map bool nat
    let keep x = x"), (file, text)] | return false
  let b := d.source.development
  let a : Ty 0 := .named head Fin.elim0 (args₂ .bool .nat)
  return (publicNames b.exports).typeAt ["Use", "M", "map"] == some head &&
    decide ((b.world.lookup ["Use","keep"]).map Sigma.fst = some ⟨0, .arr a a⟩) &&
    b.world.vacant ["Display43","map"]

#guard imported .hol && imported .isabelle
#guard !((Standard.linkSources .hol (texts display)).isOk || (Standard.linkSources .isabelle (texts display)).isOk)
#guard !(link .hol [("other.lem", text)]).isOk
#guard !(link .hol [(file, text), ("other.lem", text)]).isOk
#guard !(link .hol [(file, text), ("other.lem", "open import Display43 declare hol target_rep type map = `fmap`")]).isOk
#guard !accepts .hol ("module Nested = struct " ++ text ++ " end")
#guard !accepts .hol (text.replace "'k 'v" "'k")
#guard !accepts .hol (text.replace "'k 'v" "'k ''v")
#guard !accepts .hol (text.replace "'k 'v" "'k 'k")
#guard !accepts .hol (text.replace "'k 'v" "'k 'v = bool")
#guard !accepts .hol ("type map 'k 'v = bool " ++ text)
#guard !accepts .hol (text ++ " declare hol target_rep type map = `fmap`")
#guard !accepts .hol (text.replace "`fmap`" "`wrong`")
#guard accepts .isabelle (text.replace "`fmap`" "`wrong`")
#guard !accepts .isabelle (text.replace "`Map.map`" "`wrong`")

private def nested : Opaque.Client := ⟨⟨["Display43", "N"], "map", 2, 0⟩, client.meaning, client.token⟩
#guard (Opaque.link nested .hol initial Standard.fixed [(file, "module N = struct " ++ text ++ " end")]).isOk
#guard !(Opaque.link client .hol initial [head] (texts display)).isOk
#guard !(Opaque.link client .hol initial [{head with numArity := 1}] (texts display)).isOk

private def reserved : Opaque.Client := ⟨Library.Collections.mapHead, client.meaning, client.token⟩
#guard !(Opaque.link reserved .hol initial [] [("map.lem", text)]).isOk

end Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap
