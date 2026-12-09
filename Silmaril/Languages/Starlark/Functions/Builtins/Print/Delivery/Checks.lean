module

import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms
import Silmaril.Languages.Starlark.Modules.Loader.Thms
meta import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Observation.Defs
meta import Silmaril.Languages.Starlark.Modules.Loader.Defs

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery

open Lists

private def out := Comprehensions.expressionSlot
private def marker : Lists.Value := .scalar (.int 37)
private def reports : Array (Array UInt8) := #[#[1, 254]]
private def seeded : State :=
  let state : State := { iterators := [91, 91], reports := some reports, printTrace := some #[#[9]] }
  state.write out marker

private def unchanged (before after : State) : Bool :=
  after.heap == before.heap && after.reports == before.reports && after.iterators == before.iterators &&
    (after.bindingValue out).toOption == (before.bindingValue out).toOption

private def ordered : Bool :=
  match deliver ⟨[], []⟩ seeded with
  | .ok (.scalar .none) first =>
    match deliver ⟨[.string "a", .bytes #[0,255]], [("sep", .string "|")]⟩ first with
    | .ok (.scalar .none) second => unchanged seeded second && second.printTrace == some #[#[9], #[], #[97,124,0,255]]
    | _ => false
  | _ => false

#guard ordered

private def faults : Bool :=
  let off := { seeded with printTrace := none }
  let prior := Array.replicate eventLimit #[7]
  let full := { seeded with printTrace := some prior }
  let invalid : Actual := ⟨[.list 99], [("sep", .scalar .none)]⟩
  match deliver ⟨[], []⟩ off, deliver ⟨[], []⟩ full, deliver invalid full, deliver invalid off with
  | .error .sinkMissing absent, .error .traceLimit capped,
      .error (.preparation (.separatorType (.scalar .none))) badFull,
      .error (.preparation (.separatorType (.scalar .none))) badOff =>
    unchanged off absent && absent.printTrace == none && unchanged full capped && capped.printTrace == some prior &&
      unchanged full badFull && badFull.printTrace == some prior && unchanged off badOff && badOff.printTrace == none
  | _, _, _, _ => false

#guard faults

private def restored : Bool :=
  let caller := { seeded with printTrace := none }
  let source : Modules.Source := ⟨[], [], []⟩
  match deliver ⟨[.string "reached"], []⟩ (Modules.enter source seeded) with
  | .ok (.scalar .none) reached =>
    let fault := Lists.Error.explicitFail #[120]
    let trace := some #[#[9], "reached".toUTF8.data]
    match Modules.finish source caller (.ok () reached), Modules.finish source caller (.error (.runtime fault) reached),
        Catch.finish (.error fault (restoreCaller caller { reached with iterators := caller.iterators })) with
    | .ok pub returned, .error (.runtime (.explicitFail _)) uncaught, .ok (.string "x") caught =>
      pub.exports.isEmpty && unchanged caller returned && unchanged caller uncaught && unchanged caller caught &&
        returned.printTrace == trace && uncaught.printTrace == trace && caught.printTrace == trace
    | _, _, _ => false
  | _ => false

#guard restored

-- Preload an actual delivery, then use an ordinary linked module. Neither a
-- fresh load nor a cache hit may erase or duplicate an existing print event.
private def cacheKeepsTrace : Bool :=
  let manifest : Modules.Loader.Manifest := #[⟨⟨[], [], []⟩, []⟩]
  match deliver ⟨[], []⟩ seeded with
  | .ok (.scalar .none) reached =>
    match Modules.Loader.load #[] manifest 0 ⟨reached, []⟩ with
    | .ok pub fresh =>
      match Modules.Loader.load #[] manifest 0 fresh with
      | .ok same cached =>
        pub.exports == same.exports && fresh.cache.map Prod.fst == [0] && cached.cache.map Prod.fst == [0] &&
          unchanged seeded fresh.runtime && unchanged seeded cached.runtime &&
          fresh.runtime.printTrace == some #[#[9], #[]] && cached.runtime.printTrace == fresh.runtime.printTrace
      | _ => false
    | _ => false
  | _ => false

#guard cacheKeepsTrace

end Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery
