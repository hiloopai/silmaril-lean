module

import Silmaril.Servers.Redis.Data.Hash.Counted.Thms
import all Silmaril.Servers.Redis.Data.Hash.Defs

namespace Silmaril.Servers.Redis.Data.Hash.Counted

private def key : Key := [0, 255]
private def other : Key := [9]
private def a : Bytes := []
private def b : Bytes := [98]
private def c : Bytes := [99]
private def missing : Bytes := [109]
private def initial : Store := Store.empty.setString other [255]
private def hash : Store := (step initial (.hsetex key .unconditional false (a, []) [(b, [42])])).2

example : step initial (.hgetex key a [a, b]) = (.ok (.array [.null, .null, .null]), initial) := rfl
example : step initial (.hgetdel key a [a, b]) = (.ok (.array [.null, .null, .null]), initial) := rfl

example : step hash (.hgetex key b [missing, a, b]) =
    (.ok (.array [.bulk [42], .null, .bulk [], .bulk [42]]), hash) := rfl

example : step hash (.hgetdel key b [missing, a, b, a, missing]) =
    (.ok (.array [.bulk [42], .null, .bulk [], .null, .null, .null]), hash.write key none) := rfl

example : (step hash (.hgetdel key b [a, b])).2 key = none := rfl
example : (step hash (.hgetdel key b [a, b])).2 other = some (.string [255]) := rfl

example : step hash (.hsetex key .fnx true (c, [42]) [(a, [7])]) = (.ok (.integer 0), hash) := rfl
example : step hash (.hsetex key .fxx false (b, [7]) [(c, [42])]) = (.ok (.integer 0), hash) := rfl
example : step initial (.hsetex key .fxx true (a, []) []) = (.ok (.integer 0), initial) := rfl

example :
    let (reply, next) := step initial (.hsetex key .fnx false (a, [7]) [(a, []), (b, [42])])
    (reply, (step next (.hgetex key a [b])).1) =
      (.ok (.integer 1), .ok (.array [.bulk [], .bulk [42]])) := rfl

example :
    let (reply, next) := step hash (.hsetex key .fxx true (a, [7]) [(a, [9])])
    (reply, (step next (.hgetex key a [b])).1) =
      (.ok (.integer 1), .ok (.array [.bulk [9], .bulk [42]])) := rfl

example : step hash (.hgetdel other a []) = (.error .wrongType, hash) := rfl
example : step hash (.hgetex other a []) = (.error .wrongType, hash) := rfl
example : step hash (.hsetex other .fnx false (a, []) []) = (.error .wrongType, hash) := rfl

private def withSet : Store :=
  hash.write other (some (.memberSet ⟨[a], by simp, by simp⟩))

example : step withSet (.hgetdel other a [b]) = (.error .wrongType, withSet) := rfl
example : step withSet (.hgetex other a [b]) = (.error .wrongType, withSet) := rfl
example : step withSet (.hsetex other .unconditional false (a, []) []) =
    (.error .wrongType, withSet) := rfl
example : step withSet (.hsetex other .fnx true (a, []) []) = (.error .wrongType, withSet) := rfl
example : step withSet (.hsetex other .fxx false (a, []) []) = (.error .wrongType, withSet) := rfl

end Silmaril.Servers.Redis.Data.Hash.Counted
