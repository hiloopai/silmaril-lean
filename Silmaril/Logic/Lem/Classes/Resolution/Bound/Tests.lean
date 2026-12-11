module

import Silmaril.Logic.Lem.Classes.Resolution.Bound.Thms

/-! # Sharp instance budgets, cycles and two identities at one Core type -/

namespace Silmaril.Logic.Lem.Classes.Resolution.BoundTests
open Core

private abbrev F : Fragment := ⟨fun _ => String⟩
private def c : Class := ⟨["C"], [("test", .arr (.param 0) .bool)], false⟩
private def d : Class := ⟨["D"], [("accepts", .arr (.param 0) .bool)], false⟩
private def rank (a : Class) : Fin 2 := if a.path == ["C"] then 1 else 0

private def cd : Entry F := ⟨⟨c, ⟨⟨1, .param 0⟩, [⟨d, 0⟩]⟩, true⟩, by decide +kernel, "C"⟩
private def dc : Entry F := ⟨⟨d, ⟨⟨1, .list (.param 0)⟩, [⟨c, 0⟩]⟩, false⟩, by decide +kernel, "list"⟩
private def boolD : Entry F := ⟨⟨d, ⟨⟨0, .bool⟩, []⟩, false⟩, by decide +kernel, "boolD"⟩
private def entries := [cd, dc, boolD]
private def goal : Goal 0 := ⟨c, .list .bool⟩
private theorem ranked : RankedDefaults entries rank := by decide +kernel

example : (Search.candidates entries d).map (·.factory) = ["list", "boolD"] := by decide +kernel

-- The ordinary list instance can raise class rank on the element.
example : Search.bound rank goal = 4 := rfl
example : (resolve entries 3 goal matches .exhausted) = true := by decide +kernel
example : resolve entries 4 goal ≠ .exhausted := ranked.decides (by decide +kernel)

private def trace {n : Nat} {g : Goal n} : Evidence F g → List String
  | .need _ => ["local"]
  | .use r _ _ xs => r.factory :: (List.ofFn fun i => trace (xs i)).flatten

private def selected (rs : List (Entry F)) {n} (g : Goal n) : Option (List String) :=
  (Grouping.choose rs (Search.bound rank g) (Grouping.carrier g) g.arg).map (fun e => trace e.val)

example : selected entries goal = some ["C", "list", "C", "boolD"] := by decide +kernel
example : selected entries (⟨c, .param 0⟩ : Goal 1) = some ["local"] := by decide +kernel
example : selected entries (⟨c, .nat⟩ : Goal 0) = none := by decide +kernel

private def pairD : Entry F :=
  ⟨⟨d, ⟨⟨2, .prod (.param 0) (.param 1)⟩, []⟩, false⟩, by decide +kernel, "pair"⟩
private def tripleD : Entry F :=
  ⟨⟨d, ⟨⟨3, .prod (.param 0) (.prod (.param 1) (.param 2))⟩, []⟩, false⟩, by decide +kernel, "triple"⟩

private def nested : Goal 0 := ⟨c, .prod .bool (.prod .bool .bool)⟩
private def triple : Goal 0 := ⟨c, Grouping.tuple [.bool, .bool, .bool]⟩
example : Grouping.carrier nested = Grouping.carrier triple := rfl
example : RankedDefaults [pairD, tripleD, cd] rank := by decide +kernel
example : selected [pairD, tripleD, cd] nested = some ["C", "pair"] := by decide +kernel
example : selected [pairD, tripleD, cd] triple = some ["C", "triple"] := by decide +kernel

-- Newest first, even in front of a derivable ordinary instance.
private def self : Entry F := ⟨⟨d, ⟨⟨1, .param 0⟩, [⟨d, 0⟩]⟩, true⟩, by decide +kernel, "self"⟩
private def rigid : Goal 0 := ⟨d, .bool⟩

example : ¬ RankedDefaults [self, boolD] rank := by decide +kernel
example : Derivable [self, boolD] rigid :=
  .use boolD Fin.elim0 (by simp) rfl rfl (fun i => Fin.elim0 i)
example (k : Nat) : resolve [self, boolD] k rigid = .exhausted :=
  resolve_self_prerequisite self (fun _ => .bool) rfl rfl (by decide +kernel) rfl k

end Silmaril.Logic.Lem.Classes.Resolution.BoundTests
