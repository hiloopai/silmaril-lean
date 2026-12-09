module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Tests

open Core Preexec PreexecCat PreexecSmt Cat
open Silmaril.Logic (boolDomain mem_boolDomain)

private abbrev P := Pexpr Codec.wireModel BaseType Sym
private abbrev E := Expr Codec.wireModel Unit BaseType Sym
private def x : Sym := ⟨⟨[]⟩, 1, .none⟩
private def y : Sym := ⟨⟨[]⟩, 2, .none⟩
private def var (s : Sym) : P := .mk [] .boolean (.sym s)
private def bind (s : Sym) (rhs : P) (body : E) : E :=
  .mk [] (.let_ (.mk [] (.base (some s, .boolean))) rhs body)
private def load : E := .mk [] (.action (.mk .pos (.mk .unknown () (.load
  (.mk [] .ctype (.sym x)) (.mk [] (.object .pointer) (.sym y)) .relaxed))))
private def expr : E := bind x (.mk [] .boolean (.not (var x))) (bind y (var x)
  (.mk [] (.if_ (var y) load (.mk [] (.pure (.mk [] .unit (.val .unit)))))))
private def leaf : CoreAdapter.Path → Core.Action Codec.wireModel Unit BaseType Sym → Option CoreAdapter.Leaf
  | [0, 0, 0], _ => some ⟨17, "read"⟩
  | _, _ => none

-- A supplied leaf must not opt the effectful boundary into Kill semantics.
private def kill : E := .mk [] (.action (.mk .pos (.mk .unknown ()
  (.kill .dynamic (.mk [] (.object .pointer) (.sym y))))))

example : (arm (σ := Bool) leaf [0, 0, 0] kill).isNone = true := by decide +kernel

private def out := lower [x] 2 leaf expr ⟨[], [], []⟩
private theorem outSome : out.isSome = true := by decide +kernel
private def result := out.get outSome
private def no : Fin result.1.keys.length → Bool := fun _ => false
private def yes : Fin result.1.keys.length → Bool := fun _ => true

example : result.1.keys.map Sym.key = [x.key] := by decide +kernel
example : result.1.shape.armPath true = [0, 0, 0] := by decide +kernel
example : activeB result.2 no 17 = true := by decide +kernel
example : activeB result.2 yes 17 = false := by decide +kernel
example : (lower [] 2 leaf expr ⟨[], [], []⟩).isNone = true := by decide +kernel
example : (lower [x] 1 leaf expr ⟨[], [], []⟩).isNone = true := by decide +kernel

private def metadata : Metadata result.2 :=
  ⟨fun _ => ⟨.ordinary 1, .load .relaxed⟩, fun _ _ => false,
    ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => false⟩⟩
private def w : WitnessSmt.Choices (ids result.2).length := ⟨id, fun _ => 1⟩
private theorem passes : WitnessSmt.Passes (metadata.fixed yes) w := by
  let checks := RC11.program.evalChecks ((metadata.fixed yes).env w)
  have hc : (match checks with
    | .ok bs => bs == [true, true, true, true, true]
    | .error _ => false) = true := by decide +kernel
  refine ⟨by decide +kernel, [true, true, true, true, true], ?_, rfl⟩
  change checks = _
  cases he : checks with
  | ok bs => simp [he] at hc; rw [hc]
  | error _ => simp [he] at hc

example : (script result metadata).Sat :=
  (sat_iff (plan := result.1) metadata).mpr ⟨yes, w, passes⟩

example : ∃ (v : Fin result.1.keys.length → Bool)
    (hr : @WitnessSmt.InRange (ids result.2).length (WitnessSmt.encode w)),
    WitnessSmt.Represents (WitnessSmt.encode w) (WitnessSmt.decode _ hr) ∧
    WitnessSmt.Passes (metadata.fixed v) (WitnessSmt.decode _ hr) := by
  have lowered : lower [x] 2 leaf expr ⟨[], [], []⟩ = some ⟨result.1, result.2⟩ := by
    change out = some result
    simp [result]
  have hm : (script result metadata).Holds (WitnessSmt.encode w) :=
    (FiniteValuations.holds_iff metadata (boolDomain result.1.keys.length) _).mpr
      ⟨yes, mem_boolDomain yes,
        (WitnessSmt.script_holds_iff _ (WitnessSmt.encode_wellTyped w)
          (WitnessSmt.encode_represents w)).mpr passes⟩
  obtain ⟨_, _, _, decode⟩ := decode_concrete lowered metadata
  obtain ⟨v, hr, represents, checked, _⟩ := decode hm
  exact ⟨v, hr, represents, checked⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Tests
