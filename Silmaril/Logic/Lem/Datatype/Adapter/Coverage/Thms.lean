module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Coverage.Paths
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Coverage.Routes

/-! # Certified coverage routes at the installed nominal carriers -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Coverage
open Core
variable {D : TypeModel} {n : Nat} (T : Table D) (b : Focus D n)
  (ok : Tracks b.law b.index T) {F : Fragment} {M : @Model D F}
  (f : Pattern.Includes M b.law.model)

theorem address (c : Nat) (s : Nat → Pattern.Bits) (j : Nat) (p : Pattern.Path) :
    code c s (slotPath j ++ p) = s j p :=
  Proofs.address c s j p

/-- Different slots have disjoint subtrees even if they carry the same
type. Within one slot no two nested paths are identified. -/
theorem slotPath_append_inj {i j : Nat} {p q : Pattern.Path}
    (h : slotPath i ++ p = slotPath j ++ q) : i = j ∧ p = q := by
  have eq := congrArg (code 0 (fun k _ => k == i)) h
  simp only [address, beq_self_eq_true, eq_comm (a := true), beq_iff_eq] at eq
  subst j; exact ⟨rfl, List.append_cancel_left h⟩

theorem slots_agree {x y : Nat → Pattern.Bits} {k : Nat}
    (h : ∀ j p, p.length ≤ k → x j p = y j p) (j : Nat) (p : Pattern.Path) (hp : p.length ≤ k) :
    slots x j p = slots y j p :=
  Proofs.slots_agree h j p hp

theorem unfolding : (observations T).named = (step T (observations T)).named :=
  Proofs.unfolding T

def literalRoute (hz : (b.group.layout b.index b.tag).arity = 0) :
    letI := observations T
    Pattern.Route M (.literal (b.useOp f (.literal hz))) :=
  letI := observations T
  { guard := guard b.tag
    path := []
    sound δ x hit := ⟨x, ⟨Proofs.literal T b ok δ x f hz hit, rfl⟩, fun _ => rfl⟩ }

def payloadRoute (hn : (b.group.layout b.index b.tag).arity ≠ 0) :
    letI := observations T
    Pattern.Route M (.ctor (b.useOp f .make)) :=
  letI := observations T
  { guard := guard b.tag
    path := slotPath 0
    sound δ x hit := Proofs.constructor T b ok δ x f hn hit }

def fieldRoute (single : ∀ d, d = b.tag) (j : b.Slot) :
    letI := observations T
    Pattern.Route M (.field (b.useOp f (.get j))) :=
  letI := observations T
  { guard := []
    path := slotPath (j.val+1)
    sound δ x _ := ⟨_, rfl, Proofs.field T b ok δ x f single j⟩ }

def focused : letI := observations T; Pattern.Constructor M b.self :=
  letI := observations T
  if hz : (b.group.layout b.index b.tag).arity = 0 then
    .constant {b.constant f hz with
      route? := some (literalRoute T b ok f hz)}
  else
    .applied ((b.group.layout b.index b.tag).arity - 1) _ _
      {b.view f hz with
        route? := some (payloadRoute T b ok f hz)}

def constructor (b : Branch D n) (ok : Tracks (.regular b.law) b.index T)
    (f : Pattern.Includes M b.law.model) : letI := observations T; Pattern.Constructor M b.self :=
  focused T b.focus ok f

end Silmaril.Logic.Lem.Datatype.Adapter.Coverage
