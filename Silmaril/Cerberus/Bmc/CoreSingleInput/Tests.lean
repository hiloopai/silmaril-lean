module

import Silmaril.Cerberus.Bmc.CoreSingleInput.Defs

namespace Silmaril.Cerberus.Bmc.CoreSingleInput.Tests

open Preexec

private def memory : MemoryModel where
  PointerValue := Unit
  IntegerValue := Unit
  FloatingValue := Unit
  MemValue := Unit
  Footprint := Unit

private abbrev PE := Core.Pexpr memory Core.BaseType Sym
private abbrev EE := Core.Expr memory Unit Core.BaseType Sym
private def x : Sym := ⟨⟨[]⟩, 17, .none⟩
private def y : Sym := ⟨⟨[]⟩, 18, .none⟩
private def var (s : Sym) : PE := .mk [] .boolean (.sym s)
private def fence : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def branch (s : Sym) : EE :=
  .mk [] (.if_ (var s) fence (.mk [] (.pure (.mk [] .unit (.val .unit)))))
private def expr : EE := .mk [] (.let_ (.mk [] (.base (some y, .boolean)))
  (.mk [] .boolean (.not (var x))) (.mk [] (.par [branch x, branch y])))

private def leaf : CoreAdapter.Path → Core.Action memory Unit Core.BaseType Sym → Option CoreAdapter.Leaf
  | [0, 0, 0], _ => some ⟨10, "x"⟩
  | [0, 1, 0], _ => some ⟨20, "y"⟩
  | _, _ => none

private def observe (v : Fin 1 → Bool) : Option (Bool × Bool) := do
  let (input, p) ← lower leaf expr ⟨[], [], []⟩
  if input.key == x.key then some (activeB p v 10, activeB p v 20) else none

private theorem observe_false : observe (fun _ => false) = some (false, true) := by decide +kernel
private theorem observe_true : observe (fun _ => true) = some (true, false) := by decide +kernel

-- Feasibility is a proper subset of all two-bit assignments. This is about
-- the checked Core guard/let fragment and the lowered action activations.
example (a b : Bool) : (∃ v, observe v = some (a, b)) ↔ b = !a := by
  constructor
  · rintro ⟨v, h⟩
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    rw [hv] at h
    cases he : v 0 <;> simp [he, observe_false, observe_true] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> rfl
  · intro h
    subst b
    cases a with
    | false => exact ⟨_, observe_false⟩
    | true => exact ⟨_, observe_true⟩

-- The carrier cannot silently absorb a second free guard symbol.
private def z : Sym := ⟨⟨[]⟩, 19, .none⟩
private def extraInput : EE := .mk [] (.let_ (.mk [] (.base (some y, .boolean)))
  (.mk [] .boolean (.not (var x))) (.mk [] (.par [branch x, branch z])))

example : (lower leaf extraInput ⟨[], [], []⟩).isNone = true := by decide +kernel

end Silmaril.Cerberus.Bmc.CoreSingleInput.Tests
