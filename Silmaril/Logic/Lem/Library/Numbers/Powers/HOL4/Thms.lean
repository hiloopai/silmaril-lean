module

public import Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Powers.HOL4

/-! # Agreement of the linked HOL4 and Isabelle word powers -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4

variable (q r : Int → Int)

/-- Both named HOL4 exports exist and equal the Isabelle clients as functions. -/
theorem agrees : read q r = some (Examples.pow32, Examples.pow64) :=
  Proofs.agrees q r

/-- The equations persist by `Op.Realized.map`, including in Boolean
observations translated with `Op.hol4_iff` or `Op.isabelle_iff`. -/
theorem realized : ∃ d, linked q r = .ok d ∧
    op32.Realized d.world.frame ∧ op64.Realized d.world.frame :=
  Proofs.realized q r

theorem modular (a : BitVec 32) (b : BitVec 64) (n : Nat) :
    (read q r).map (fun f => (f.1 a n, f.2 b n)) =
      some (BitVec.ofNat 32 (a.toNat ^ n), BitVec.ofNat 64 (b.toNat ^ n)) := by
  rw [agrees]
  simp only [Option.map_some, Examples.modular32, Examples.modular64]

example : (read q r).map (fun f => (f.1 2 32, f.2 2 32)) = some (0, 4294967296) := by
  rw [modular]
  decide +kernel

end Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4
