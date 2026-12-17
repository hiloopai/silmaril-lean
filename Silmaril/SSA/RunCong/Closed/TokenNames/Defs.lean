module

public import Silmaril.SSA.RunCong.Closed.Defs
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-!
# An unreserved name inside a run token

An independent test of the initial names in Neel Krishnaswami's (P5).
It uses his SC heap machine with a separate nominal formula interpretation.
-/

@[expose] public section

namespace SSA.RunCong.Closed.TokenNames

open Nom SepAlg Pool
open scoped ProdAlg

abbrev Formula := Val ℕ × Val ℕ
abbrev Resource := Part ℕ (Heap ℕ) Formula
abbrev Code := Tree (thrSigF ℕ Formula (Std.modelD16 ℕ).sig).R PUnit
local instance resourceAlg : SepAlg Resource := (inferInstance : NomSepAlg ℕ Resource).toSepAlg

/-- An exclusive run token with id i and a formula naming b. -/
def token (i b : ℕ) : Resource := runTok (Heap ℕ) i (.name i, .name b)

/-- A pair of names asks for the token with the given id, whose formula
must name an atom other than the second name. Other formulas denote emp. -/
def sem : Formula → Set Resource
  | (.name i, .name a) => {p | ∃ b, b ≠ a ∧ p = token i b}
  | _ => {emp}

/-- Two allocations. The first protects emp. The second compares the
first lock name with the name carried by the token. -/
noncomputable def program : Code :=
  newlockN (.num 0, .num 0) fun a => newlockN (.name 1, .name a) fun _ => Tree.ret .unit

/-- Only the main id and the key of the run token are known. -/
def names : Finset ℕ := {0, 1}

/-- An empty table with one main thread. Its *part* carries token 1.
The main thread has no run token in the pool's token table. -/
noncomputable def initial : Cfg ℕ (Std.modelD16 ℕ).sig (Heap ℕ) Formula PUnit :=
  Cfg.closed 0 program (token 1 2)

end SSA.RunCong.Closed.TokenNames
