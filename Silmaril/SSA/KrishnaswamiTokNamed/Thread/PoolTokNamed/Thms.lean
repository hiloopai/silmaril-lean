module

public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTokNamed.lean
   Revision cd7d3314710bc0bb2a140bbb4a6c12b79718d731. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

namespace TokNamed

variable {sem : Fml → Set (Part 𝔸 W Fml)} {T : Tbl 𝔸 W Fml}

/-- A free lock’s invariant bounds the token support of its stored part. -/
theorem free (h : TokNamed sem) (hG : T.Good sem) {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (e : T.lk.val ℓ = some (R, .free r)) : supp (𝔸 := 𝔸) r.2 ⊆ supp R :=
  h R r (hG.free ℓ R r e)

/-- A stopped thread’s postcondition bounds the token support of its stored part. -/
theorem stopped (h : TokNamed sem) (hG : T.Good sem) {a : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml}
    (e : T.th.val a = some (Q, .stopped p)) : supp (𝔸 := 𝔸) p.2 ⊆ supp Q :=
  h Q p (hG.stopped a Q p e)

end TokNamed

end SSA.Pool

namespace SSA.SC.Pool.TokNamed
export _root_.SSA.Pool.TokNamed (free stopped)
end SSA.SC.Pool.TokNamed
