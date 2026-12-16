module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHolesAdequacy.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolHolesAdequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHolesAdequacy.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

/-- `r ≅ r'` gives `r ≲ r'`: neither `out` is a fault, since the fillings have the types. -/
theorem Fill.CtxEq.ctxLe [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (h : Fill.CtxEq M sem ty sr r r') : Fill.CtxLe M sem ty sr r r' :=
  Fill.CtxEq.proof_ctxLe hW hE h

end Pool

end SSA
