module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHolesAdequacy.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHolesAdequacy.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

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

theorem Fill.CtxEqRev.proof_ctxLe [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (h : Fill.CtxEqRev M sem ty sr r r') : Fill.CtxLeRev M sem ty sr r r' :=
  ⟨h.1, h.2.1, fun X _ Φ Q D h₀ g w hΦ hs hh hg hj => by
    have e := h.2.2 X Φ Q D h₀ g w hΦ hs hh hg hj
    have h1 := out_eq_some (safeD_not_faultsRev hE hW
      ((hΦ.safe h.1 hs).conseq (fun _ _ _ => trivial) fun _ => subset_rfl) hh hj)
    exact ⟨_, _, h1, e ▸ h1, subset_rfl⟩⟩

end Pool

end SSA
