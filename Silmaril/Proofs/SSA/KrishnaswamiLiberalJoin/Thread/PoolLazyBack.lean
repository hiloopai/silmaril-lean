module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBack.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBack.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem BackInv.proof_seenG {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : G ⊆ x.seen :=
  let ⟨_, hG, _, hs, _⟩ := hI.libFix
  hG.trans hs

theorem BackInv.proof_seenEnv {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : Supports (↑x.seen : Set 𝔸) x.env :=
  let ⟨_, _, hss, hs, _⟩ := hI.libFix
  hss.mono (Finset.coe_subset.2 hs)

theorem BackInv.proof_seenD {Q : Type u} [MulAction (FinPerm 𝔸) Q] {sem : Fml → Set (Part 𝔸 W Fml)}
    {own : W → Finset 𝔸} {G : Finset 𝔸} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (_hI : BackInv sem own G gh D σ x gL gE) (hx : Supports (↑D : Set 𝔸) x) : x.seen ⊆ D :=
  LzSt.seen_subset hx

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W}

theorem LzBack.proof_iff {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {bs : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} :
    LzBack M sem E fz own G bs gh D σ g x D' σ' x' ↔
      LzBackT M sem E fz bs gh D σ g x D' σ' x' ∧
        BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env)
          (E.part x.env.env) :=
  ⟨fun ⟨pre, a, b, c, d, e, i, h, k, l⟩ => ⟨⟨pre, a, b, c, d, e, h, k, l⟩, i⟩,
    fun ⟨⟨pre, a, b, c, d, e, h, k, l⟩, i⟩ => ⟨pre, a, b, c, d, e, i, h, k, l⟩⟩

end

end SSA.V6807f849.SC.Pool
