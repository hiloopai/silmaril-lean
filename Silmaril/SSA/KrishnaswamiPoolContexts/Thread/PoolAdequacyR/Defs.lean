module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHolesAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolHolesR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacyR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- **`out⁺(c, w)`**: `none` is a fault.  Otherwise the set has `some o` for each outcome `o` of
`out(c, w)`, the outcome of a run that exits or `⊥`, and `none`, for `stuck`, if some run is
blocked. -/
noncomputable def Machine.outPlus {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]
    (c : Tree S.R X) (w : W) : Option (Set (Option (Option (Res 𝔸 (X × W))))) :=
  (M.out c w).map fun O => {o | (∃ r ∈ O, o = some r) ∨ (M.Blocked c w ∧ o = none)}

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-! ## Programs with holes -/

section Holes

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- `r ≲ r'` by programs with holes, for `out⁺`, at the types `ty`: as `Fill.CtxLeRev`, with `out⁺` for
`out`. -/
def Fill.CtxLeR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.HasRev M sem ty s r ∧ Fill.HasRev M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      OutLe (M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) w)
        (M.withSched.outPlus (run (St.init (Tree.forget (Φ r')))) w)

/-- **`r ≅ r'`** by programs with holes, for `out⁺`, at the types `ty`: as `Fill.CtxEqRev`, with `out⁺` for
`out`. -/
def Fill.CtxEqR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  Fill.HasRev M sem ty s r ∧ Fill.HasRev M sem ty s r' ∧
    ∀ (X : Type u) [Nominal 𝔸 X] (Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X)
      (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (D : Finset 𝔸) (h g w : W),
      HoledRev M sem ty Φ Q (fun _ => ∅) D ((h, emp) : Part 𝔸 W Fml) → s ⊆ D → supp h ⊆ D →
      supp g ⊆ D → Join h g w →
      M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) w =
        M.withSched.outPlus (run (St.init (Tree.forget (Φ r')))) w

end Holes

end Pool

end SSA
