module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFirst.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkFirst.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-! ## The law -/

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Two pools of one thread with the same table.  The first is good and its names are known. -/
inductive OneLd (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (cL cR : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (D₀ : Finset 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (cL, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      GoodRev M sem D (⟨T, FMap.single t (cL, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q) →
      OneLd M sem E t cL cR p D₀ (D, ⟨T, FMap.single t (cL, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q)

/-- States in the relation have the same state of the environment, and the pools have a thread. -/
theorem OneLd.same {cL cR : Tree (thrSigF 𝔸 Fml S).R X} {D₀ : Finset 𝔸}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : OneLd M sem E t cL cR p D₀ u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | mk hD hD₀ hK hG => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩

end Law

end Pool

end SSA
