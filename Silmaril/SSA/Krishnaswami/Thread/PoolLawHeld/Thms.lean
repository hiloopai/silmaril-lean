module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLawHeld

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawHeld.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

/-- The whole with which a pool fits is determined by its table, its first component and its run
tokens. -/
theorem FitsAt.whole_eq {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    (h : FitsAt sem σ g z) (h' : FitsAt sem σ' g' z') (hT : σ'.toTbl = σ.toTbl)
    (h1 : z'.1 = z.1) (h2 : z'.2.2.2 = z.2.2.2) : z' = z :=
  FitsAt.proof_whole_eq h h' hT h1 h2

/-- The part of the thread of a pool of one thread is determined by the rest of the pool and the
whole. -/
theorem FitsAt.one_part_eq {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest g z : Part 𝔸 W Fml}
    (h : FitsAt sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z)
    (h' : FitsAt sem (⟨T, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z) :
    p' = p :=
  FitsAt.proof_one_part_eq h h'

/-- **A thread of a pool that fits, with a share of a lock that is free, can acquire it.**  The
formula of the lock is that of the share, and the two parts of the `acquire` are defined. -/
theorem FitsAt.acquire {σ : Cfg 𝔸 S W Fml X} {g z p x₀ : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {m : 𝔸} {cm : LCell Fml} {Rm : Fml} {rm : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (hh : cm.held = false)
    (hj : Join x₀ (cell W m cm) p) (hl : σ.lk.val m = some (Rm, .free rm)) :
    Rm = cm.fml ∧ ∃ y₁ y : Part 𝔸 W Fml, Join x₀ (cell W m (cm.setHeld true)) y₁ ∧
      Join y₁ rm y ∧ TAct sem σ.toTbl p (.acquire m rm) (σ.toTbl.lkIns m (cm.fml, .held)) y :=
  FitsAt.proof_acquire hF ht hh hj hl

namespace Held

variable {ℓ : 𝔸} {Rf : Fml} {rℓ p₁ p : Part 𝔸 W Fml}

/-- The `release` that gives the part before back. -/
theorem release (h : Held sem ℓ Rf rℓ p₁ p) {T : Tbl 𝔸 W Fml}
    (hT : T.lk.val ℓ = some (Rf, .held)) :
    TAct sem T p₁ (.release ℓ rℓ) (T.lkIns ℓ (Rf, .free rℓ)) p :=
  proof_release h hT

/-- The part of the lock is a part of the part of the thread. -/
theorem sub (h : Held sem ℓ Rf rℓ p₁ p) : Sub rℓ p₁ := by
  obtain ⟨cl, p₀', p₀, -, -, hj, -, hj₀, -⟩ := h
  exact (Sub.of_join_left hj₀).trans (Sub.of_join_left hj)

/-- After an `acquire` on a good table. -/
theorem of_acquire {T T' : Tbl 𝔸 W Fml} (h : TAct sem T p (.acquire ℓ rℓ) T' p₁)
    (hG : T.Good sem) :
    ∃ Rf, Held sem ℓ Rf rℓ p₁ p ∧ T.lk.val ℓ = some (Rf, .free rℓ) ∧
      T' = T.lkIns ℓ (Rf, .held) :=
  proof_of_acquire h hG

/-- Where the pool whose thread holds `ℓ` fits, the pool whose thread has not acquired it does,
with the same first component and the same run tokens of the whole. -/
theorem fitsAt (h : Held sem ℓ Rf rℓ p₁ p) {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest g z : Part 𝔸 W Fml} (hT : T.lk.val ℓ = some (Rf, .held))
    (hF : FitsAt sem (⟨T, FMap.single t (c, p₁), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z)
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem (⟨T.lkIns ℓ (Rf, .free rℓ), FMap.single t (c', p), tk, out, rest⟩ :
      Cfg 𝔸 S W Fml X) g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 :=
  proof_fitsAt h hT hF c'

end Held

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A move beside the pool whose thread holds `ℓ` is a move beside the pool whose thread has not
acquired it.**  The move is not at `ℓ`: the thread has the held share. -/
theorem EMove.held {E : Env 𝔸 W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {ℓ : 𝔸}
    {Rf : Fml} {rℓ p₁ p : Part 𝔸 W Fml} (hH : Held sem ℓ Rf rℓ p₁ p) {D D' : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q}
    (hD : D' ⊆ D) (hT : T.lk.val ℓ = some (Rf, .held)) {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T, FMap.single t (c, p₁), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁, FMap.single t (c, p₁), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧
      T₁.lk.val ℓ = some (Rf, .held) ∧
      (sys M sem E).move (D', ⟨T.lkIns ℓ (Rf, .free rℓ), FMap.single t (c', p), tk, out, rest⟩, q)
        acc (D₁', ⟨T₁.lkIns ℓ (Rf, .free rℓ), FMap.single t (c', p), tk₁, out₁, rest⟩, q₁) :=
  EMove.proof_held hH hD hT hm

end Pool

end SSA
