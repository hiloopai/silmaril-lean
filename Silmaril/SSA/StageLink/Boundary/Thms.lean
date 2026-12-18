module

public import Silmaril.SSA.StageLink.Apart.Thms
import Silmaril.Proofs.SSA.StageLink.Boundary

/-! Liberal state and token conditions at Neel Krishnaswami’s return boundary.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {G D sn : Finset 𝔸} {g : Part 𝔸 W Fml}
  {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y E.Q}
  {t : 𝔸} {tk : Option Fml} {p : Part 𝔸 W Fml}

/-- Recover the collection boundary even when the backward relation uses a different
round result type. Its live IDs must be among the actual surviving IDs. -/
theorem collected_of_ids {Z₁ : Type u} {η : Cfg 𝔸 S W Fml Z₁}
    {K D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z₁ → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (ids : η.pool.dom ⊆ σ'.pool.dom)
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ η (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o') :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    Start L K σ'.toTbl t p tk o' ∧ o'.free ⊆ K ∧
    t ∉ o'.pool.pool.dom ∪ o'.pool.out.dom ∪ o'.priv ∧ Disjoint (tkn (L.part o')) o'.free ∧
    ∀ v : Tree (thrSigF 𝔸 Fml S).R Y, Fits sem (Cfg.one σ'.toTbl t v p tk) (L.part o') ∧
      ∀ w, FitsAt sem (Cfg.one σ'.toTbl t v p tk) (L.part o') w → Disjoint (tkn w) o'.priv :=
  Proofs.collected_of_ids named ok pre apart fit cont mv ids rel known

/-- For the one-thread target of a collection, recover the separation and token
clauses needed by the next stage. The empty ghost means no table entries have
moved yet. The target part and every fitting whole have the required exclusions. -/
theorem collected {K D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ σ' (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o') :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    Start L K σ'.toTbl t p tk o' ∧ o'.free ⊆ K ∧
    t ∉ o'.pool.pool.dom ∪ o'.pool.out.dom ∪ o'.priv ∧ Disjoint (tkn (L.part o')) o'.free ∧
    ∀ v : Tree (thrSigF 𝔸 Fml S).R Y, Fits sem (Cfg.one σ'.toTbl t v p tk) (L.part o') ∧
      ∀ w, FitsAt sem (Cfg.one σ'.toTbl t v p tk) (L.part o') w → Disjoint (tkn w) o'.priv :=
  Proofs.collected named ok pre apart fit cont mv rel known

end SSA.Pool.StageLink
