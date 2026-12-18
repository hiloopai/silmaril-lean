module

public import Silmaril.SSA.StageLink.Boundary.Thms
import Silmaril.Proofs.SSA.StageLink.Restart

/-! Restarting the public round of Neel Krishnaswami’s loop stage.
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

/-- Restart when the backward target is built from a pool with a different result
type and no additional live IDs. The next tree still reads the actual collected result. -/
theorem restart_of_ids {Z₁ : Type u} {η : Cfg 𝔸 S W Fml Z₁}
    {K K₁ D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z₁ → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (ids : η.pool.dom ⊆ σ'.pool.dom)
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ η (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o')
    (sub : D ⊆ D₁) (before : D ⊆ K₁) (after : K ⊆ K₁)
    (next : Z → Tree (thrSigF 𝔸 Fml S).R Z) (hn : FunSupports (↑G : Set 𝔸) next) :
    let g' := (SSA.SC.Pool.Env.liberal M sem E F).part o'
    let ρ := Cfg.one σ'.toTbl t (next z) p tk
    PreStart M sem E G R F K₁ ρ g' o' K₁ ∧ Apart ρ o' ∧ Fits sem ρ g' :=
  Proofs.restart_of_ids named ok pre apart fit cont mv ids rel known sub before after next hn

/-- After a collection, the public round can restart at any reservation containing
the old and target reservations. Choose a body supported by the permanent names
as a function of the observed result. Its pool meets the full released `PreStart`
with all reserved names seen, and keeps the stronger ID separation. This does
not place a run behind a gate or establish a transition to the next round. -/
theorem restart {K K₁ D₁ B N : Finset 𝔸} {bs : List (𝔸 × 𝔸)} {fz : Z → Y} {z : Z}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {σ' : Cfg 𝔸 S W Fml Z} {whole : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (named : E.Named G) (ok : LibOk E G o')
    (pre : PreStart M sem E G R F D σ g o sn) (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (rel : LzBackT M sem E F fz bs ⟨∅⟩ D₁ σ' (LzSt.shown x) x K (Cfg.one σ'.toTbl t u p tk) o')
    (known : Known (SSA.SC.Pool.Env.liberal M sem E F) K (Cfg.one σ'.toTbl t u p tk) o')
    (sub : D ⊆ D₁) (before : D ⊆ K₁) (after : K ⊆ K₁)
    (next : Z → Tree (thrSigF 𝔸 Fml S).R Z) (hn : FunSupports (↑G : Set 𝔸) next) :
    let g' := (SSA.SC.Pool.Env.liberal M sem E F).part o'
    let ρ := Cfg.one σ'.toTbl t (next z) p tk
    PreStart M sem E G R F K₁ ρ g' o' K₁ ∧ Apart ρ o' ∧ Fits sem ρ g' :=
  Proofs.restart named ok pre apart fit cont mv rel known sub before after next hn

end SSA.Pool.StageLink
