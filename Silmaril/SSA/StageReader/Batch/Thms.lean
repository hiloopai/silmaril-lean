module

public import Silmaril.SSA.StageReader.Stage.Thms
import Silmaril.Proofs.SSA.StageReader.Batch

/-! Starting Neel Krishnaswami’s backward marked stage on a positive batch.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open StageLink (Rs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q} {D G sn : Finset 𝔸} {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {a' : A'} {T : Tbl 𝔸 W Fml} {π : FinPerm 𝔸} {m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {own : W → Finset 𝔸}
  {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- A confined public body gives a confined positive batch. No support of
the input itself away from the old observer’s free names is required. -/
theorem pre_rounds {R : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {n : ℕ} (pos : 0 < n)
    (pre : PreStart M sem E G R F D (Cfg.one T t (b a') p tk) g o sn)
    (hb : FunSupports (↑G : Set 𝔸) b) :
    PreStart M sem E G R F D (Cfg.one T t (Tree.rounds b n a') p tk) g o sn :=
  Proofs.pre_rounds pos pre hb

/-- Initialize both relations with an empty rest whenever binding the
round gives the joined tree literally. -/
theorem resumed_one {Z : Type u} {body : Tree (thrSigF 𝔸 Fml S).R Z}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {loop : Tree (thrSigF 𝔸 Fml S).R Y}
    (eq : Tree.bind body d = loop)
    (join : LibJoinF M sem E G π (D, Cfg.one T t loop p tk, o) s m) (sn : Finset 𝔸) :
    let g := (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part o
    Resumed M sem E G d (D, Cfg.one T t body p tk, ((LzSt.start S Y g o sn).pool, g, o)) s :=
  Proofs.resumed_one eq join sn

/-- At the public loop boundary, a positive batch through the initially
shut gate suffices. The public join gives the initial resumed relation.
Batch validity, heap separation and the suffix guards are derived. -/
theorem stage_rounds
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (ha : Supports (↑D : Set 𝔸) a') (mem : (a', p) ∈ J' D)
    (join : LibJoinF M sem E G π (D, Cfg.one T t (Tree.dagger b a') p tk, o) s m)
    {n : ℕ} (pos : 0 < n) :
    let R := Rs G (Machine.namesPost J₀) c τ
    let g := (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part o
    let H := Env.lazyOf M sem E G R (fun _ => False)
    PreStart M sem E G R (fun _ => False) D (Cfg.one T t (b a') p tk) g o sn →
    Infs M sem (H.gate fun _ => False) D (Cfg.one T t (Tree.rounds b n a') p tk)
      (.inl (LzSt.start S Y g o sn), false) →
    (sys M sem E).Inf s ∨ AfterMark M sem E own J₀ J' sd G c b τ D t s :=
  Proofs.stage_rounds unif sdG hJ back ha mem join pos

end SSA.Pool.StageReader
