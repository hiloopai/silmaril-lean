module

public import Silmaril.SSA.StageValid.Feedback.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs

/-! The next stage of Neel Krishnaswami's marked-run comparison.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open StageLink (Rs)
open SSA.V79f482db.SC.Pool (StageOk)
open StageValid (Entries)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

/-- The two loops at one reservation after feedback. The original has
a marked run. The public loop has the external join. The public round
and the two readings of the original round can start at the same observer. -/
structure Next (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd G : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A')
    (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (tk : Option Fml)
    (q : LibSt 𝔸 S W Fml Y E.Q) (π : FinPerm 𝔸) (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q)
    (m : Cfg 𝔸 S W Fml Y) : Prop where
  original : Infs M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) D
    (Cfg.one T t (Tree.dagger c a) p tk) q
  joined : LibJoinF M sem E G π (D, Cfg.one T t (Tree.dagger b (τ a)) p tk, q) s m
  ready : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D
    (Cfg.one T t (b (τ a)) p tk) ((SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part q) q D
  apart : StageLink.Apart (Cfg.one T t (b (τ a)) p tk) q
  stage : StageOk M sem (Machine.namesPost J₀) sd G c b τ D (Cfg.one T t (c a) p tk)
    ((SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part q) q
  split :
    let g := (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)).part q
    let x := LzSt.start S Y g q D
    SSA.Vf590ad4c.SC.Pool.FwdAt M sem E own G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
      (Sum.map id τ) (Tree.go c) 1 [] ⟨∅⟩ x (D, Cfg.one T t (c a) p tk, (x.pool, g, q))
      (D, Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p tk, .inl x)
  valid : Entries M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    (Machine.namesPost J₀) J' c b τ D T t a p tk q D

end SSA.Pool.StageReader
