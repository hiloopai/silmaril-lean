module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruThr.Thms
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop.Thms
public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRBind.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetThruAll.Thread.DetThruAll

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruAll.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- (T6) Inductive determinacy gives revised replay for supported code under locality and I0. -/
theorem DetR.thru (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : V4b3f8f5b.SC.Pool.DetR M sem D c p) :
    DetThru M sem D c p :=
  Proofs.SC.Pool.DetR.thru hW hE hI hL hnb hsem hc h

/-- Every solo empty endpoint of the supported deterministic thread is a clean return. -/
theorem DetR.done_of_end (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {X : Type u} [Nominal 𝔸 X] {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : V4b3f8f5b.SC.Pool.DetR M sem D c p)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D' : Finset 𝔸} {σf : Cfg 𝔸 S W Fml X}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D', σf, q)) (he : σf.pool.dom = ∅) :
    ∃ z r, σf = Cfg.done T t z r o :=
  Proofs.SC.Pool.DetR.done_of_end hW hE hI hL hnb hsem hc h hD hK hF hr he

/-- Two clean solo returns agree on value and part up to one permutation fixing the start. -/
theorem DetR.done_unique (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {X : Type u} [Nominal 𝔸 X] {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : V4b3f8f5b.SC.Pool.DetR M sem D c p)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) {D₂ D₃ : Finset 𝔸} {z z' : X}
    {r r' : Part 𝔸 W Fml}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₂, Cfg.done T t z r o, q))
    (hr' : (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₃, Cfg.done T t z' r' o, q)) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ π • z = z' ∧ π • r = r' :=
  Proofs.SC.Pool.DetR.done_unique hW hE hI hL hnb hsem hc h hD hK hF hr hr'

/-- (C) Under locality and I0, refinement reverses below nondiverging inductive determinacy. -/
theorem detConv (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)) :
    V4b3f8f5b.SC.Pool.DetConv M sem :=
  Proofs.SC.Pool.detConv hW hE hI hL hnb hsem

end SC.Pool

namespace Machine.Sched

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool
open SSA.V54a6cc9d.Machine.Sched
open SSA.Vb0560279.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} (𝒮 : M.Sched)

/-- A realizable scheduler choice is not inductively deterministic. -/
theorem not_detR (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {p : Part 𝔸 W Fml} (hs : HasStart S (S.R 𝒮.ch) sem D p) :
    ¬ V4b3f8f5b.SC.Pool.DetR M sem D (Tree.thrF (Tree.op 𝒮.ch)) p :=
  Proofs.Machine.Sched.not_detR 𝒮 hW hE hI hL hnb hsem hs

/-- The scheduler choice is valid on runs for the empty stop post. -/
theorem validRuns_flip (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.thrF (Tree.op 𝒮.ch) : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) p :=
  Proofs.Machine.Sched.validRuns_flip 𝒮 D p

end Machine.Sched

end SSA.Vb0560279
