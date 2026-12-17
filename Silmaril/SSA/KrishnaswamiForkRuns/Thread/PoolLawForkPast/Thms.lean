module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkPast.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFirst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkPast

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkPast.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

section Run

variable [MulAction (FinPerm 𝔸) E.Q] {a t : 𝔸} {Q : Fml} {px : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

namespace Ve04d168e.SC.Pool

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Replay a return of the combined thread as a parent run in a sound split pool. -/
theorem FJThr.trun_par_up {x : Tree (thrSigF 𝔸 Fml S).R Zd}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zd} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {pp pp' ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) (x.bind k') ca pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) → Sound M sem E (Dτ, τ, u.2.2) →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) (k' y) ca pp₁ pp₁' px ps₁ u'.2.1 τ₁ ∧
        Fits sem τ₁ (E.part u.2.2) :=
  Proofs.FJThr.trun_par_up h

end Ve04d168e.SC.Pool

end Run

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Ve04d168e.SC.Pool

/-- Run the local parent prefix first in the split pool and match its returns before the delayed
fork. -/
theorem fork_past_runs [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hsup' : Supports (↑D₀ : Set 𝔸)
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)))
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D')
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    ∃ (b : 𝔸) (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), u' = (D₂, τ, q) ∧ D ⊆ D₂ ∧
      RunsFirstNoAct M sem E t D₂ τ q d (r b) ∧
      ∀ (D₁ : Finset 𝔸) (y : Zd) (p' : Part 𝔸 W Fml),
        TRun M sem E t (r b) d (D₂, τ, q) y (D₁, τ.setThr t (r b y) p', q) →
        ∃ Dr' : Finset 𝔸, Dr' ⊆ D₁ ∧
          (sys M sem E).Reach
            (D, ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q)
            (Dr', τ.setThr t (r b y) p', q) :=
  Proofs.fork_past_runs hW hE hI hP hsem hloc htot hsup' hD hD₀ hK hG hstep

/-- Transfer observations from the state just after the fork to the order with the delayed fork.
-/
theorem fork_past_switch [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hsup' : Supports (↑D₀ : Set 𝔸)
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)))
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    ShLeB387 M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q) :=
  Proofs.fork_past_switch hW hE hI hP hsem hloc htot hsup' hD hD₀ hGD hK hG hstep

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

/-- Compare the early fork with the delayed fork at a singleton pool. -/
theorem PoolLe.fork_past
    [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hsup' : Supports (↑D : Set 𝔸)
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)))
    (hD : D ⊆ D₁) {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o) q)
    (hKR : Known E D₁
      (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) q)
    (hGL : Sound M sem E
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q))
    (hVR : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o,
        q)) :
    PoolLe M sem E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o)
      (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) q :=
  Ve04d168e.SC.Pool.Proofs.PoolLe.fork_past hW hE hI hP hsem hloc htot hsup' hD hKL hKR hGL hVR

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Compare the early fork with the delayed fork in the threadwise order. -/
theorem LeS.fork_past [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p :=
  Proofs.LeS.fork_past hW hE hI hP hsem hloc htot hs hs'

/-- Match returns of the prefix before the fork with runs of the parent after the fork. -/
theorem past_fork_runs [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    {D₁ : Finset 𝔸} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hVL : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q))
    (hD : D ⊆ D₁)
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) q)
    (hSR : Sound M sem E (D₁, Cfg.one T t
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o, q)) :
    RunsFirstNoAct M sem E t D₁ (Cfg.one T t
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) q d
        (fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) ∧
      ∀ (D₂ : Finset 𝔸) (y : Zd) (p' : Part 𝔸 W Fml),
        TRun M sem E t (fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) d
          (D₁, Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o, q) y
          (D₂, (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o).setThr t
            (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r y)) p', q) →
        ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X), D₂ ⊆ Dτ₁ ∧
          (sys M sem E).Reach
            (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q) (Dτ₁, τ₁, q) ∧
          LkRel M sem E D₁ t P Q (fpR cc r y)
            (Dτ₁, (Cfg.one T t
              (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o).setThr t
              (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r y)) p', q)
            (Dτ₁, τ₁, q) :=
  Proofs.past_fork_runs hW hE hI hP hsem hloc htot hVL hD hKL hKR hSR

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

/-- Compare the delayed fork with the early fork at a singleton pool. -/
theorem PoolLe.past_fork
    [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hD : D ⊆ D₁) {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o) q)
    (hKR : Known E D₁
      (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o) q)
    (hVL : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o, q))
    (hSR : Sound M sem E
      (D₁, Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o,
        q)) :
    PoolLe M sem E D₁
      (Cfg.one T t (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p o)
      (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p o) q :=
  Ve04d168e.SC.Pool.Proofs.PoolLe.past_fork hW hE hI hP hsem hloc htot hD hKL hKR hVL hSR

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Compare the delayed fork with the early fork in the threadwise order. -/
theorem LeS.past_fork [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D d pp m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p) :
    LeSRev M sem (fun _ => ∅) D
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r)) p :=
  Proofs.LeS.past_fork hW hE hI hP hsem hloc htot hs hs'

end Ve04d168e.SC.Pool

end Law

end SSA

namespace SSA.SC.Pool.PoolLe
export _root_.SSA.V4b3f8f5b.SC.Pool.PoolLe (fork_past past_fork)
end SSA.SC.Pool.PoolLe

namespace SSA.Pool.PoolLe
export _root_.SSA.V4b3f8f5b.SC.Pool.PoolLe (fork_past past_fork)
end SSA.Pool.PoolLe
