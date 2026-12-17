module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLawForkFirst.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolSwap.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkFirst.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace Ve04d168e.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

/-- Compare the forked pool after the child body returns with the serial pool. The serial thread
remains valid until the join is absorbed. -/
inductive FSRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X) (t : 𝔸)
    (Q : Fml) (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', σ, q) →
      FSRel M sem E t Q κs r 2 (D, τ, q) (D', σ, q)
  | stopped {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', σ, q) →
      FSRel M sem E t Q κs r 1 (D, τ.stopThr a Q pq, q) (D', σ, q)
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      FSRel M sem E t Q κs r 0 u w

section Sim

variable {t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X}

/-- Compare a serial parent body with the forked pool after the child body returns. -/
inductive BFRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Zd : Type u} (r : Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | run {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pq ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Zd} : D' ⊆ D → a ∈ D →
      FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) (stopN κs) pp pp' pq ps σ τ →
      Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', τ, q) →
      pq ∈ sem Q → Known E D σ q → Fits sem τ (E.part q) →
      BFRel M sem E t Q κs r 0 (D, σ, q) (D', τ, q)
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      BFRel M sem E t Q κs r 0 u w

end Sim

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Pair known singleton starts with identical resources. The source is sound and the target
thread is valid with an empty stop post. -/
inductive OneLd (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (cL cR : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (D₀ : Finset 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (cL, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Sound M sem E (D, ⟨T, FMap.single t (cL, p), tk, out, rest⟩, q) →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
        (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q) →
      OneLd M sem E t cL cR p D₀ (D, ⟨T, FMap.single t (cL, p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q)

/-- The observer states agree, and an empty source pool implies equality of configurations. -/
theorem OneLd.same {cL cR : Tree (thrSigF 𝔸 Fml S).R X} {D₀ : Finset 𝔸}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : OneLd M sem E t cL cR p D₀ u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | mk hD hD₀ hK hG hV => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩

end Law

end Ve04d168e.SC.Pool

end SSA
