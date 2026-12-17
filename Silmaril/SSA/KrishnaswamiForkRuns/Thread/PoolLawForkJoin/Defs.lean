module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolValidSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoin.lean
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

/-- Match a fork and immediate join against a valid serial thread. The index accounts for the
administrative steps before and after the body. -/
inductive FJRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X) (t : 𝔸)
    (P Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Z : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Z) (r : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩, q) →
      FJRel M sem E t P Q κs c r p 3
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩, q)
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D', σ, q) →
      FJRel M sem E t P Q κs c r p 2 (D, τ, q) (D', σ, q)
  | ahead {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} : Join pp (hdl W a Q) pp' → Join pp px ps →
      AheadRelD16 sem E t a Q px (joinN a r) r pp' ps n u w →
      (n = 1 → u.2.1.th.val a = some (Q, .stopped px)) → FJRel M sem E t P Q κs c r p n u w

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- Match the serial thread against a sound split pool until the child stops and the parent joins.
-/
inductive JFRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    (Z : Type u) (r : Tree (thrSigF 𝔸 Fml S).R X) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t (D, σ, q) → Sound M sem E (D', τ, q) →
      Known E D σ q → Fits sem τ (E.part q) →
      JFRel M sem E t Q κs Z r 0 (D, σ, q) (D', τ, q)
  | done {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} : w.1 ⊆ u.1 → w.2 = u.2 →
      JFRel M sem E t Q κs Z r 0 u w

end Sim

end Ve04d168e.SC.Pool

end SSA
