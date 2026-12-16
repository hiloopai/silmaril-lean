module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoin.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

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

/-- The pool of `fork c (a. join a; r)` and the pool of `c ; r`, along a run of the first: before the `fork`; in
the middle of the body; and after it, when the first is behind by the `join`, of a child that has
stopped. -/
inductive FJStoppedRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X) (t : 𝔸)
    (P Q : Fml)
    (κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X)
    {Z : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Z) (r : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) :
    ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  /-- before the `fork` -/
  | start {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q} : D' ⊆ D →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Tree.bind c fun _ => r) p →
      FJStoppedRel M sem E t P Q κs c r p 3
        (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r), p), tk, out, rest⟩, q)
        (D', ⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩, q)
  /-- in the middle of the body -/
  | mid {D D' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} {x : Tree (thrSigF 𝔸 Fml S).R Z} : D' ⊆ D → a ∈ D →
      FJMid a t Q κs r pp pp' x px ps σ τ → Tree.ChildStops x →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Tree.bind x fun _ => r) ps →
      FJStoppedRel M sem E t P Q κs c r p 2 (D, τ, q) (D', σ, q)
  /-- the child has stopped -/
  | ahead {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {a : 𝔸}
      {pp pp' px ps : Part 𝔸 W Fml} : Join pp (hdl W a Q) pp' → Join pp px ps →
      AheadRelD16 sem E t a Q px (joinN a r) r pp' ps n u w →
      (n = 1 → u.2.1.th.val a = some (Q, .stopped px)) → FJStoppedRel M sem E t P Q κs c r p n u w

end Pool

end SSA
