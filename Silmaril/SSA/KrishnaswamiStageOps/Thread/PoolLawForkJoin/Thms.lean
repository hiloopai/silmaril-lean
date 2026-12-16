module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageOps.Thread.PoolLawForkJoin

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

/-! ## A thread that has stopped stays so -/

/-- A node of a thread leaves a thread that has stopped as it is, or takes it off the table. -/
theorem TAct.th_stopped {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {a : 𝔸}
    {Q : Fml} {pq : Part 𝔸 W Fml} (h : TAct sem T p l T' p')
    (ha : T.th.val a = some (Q, .stopped pq)) :
    T'.th.val a = some (Q, .stopped pq) ∨ T'.th.val a = none :=
  TAct.proof_th_stopped h ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step leaves a thread that has stopped as it is, or takes it off the table. -/
theorem Step.th_stopped {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ')
    (ha : σ.th.val a = some (Q, .stopped pq)) :
    σ'.th.val a = some (Q, .stopped pq) ∨ σ'.th.val a = none :=
  Step.proof_th_stopped h ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move of the environment leaves a thread that has stopped as it is, or takes it off the
table. -/
theorem Move.th_stopped {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} (h : Move sem σ g l σ' g')
    (ha : σ.th.val a = some (Q, .stopped pq)) :
    σ'.th.val a = some (Q, .stopped pq) ∨ σ'.th.val a = none :=
  Move.proof_th_stopped h ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step or a move of a pool beside an environment leaves a thread that has stopped as it is, or
takes it off the table. -/
theorem sys_tr_th_stopped {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {a : 𝔸} {Q : Fml}
    {pq : Part 𝔸 W Fml} (h : (sys M sem E).tr u u')
    (ha : u.2.1.th.val a = some (Q, .stopped pq)) :
    u'.2.1.th.val a = some (Q, .stopped pq) ∨ u'.2.1.th.val a = none :=
  proof_sys_tr_th_stopped h ha

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- In a pool that is behind by the `join` of `a`, where `a` has stopped or has no entry, `a` has stopped. -/
theorem AheadRelD16.stopped_of {t a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
    {c₀ c : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {m : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : AheadRelD16 sem E t a Q pq c₀ c p p' m u w)
    (hm : m = 1)
    (ha : u.2.1.th.val a = some (Q, .stopped pq) ∨ u.2.1.th.val a = none) :
    u.2.1.th.val a = some (Q, .stopped pq) :=
  AheadRelD16.proof_stopped_of h hm ha

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **The relation is kept.**  The `fork`, the `stop` of the child and the `join` are no steps of the
right. -/
theorem fj_stopped_isim (hc : Tree.ChildStops c) :
    (sys M sem E).ISim (sys M sem E) (FJStoppedRel M sem E t P Q κs c r p) :=
  proof_fj_stopped_isim hc

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem FJStoppedRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJStoppedRel M sem E t P Q κs c r p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  FJStoppedRel.proof_same h

end Sim

end Pool

end SSA
