module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackHeap.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackAct

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackAct.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
/-- The ghost after a step that makes no entry. -/
theorem BkGh.made_empty (gh : BkGh 𝔸) (t : 𝔸) : gh.made t ∅ = gh :=
  BkGh.proof_made_empty gh t

omit [Infinite 𝔸] in
/-- The permutation of a list of bindings takes a name to itself or to a component of a pair of the
list. -/
theorem bdPerm_mem (L : List (𝔸 × 𝔸)) (a : 𝔸) :
    bdPerm L a = a ∨ bdPerm L a ∈ (L.map Prod.fst).toFinset ∨
      bdPerm L a ∈ (L.map Prod.snd).toFinset :=
  proof_bdPerm_mem L a

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A finite map that a permutation fixes: its cell at the permuted name. -/
theorem FMap.val_apply_of_fix {β : Type*} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸}
    {m : FMap 𝔸 β} (h : π • m = m) (a : 𝔸) : m.val (π a) = (m.val a).map fun b => π • b :=
  FMap.proof_val_apply_of_fix h a

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A finite map whose cells at the permuted names are the permuted cells is fixed. -/
theorem FMap.smul_eq_of_apply {β : Type*} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸}
    {m : FMap 𝔸 β} (h : ∀ a, m.val (π a) = (m.val a).map fun b => π • b) : π • m = m :=
  FMap.proof_smul_eq_of_apply h

omit [Infinite 𝔸] in
/-- A support of a state of an environment with bindings supports the state of its rest layer. -/
theorem supports_lzOf {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Set 𝔸}
    {q : Q ⊕ (Q × Part 𝔸 W Fml)} (h : Supports s q) : Supports s (lzOf q) :=
  proof_supports_lzOf h

omit [Infinite 𝔸] in
/-- Reading a tree at the type of the results of the rest is equivariant. -/
theorem smul_bind_fz (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z) (π : FinPerm 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R Z) :
    π • Tree.bind c (fun z => Tree.ret (fz z)) = Tree.bind (π • c) (fun z => Tree.ret (fz z)) :=
  proof_smul_bind_fz hfz π c

/-- **The names known support the pool of the liberal environment of the target**: it is determined by the
old threads, the pool of the source and `Pc`, equivariantly. -/
theorem BackLib.supports_pool {Q : Type u} (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z)
    {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml}
    {x' : LibSt 𝔸 S W Fml Y Q} (hL : BackLib fz U Pc D σ o gE x')
    (ho : Supports (↑D : Set 𝔸) o.pool) (hσ : Supports (↑D : Set 𝔸) σ) (hPc : Pc ⊆ D) :
    Supports (↑D : Set 𝔸) x'.pool :=
  BackLib.proof_supports_pool hfz hL ho hσ hPc

/-- **Case 1a: a step of a thread of the pool that is an action of the model.**  The target has a
finite run, of one move of the liberal environment, to a state in the relation with the state after
the step; the pool of the rest stays, and the ghost is as it was. -/
theorem back_step_base (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hfz : ∀ (π : FinPerm 𝔸) (z : Z), fz (π • z) = π • fz z)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs).Q}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    {z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸} {k : S.Kind} {a : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml}
    (hB : LzBack M sem E fz own G bs gh D σ ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D' σ' x')
    (hK : Known (Env.lazyOf M sem E G Rs) D σ q)
    (hfit : FitsAt sem σ ((Env.lazyOf M sem E G Rs).part q) z)
    (hst : Step M sem σ ((Env.lazyOf M sem E G Rs).part q) t B N σ₁)
    (hd : Disjoint B (D ∪ supp z.1))
    (hbase : σ.pool.val t = some (Tree.node ⟨.inl k, a⟩ κ, p))
    (hsafe : SafeActs M σ) (hout : σ.out = FMap.empty) :
    ∃ (D'' : Finset 𝔸) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ', x'') ∧
      LzBack M sem E fz own G bs gh (D ∪ N ∪ supp z.1) σ₁
        ((Env.lazyOf M sem E G Rs).part q) (lzOf q) D'' σ' x'' :=
  proof_back_step_base hW hM hI hfz hB hK hfit hst hd hbase hsafe hout

end SSA.V35c1ddb8.SC.Pool
