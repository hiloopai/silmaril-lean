module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.Thread.PoolLawForkPast

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkPast.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Nom.FinPerm

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-- A set with two names is the same with the two swapped. -/
theorem map_swap_of_mem {a b : 𝔸} {s : Finset 𝔸} (ha : a ∈ s) (hb : b ∈ s) :
    s.map (swap a b).toEmbedding = s :=
  proof_map_swap_of_mem ha hb

end Nom.FinPerm

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Run

variable [MulAction (FinPerm 𝔸) E.Q] {a t : 𝔸} {Q : Fml} {px : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

/-- The names of a pool of one thread are known with another tree, if the names of the tree
are. -/
theorem Known.one_tree {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q}
    (hK : Known E D (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hc : Supports (↑D : Set 𝔸) c') :
    Known E D (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q :=
  Known.proof_one_tree hK hc

/-- **The steps of the parent alone along `x` are steps of the thread of the other pool along `x`**,
with the same results: the thread has the part of the child besides.  The names of the other
pool are known, and the id of the child is not among them, before the steps and after them. -/
theorem FJThr.trun_par_down (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : Tree (thrSigF 𝔸 Fml S).R Zd}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zd} (h : TRun M sem E t k' x u y u') :
    ∀ {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸} {pp pp' ps : Part 𝔸 W Fml},
      FJThr a t Q (x.bind k) (x.bind k') ca pp pp' px ps σ u.2.1 → Known E D σ u.2.2 →
      a ∉ D → D ⊆ u.1 → a ∈ u.1 →
      ∃ (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (pp₁ pp₁' ps₁ : Part 𝔸 W Fml),
        TRun M sem E t k x (D, σ, u.2.2) y (D₁, σ₁, u.2.2) ∧ u'.2.2 = u.2.2 ∧
        FJThr a t Q (k y) (k' y) ca pp₁ pp₁' px ps₁ σ₁ u'.2.1 ∧ Known E D₁ σ₁ u.2.2 ∧
        a ∉ D₁ ∧ D₁ ⊆ u'.1 :=
  @FJThr.proof_trun_par_down 𝔸 _ _ S W _ Fml _ sem X _ _ _ M E _ a t Q px ca Zd k k' hW hI hsem x u u' y h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **The steps of the thread of the other pool along `x` are steps of the parent along `x`**, with
the same results, if the parent is safe with its part, and the id of the child is not among the
names known after the steps.  The parent is safe after them, and the pool fits. -/
theorem FJThr.trun_par_up {x : Tree (thrSigF 𝔸 Fml S).R Zd}
    {Qr : Set (X × Part 𝔸 W Fml)} {Sp : Set (Part 𝔸 W Fml)}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zd} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {pp pp' ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) (x.bind k') ca pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) →
      M.SafeDRev sem (fun _ => Qr) (fun _ => Sp) Dτ (x.bind k') pp' →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) (k' y) ca pp₁ pp₁' px ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) ∧
        M.SafeDRev sem (fun _ => Qr) (fun _ => Sp) Dτ₁ (k' y) pp₁' :=
  @FJThr.proof_trun_par_up 𝔸 _ _ S W _ Fml _ sem X _ _ _ M E a t Q px ca Zd k k' x Qr Sp u u' y h

end Run

section Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} {G : Finset 𝔸}

/-- States in the relation have the same state of the environment, and the pools have a thread. -/
theorem LkRel.same {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LkRel M sem E G t P Q κ u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) :=
  LkRel.proof_same h

/-- **The moves of a pool whose one thread is at a `fork` are moves of the pool after the `fork`; and
the pool after its own `fork`, with the two ids swapped, is that pool.** -/
theorem lk_lead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) :
    (sys M sem E).Lead (sys M sem E) (LkRel M sem E G t P Q κ) (ShLeB387 M sem E G) :=
  proof_lk_lead hW hE hsem hN

/-- **A pool whose one thread is at a `fork` shows no more than the pool after the `fork`**, with an id
that the first knows and does not have, up to a renaming that fixes the names `G`. -/
theorem fork_late (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LkRel M sem E G t P Q κ u v) : ShLeB387 M sem E G u v :=
  proof_fork_late hW hE hsem hN h

end Late

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {cc : Tree (thrSigF 𝔸 Fml S).R X} {Zd : Type u} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **After the `fork` the pool that has forked shows no more than the other.**  The parent runs `d`
first; its steps are steps of the thread of the other pool, which then forks with the same
id. -/
theorem fork_past_switch [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hloc : Machine.Acts (M.LocalNode Fml) d)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qd : PostT 𝔸 W Fml Zd) (Sd : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qd Sd D₀ d pp m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : GoodRev M sem D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p),
      tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r), p), tk, out, rest⟩,
        q) u') :
    ShLeB387 M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind d fun x =>
        Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x), p), tk, out, rest⟩, q) :=
  proof_fork_past_switch hW hE hI hP hsem hloc htot hs' hD hD₀ hGD hK hG hstep

/-- **What `fork c (a. d; x. r a x)` shows, `d; x. fork c (a. r a x)` shows**, at each part with which both are
safe, for a `d` of actions of the model that do not consult the frame, safe in the total mode
with the part that the parent keeps. -/
theorem LeSRev.fork_past [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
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
  LeSRev.proof_fork_past hW hE hI hP hsem hloc htot hs hs'

/-- **What `d; x. fork c (a. r a x)` shows, `fork c (a. d; x. r a x)` shows**, at each part with which both are
safe, for a `d` of actions of the model that do not consult the frame, safe in the total mode
with the part that the parent keeps. -/
theorem LeSRev.past_fork [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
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
  LeSRev.proof_past_fork hW hE hI hP hsem hloc htot hs hs'

/-- **`fork-past`**: `fork[P, Q] c (a. d; x. r a x) ≃ d; x. fork[P, Q] c (a. r a x)`, at each part with which both
are safe, for a thread that does not stop and a `d` of actions of the model that do not consult
the frame, safe in the total mode with the part that the parent keeps. -/
theorem EquivSRev.fork_past [Nominal 𝔸 Zd] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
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
    EquivSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fpK cc d r))
      (Tree.bind d fun x => Tree.node ⟨.inr .fork, (P, Q)⟩ (fpR cc r x)) p :=
  ⟨LeSRev.fork_past hW hE hI hP hsem hloc htot hs hs',
    LeSRev.past_fork hW hE hI hP hsem hloc htot hs hs'⟩

end Law

end Pool

end SSA
