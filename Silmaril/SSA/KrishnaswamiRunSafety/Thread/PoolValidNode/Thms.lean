module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolWeak.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidNode.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## A step that is not of `fork`, and no fault from one unfolding -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a thread that is not at `fork` makes no thread. -/
theorem Step.pool_dom_of_not_fork {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hnf : ∀ P Q κ p, σ.pool.val s ≠ some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    σ'.pool.dom ⊆ σ.pool.dom :=
  Step.proof_pool_dom_of_not_fork h hnf

/-- **A thread with one unfolding of safety does not fault**, if it is not at `stop`: each case of a
fault denies the first half of a clause, whatever the relation after the step. -/
theorem _root_.SSA.Machine.SafeDFRev.not_thrFault {R : SafeRelD 𝔸 S W Fml X} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
    (hs : M.SafeDFRev sem R Post Sp D c p)
    (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) : ¬ ThrFault M sem D c p o :=
  _root_.SSA.Machine.SafeDFRev.proof_not_thrFault hs hstop

/-! ## A pool of one thread, read twice as that thread beside the rest -/

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **A pool of one thread, with no result, as two readings.**  It is the thread beside `E` with the
rest of the pool, which has no thread and no result, so the same reading twice has nothing on the
right in both.  What validity gives at the start of the thread holds along the runs of the
reading, and the thread is never a thread of the pool beside. -/
theorem both_one (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hfit : Fits sem σ (E.part q)) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hpool : σ.pool.dom ⊆ {t}) (hout : σ.out.dom = ∅)
    (hval : ∀ g₁, Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t)
        (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) →
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) g₁ →
      Valid M sem (E.beside M sem fun _ => False) Post Sp t
        (D, Cfg.one σ.toTbl t c p (σ.tok.val t),
          (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q))) :
    Both M sem E (ParentAt M sem E Post Sp t) (ParentAt M sem E Post Sp t) (D, σ, q) :=
  proof_both_one hW hM hE hI hsem hK hfit ht hpool hout hval

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **A state with the reading twice is as validity asks.**  No thread faults, by (union).  A result
is on the left, and a thread at `stop` that is the thread of the reading is on the left. -/
theorem Both.okAt_one {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Both M sem E (ParentAt M sem E Post Sp t) (ParentAt M sem E Post Sp t) u) :
    OkAt M sem Post Sp t u.1 u.2.1 :=
  Both.proof_okAt_one h

/-! ## The pool until its thread steps -/

variable {D₀ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {t : 𝔸} {p : Part 𝔸 W Fml}
  {o : Option Fml}

/-- **Before the step the state is as validity asks**, if the thread does not fault and is not at
`stop`: there is no result. -/
theorem ForkPre.okAt_node (hnf : ¬ ThrFault M sem D₀ c p o)
    (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : ForkPre sem E D₀ c t p o u) :
    OkAt M sem Post Sp t u.1 u.2.1 :=
  ForkPre.proof_okAt_node hnf hstop h

/-- **A transition of the pool before the step of its thread**, at a node that is not `ret`, `stop` or
`fork`, with one unfolding of safety and validity on runs after the step.  A move of the
environment leaves the pool as it is.  The step leaves a pool of one thread, at the tree and the
part of the clause, which is valid: the reading twice. -/
theorem ForkPre.tr_node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hfork : ∀ P Q κ, c ≠ Tree.node ⟨.inr .fork, (P, Q)⟩ κ)
    (hs : M.SafeDFRev sem (fun Q Sp D c p => ValidRuns M sem Q Sp D c p) Post Sp D₀ c p)
    (hSp : StopOk sem Sp o) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ForkPre sem E D₀ c t p o u) (htr : (sys M sem E).tr u u') :
    ForkPre sem E D₀ c t p o u' ∨
      Both M sem E (ParentAt M sem E Post Sp t) (ParentAt M sem E Post Sp t) u' :=
  ForkPre.proof_tr_node hW hM hE hI hsem hret hstop hfork hs hSp h htr

/-! ## One unfolding of safety, with validity on runs after the step -/

omit [MulAction (FinPerm 𝔸) E.Q]

/-- **The nodes of one step.**  A tree that is not `ret`, `stop` or `fork`, with one unfolding of safety
and validity on runs after the step, is valid on runs. -/
theorem ValidRuns.of_step (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hret : ∀ x, c ≠ Tree.ret x) (hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hfork : ∀ P Q κ, c ≠ Tree.node ⟨.inr .fork, (P, Q)⟩ κ)
    (h : M.SafeDFRev sem (fun Q Sp D c p => ValidRuns M sem Q Sp D c p) Post Sp D₀ c p) :
    ValidRuns M sem Post Sp D₀ c p :=
  ValidRuns.proof_of_step hW hM hE hI hsem hret hstop hfork h

/-- **Validity on runs is closed under one unfolding of safety** ((J7)).  If the tree `c` has, with the
part `p`, what the clause of its node asks, with validity on runs where the clause has safety,
then `c` is valid on runs with `p`.  The postconditions grow with the names known. -/
theorem ValidRuns.fold (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (h : M.SafeDFRev sem (fun Q Sp D c p => ValidRuns M sem Q Sp D c p) Post Sp D₀ c p) :
    ValidRuns M sem Post Sp D₀ c p :=
  ValidRuns.proof_fold hW hM hE hI hsem hPost hSp h

/-! ## The rules, one by one ((J8)) -/

section Rules

variable {D : Finset 𝔸}

/-- **The rule of an action of the model.**  From the part and any frame the action steps, and each
outcome whose new names are apart from the names known keeps the frame, with a part from which
the tree after is valid on runs. -/
theorem ValidRuns.base (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          ValidRuns M sem Post Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2)) :
    ValidRuns M sem Post Sp D (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  ValidRuns.fold hW hM hE hI hsem hPost hSp
    (Machine.safeDF_baseRev (R := fun Q Sp D c p => ValidRuns M sem Q Sp D c p) hs h)

/-- **The rule of `stop`**: the part is in the second postcondition. -/
theorem ValidRuns.stop (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp D) :
    ValidRuns M sem Post Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  (Machine.SafeDRev.validRuns (Q := fun _ => (∅ : Set (X × Part 𝔸 W Fml))) (Sp := Sp)
    (fun _ _ _ => Set.Subset.rfl) hSp (Machine.safeD_stopRev hs hm)).conseq
    (fun _ => Set.empty_subset _) fun _ => Set.Subset.rfl

/-- **The rule of `join a`.**  The part has the handle of `a`, and the tree after is valid on runs with
the rest of the part and each part of the formula of the handle. -/
theorem ValidRuns.join (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' →
      ValidRuns M sem Post Sp (D ∪ supp pq) (κ PUnit.unit) p') :
    ValidRuns M sem Post Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  ValidRuns.fold hW hM hE hI hsem hPost hSp
    (Machine.safeDF_joinRev (R := fun Q Sp D c p => ValidRuns M sem Q Sp D c p) hs hj h)

/-- **The rule of `detach a`.**  The part has the handle of `a`, whose formula has only the empty
part, and the tree after is valid on runs with the rest of the part. -/
theorem ValidRuns.detach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : ValidRuns M sem Post Sp D (κ PUnit.unit) p₀) :
    ValidRuns M sem Post Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  ValidRuns.fold hW hM hE hI hsem hPost hSp
    (Machine.safeDF_detachRev (R := fun Q Sp D c p => ValidRuns M sem Q Sp D c p) hs hj he h)

/-- **The rule of `newlock[Rf]`.**  `Rf` is precise and the part has a part in it; the tree after is
valid on runs with the rest and the whole cell of the lock, which is new. -/
theorem ValidRuns.newlock (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {Rf : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      ValidRuns M sem Post Sp (insert ℓ D) (κ ℓ) p') :
    ValidRuns M sem Post Sp D (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  ValidRuns.fold hW hM hE hI hsem hPost hSp
    (Machine.safeDF_newlockRev (R := fun Q Sp D c p => ValidRuns M sem Q Sp D c p) hs hP hm hj h)

/-- **The rule of `acquire ℓ`.**  The part has a cell of `ℓ` that is not held, and the tree after is
valid on runs with the cell held and each part of the formula of the lock. -/
theorem ValidRuns.acquire (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      ValidRuns M sem Post Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    ValidRuns M sem Post Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  ValidRuns.fold hW hM hE hI hsem hPost hSp
    (Machine.safeDF_acquireRev (R := fun Q Sp D c p => ValidRuns M sem Q Sp D c p) hs hh hj h)

/-- **The rule of `release ℓ`.**  The part has a held cell of `ℓ`, whose formula is precise, and a part
of the formula; the tree after is valid on runs with the rest and the cell not held. -/
theorem ValidRuns.release (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true) (hpr : Precise sem cl.fml)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      ValidRuns M sem Post Sp D (κ PUnit.unit) p') :
    ValidRuns M sem Post Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  ValidRuns.fold hW hM hE hI hsem hPost hSp
    (Machine.safeDF_releaseRev (R := fun Q Sp D c p => ValidRuns M sem Q Sp D c p)
      hs hh hpr hj hm hj' h)

/-- **The rule of `destroy ℓ`.**  The part has the whole cell of `ℓ`, not held, and the tree after is
valid on runs with the rest of the part and each part of the formula of the lock. -/
theorem ValidRuns.destroy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hPost : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' →
      ValidRuns M sem Post Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    ValidRuns M sem Post Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  ValidRuns.fold hW hM hE hI hsem hPost hSp
    (Machine.safeDF_destroyRev (R := fun Q Sp D c p => ValidRuns M sem Q Sp D c p) hs hj h)

end Rules

/-! ## A tree that is safe, and then trees that are valid on runs ((J9)) -/

/-- **Safety of the first tree, validity on runs of the rest.**  The rule of `;` with (S) for the tree
on the left: a tree that is safe is valid on runs.  A step of the model that has a triple is
safe alone, so this is the rule of an operation followed by a family of trees. -/
theorem ValidRuns.safe_bind {Y Z : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {PostY : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    (hMid : ∀ D₁ D₂, D₁ ⊆ D₂ → Mid D₁ ⊆ Mid D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd D : Finset 𝔸} {a : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : M.SafeDRev sem Mid Sp D a p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D' →
      ValidRuns M sem PostY Sp D' (d z) r) :
    ValidRuns M sem PostY Sp D (Tree.bind a d) p :=
  ValidRuns.bind hW hM hE hI hsem hd hsd (Machine.SafeDRev.validRuns hMid hSp hc) hk

end Pool

end SSA
