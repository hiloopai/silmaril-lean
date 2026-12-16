module

public import Silmaril.SSA.Refinement.LocalOutcomes.Defs
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolEnv.Thms
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Base
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Names
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Fault
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Table
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Progress

/-! # Which outcomes of a thread are steps of its pool?

New Silmaril proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.1, 4.11 at
`a2ebf544f396e3308a97fe978015623e04822480`. See NOTICES/KrishnaswamiSSA.
-/

public section

universe u

namespace SSA.Pool.LocalOutcomes

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {p g z : Part 𝔸 W Fml}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

/-! ## Actions and their outcomes -/

section

variable {a : S.Act} {h w : W}

/-- The local action test is exactly the frame condition of `SafeDF.base` without its continuation. -/
theorem not_actionFault_iff :
    ¬ ActionFault M D a h ↔ ∀ g w, Join h g w → M.step a w ≠ none ∧
      ∀ B b v, M.ActStep a w B b v → Disjoint B D → ∃ h', Join h' g v :=
  Proofs.not_actionFault_iff

/-- For a persistent action whose names are known, it suffices to check the owned state alone. -/
theorem actionFault_iff_of_pers [∀ k, Nominal 𝔸 (S.Arg k)]
    (hp : M.PersAct a) (ha : supp a ⊆ D) : ActionFault M D a h ↔ M.step a h = none :=
  Proofs.actionFault_iff_of_pers hp ha

/-- Under W1 the local fault test is independent of the known set. No machine law is used. -/
theorem actionFault_iff_empty (hw : NomSepAlg.W1 𝔸 W) :
    ActionFault M D a h ↔ ActionFault M ∅ a h :=
  Proofs.actionFault_iff_empty hw

/-- With W1 and persistence, testing the part alone works for any known set. -/
theorem actionFault_iff_of_w1_pers [∀ k, Nominal 𝔸 (S.Arg k)]
    (hw : NomSepAlg.W1 𝔸 W) (hp : M.PersAct a) :
    ActionFault M D a h ↔ M.step a h = none :=
  Proofs.actionFault_iff_of_w1_pers hw hp

/-- Every outcome has a representative fresh for the whole state and any specified finite set. -/
theorem fresh_outcome {O : Set (Res 𝔸 (S.Ret a.kind × W))} (he : M.step a w = some O)
    (o : Res 𝔸 (S.Ret a.kind × W)) (E : Finset 𝔸) :
    o ∈ O ↔ ∃ B b v, M.ActStep a w B b v ∧ Disjoint B E ∧ Res.mk B (b, v) = o :=
  Proofs.fresh_outcome he o E

variable {k : S.Kind} {v : S.Arg k}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {B N : Finset 𝔸} {b : S.Ret k} {w' : W} {σ' : Cfg 𝔸 S W Fml X}

/-- Exact inversion and construction, even for a thread that faults locally.
The other slots must retain their part of the successor. -/
theorem base_step_iff (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    {e : Part 𝔸 W Fml} (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) :
    Step M sem σ g t B N σ' ↔ ∃ b w' h', M.ActStep ⟨k, v⟩ z.1 B b w' ∧ Join h' e.1 w' ∧
      N = supp z.1 ∪ supp (b, w') ∧ σ' = σ.setThr t (κ b) (h', p.2) :=
  Proofs.base_step_iff hf ht he

/-- Every admissible representative gives its specified reply, state, learned names and a fitting successor. -/
theorem base_step (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (nf : ¬ ActionFault M D ⟨k, v⟩ p.1) (st : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h', Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  Proofs.base_step hf ht nf st hd

/-- All and only the machine outcomes, up to bound names. Each can be
realized by an actual pool step avoiding both the known set and any extra finite set. -/
theorem base_outcomes (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (nf : ¬ ActionFault M D ⟨k, v⟩ p.1) (E : Finset 𝔸) :
    ∃ O, M.step ⟨k, v⟩ z.1 = some O ∧ ∀ o, o ∈ O ↔ ∃ B b w' h',
      Disjoint B (D ∪ E) ∧ Res.mk B (b, w') = o ∧ M.ActStep ⟨k, v⟩ z.1 B b w' ∧
      Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  Proofs.base_outcomes hf ht nf E

/-- A specified fresh action outcome also steps beside the environment, with the exact new knowledge. -/
theorem base_eStep {Q : Type u} {part : Q → Part 𝔸 W Fml} {q : Q}
    (hf : FitsAt sem σ (part q) z) (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (nf : ¬ ActionFault M D ⟨k, v⟩ p.1) (st : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h', EStep M sem part (D, σ, q)
      (D ∪ supp z.1 ∪ supp (b, w'), σ.setThr t (κ b) (h', p.2), q) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) (part q) (w', z.2) :=
  Proofs.base_eStep hf ht nf st hd

end

/-! ## Local faults and safety -/

section

variable {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
  {o : Option Fml}

/-- A node faults exactly when its own resource check fails. -/
theorem threadFault_node :
    ThreadFault M sem D o (Tree.node a κ) p ↔ ¬ Permitted M sem D o p a :=
  Proofs.threadFault_node

/-- On a fitting pool the local test subsumes all the original faults.
Only actions of the model can contribute further faults. -/
theorem localFault_iff (hf : Fits sem σ g) :
    LocalFault M sem D σ ↔ Fault M sem σ g ∨
      ∃ (t : 𝔸) (k : S.Kind) (v : S.Arg k), ∃ κ p, σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) ∧
        ActionFault M D ⟨k, v⟩ p.1 :=
  Proofs.localFault_iff hf

variable [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {R : SafeRelD 𝔸 S W Fml X}

/-- One unfolding of safety suffices to rule out the local action fault. -/
theorem safeDF_not_actionFault {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDF sem R Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p) : ¬ ActionFault M D ⟨k, v⟩ p.1 :=
  Proofs.safeDF_not_actionFault hs

/-- A good pool cannot fault locally, for arbitrary indexed return postconditions. -/
theorem goodQ_not_localFault {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hg : GoodQ M sem Qr D σ g) : ¬ LocalFault M sem D σ :=
  Proofs.goodQ_not_localFault hg

/-- The exclusion holds after every finite trace of a good pool, including all its peer moves. -/
theorem run_not_localFault (hg : Good M sem D σ g)
    {trace : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)}
    {E : Finset 𝔸} {τ : Cfg 𝔸 S W Fml X} {g' : Part 𝔸 W Fml}
    (h : Run M sem D σ g trace E τ g') : ¬ LocalFault M sem E τ :=
  Proofs.run_not_localFault hg h

/-- Every state reachable from a good pool beside an environment is free of local faults. -/
theorem reach_not_localFault {E : Pool.Env 𝔸 W Fml X}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hg : Good M sem s.1 s.2.1 (E.part s.2.2)) (hr : (sys M sem E).Reach s s') :
    ¬ LocalFault M sem s'.1 s'.2.1 :=
  Proofs.reach_not_localFault hg hr

/-- The safety clause at the refinement revision (including precision on release) excludes an action fault. -/
theorem safeDFRev_not_actionFault {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDFRev sem R Q Sp D (Tree.node ⟨.inl k, v⟩ κ) p) : ¬ ActionFault M D ⟨k, v⟩ p.1 :=
  Proofs.safeDFRev_not_actionFault hs

/-- Revised indexed safety excludes all local pool faults. -/
theorem goodQRev_not_localFault {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hg : GoodQRev M sem Qr D σ g) : ¬ LocalFault M sem D σ :=
  Proofs.goodQRev_not_localFault hg

/-- In the revised safety domain this exclusion holds at every reachable environment endpoint. -/
theorem reachRev_not_localFault {E : Pool.Env 𝔸 W Fml X}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hg : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) (hr : (sys M sem E).Reach s s') :
    ¬ LocalFault M sem s'.1 s'.2.1 :=
  Proofs.reachRev_not_localFault hg hr

end

/-! ## Fresh thread and lock names -/

section

variable {Q P : Fml} {i : 𝔸} {q r e : Part 𝔸 W Fml}

/-- Fork admits each allowed split and each id fresh for the pool, outbox, thread table and run tokens. -/
theorem fork_step {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p))
    (prec : Precise sem P) (hq : q ∈ sem P) (hj : Join q r p)
    (live : i ∉ σ.pool.dom) (out : i ∉ σ.out.dom) (tab : σ.th.val i = none) (tok : i ∉ z.2.2.2.dom) :
    ∃ r', Step M sem σ g t {i} {i}
      ((((σ.setThr i (κ (.inr PUnit.unit)) q).withTbl (σ.toTbl.thIns i (Q, .running))).setThr t
        (κ (.inl i)) r').setTok i Q) :=
  Proofs.fork_step hf ht prec hq hj live out tab tok

/-- New lock admits each allowed split and each name absent from the lock table. -/
theorem newlock_step {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, P⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, P⟩ κ, p))
    (prec : Precise sem P) (hq : q ∈ sem P) (hj : Join q r p) (tab : σ.lk.val i = none) :
    ∃ r', Step M sem σ g t {i} {i}
      ((σ.withTbl (σ.toTbl.lkIns i (P, .free q))).setThr t (κ i) r') :=
  Proofs.newlock_step hf ht prec hq hj tab

end

/-! ## Trichotomy -/

section

omit [Nominal 𝔸 Fml] in
/-- Waiting depends on the head, the tables and the current whole. -/
theorem waits_node {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} {w : W} :
    Waits M σ w (Tree.node a κ) ↔ NodeWaits M σ w a :=
  Proofs.waits_node

/-- A waiting thread has no pool step, even before imposing any extra freshness test. -/
theorem step_not_waits {B N : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (st : Step M sem σ g t B N σ') :
    ¬ Waits M σ z.1 c :=
  Proofs.step_not_waits hf ht st

/-- In a fitting pool, a locally fault-free thread has a step outside
any finite set exactly when it is neither at bottom nor waiting. -/
theorem canStep_iff (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (nf : ¬ ThreadFault M sem D (σ.tok.val t) c p) (E : Finset 𝔸) :
    CanStep M sem E σ g t ↔ c ≠ ⊥ ∧ ¬ Waits M σ z.1 c :=
  Proofs.canStep_iff hf ht nf E

/-- Refinement §4.11 (T), for an active thread away from bottom.
Fault takes priority in the classification. It does not remove transitions.
See `base_outcomes`, `fork_step` and `newlock_step` for the individual choices. -/
theorem trichotomy (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) (nb : c ≠ ⊥) :
    ThreadFault M sem D (σ.tok.val t) c p ∨
      ¬ ThreadFault M sem D (σ.tok.val t) c p ∧
        ((Waits M σ z.1 c ∧ ¬ CanStep M sem ∅ σ g t) ∨
          (¬ Waits M σ z.1 c ∧ ∀ E, CanStep M sem (D ∪ E) σ g t)) :=
  Proofs.trichotomy hf ht nb

/-- In a fault-free fitting pool without bottom, absence of internal steps
is equivalent to every live thread waiting. This also holds for the empty pool. -/
theorem all_wait_iff (hf : FitsAt sem σ g z) (nf : ¬ LocalFault M sem D σ)
    (nb : ∀ t p, σ.pool.val t ≠ some (⊥, p)) (E : Finset 𝔸) :
    (∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c) ↔
      ¬ ∃ t, CanStep M sem E σ g t :=
  Proofs.all_wait_iff hf nf nb E

/-- The same characterization using the actual fresh internal steps beside an environment.
It says nothing about whether the environment can move. -/
theorem no_eStep_iff {Q : Type u} {part : Q → Part 𝔸 W Fml} {q : Q}
    (hf : FitsAt sem σ (part q) z) (nf : ¬ LocalFault M sem D σ)
    (nb : ∀ t p, σ.pool.val t ≠ some (⊥, p)) :
    (¬ ∃ v, EStep M sem part (D, σ, q) v) ↔
      ∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c :=
  Proofs.no_eStep_iff hf nf nb

omit [Nominal 𝔸 Fml] in
/-- Under I0 only a held acquire or a running join can wait. -/
theorem waits_iff_of_progress (hI0 : ∀ a w, M.step a w ≠ some ∅) (w : W) :
    Waits M σ w c ↔
      (∃ ℓ : 𝔸, ∃ κ R, c = Tree.node ⟨.inr .acquire, ℓ⟩ κ ∧ σ.lk.val ℓ = some (R, .held)) ∨
      (∃ i : 𝔸, ∃ κ Q, c = Tree.node ⟨.inr .join, i⟩ κ ∧ σ.th.val i = some (Q, .running)) :=
  Proofs.waits_iff_of_progress hI0 w

/-- Bottom accounts for divergence. It satisfies none of the three node alternatives. -/
theorem at_bottom (ht : σ.pool.val t = some (⊥, p)) (w : W) :
    ¬ ThreadFault M sem D (σ.tok.val t) (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p ∧
      ¬ Waits M σ w ⊥ ∧ ¬ CanStep M sem ∅ σ g t :=
  Proofs.at_bottom ht w

/-- Refinement §4.1. Off bottom and without local faults, the joint system has no transition
exactly when every live thread waits and neither kind of environment move is possible. -/
theorem disabled_iff {E : Pool.Env 𝔸 W Fml X} {q : E.Q}
    (hf : FitsAt sem σ (E.part q) z) (nf : ¬ LocalFault M sem D σ) (nb : ¬ σ.AtBot) :
    (∀ v, ¬ (sys M sem E).tr (D, σ, q) v) ↔
      (∀ t c p, σ.pool.val t = some (c, p) → Waits M σ z.1 c) ∧
        (∀ b v, ¬ (sys M sem E).move (D, σ, q) b v) :=
  Proofs.disabled_iff hf nf nb

end

end SSA.Pool.LocalOutcomes
