module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Budget

/-! Replay a complete CAS schedule with a continuation installed in main.
The children end at stop, so binding the tree does not change either child. -/

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {σ : St A (Atomic.asig A) X} {vs : Views A} {m n : Mem A}
    {c d : St A (Atomic.asig A) X × Views A} {B : Finset A}
    {V U : RA.View A} {x : X} {out : Val A → X} {k : ℕ}
    (f : X → Program A X) (eqv : ∀ (π : FinPerm A) x, π • f x = f (π • x))

private noncomputable def extend (σ : St A (Atomic.asig A) X) :=
  σ.setTree Thr.main (Tree.bind σ.main.1 f)

omit [Infinite A] in
private theorem extend_main (t : Program A X) (h : HasSupp t) :
    extend f (σ.setTree Thr.main t) = σ.setTree Thr.main (Tree.bind t f) := by
  obtain ⟨_, ht⟩ := h
  change σ.setTree Thr.main (Tree.bind (Tree.fs A t).1 f) = _
  rw [Tree.fs_val ht]

omit [Infinite A] in
private theorem extend_child (a : A) (t : Program A X) :
    extend f (σ.setTree (.inl a) t) = (extend f σ).setTree (.inl a) t := by
  unfold extend
  simp only [St.setTree, St.thr_mk]
  split <;> rfl

omit [Infinite A] [DecidableEq A] [Nominal A X] in
private theorem child_bind (l : A) (v : Val A) : Tree.bind (child l v) f = child l v := by
  unfold child
  rw [Tree.bind_node]
  apply congrArg (Tree.node _)
  funext _
  refine (Tree.bind_node _ _ _).trans ?_
  exact congrArg (Tree.node _) (funext fun e => e.elim)

include eqv

omit [Infinite A] in
private theorem commute (π : FinPerm A) (t : Program A X) :
    π • Tree.bind t f = Tree.bind (π • t) f := by
  rw [Tree.smul_bind]
  simp only [eqv, smul_inv_smul]

omit [Infinite A] in
private theorem bind_support {t : Program A X} (h : HasSupp t) : HasSupp (Tree.bind t f) :=
  ⟨h.choose, fun π fix => by rw [commute f eqv, h.choose_spec π fix]⟩

private theorem extend_supp : supp (𝔸 := A) (extend f σ) ⊆ supp σ := by
  apply supp_subset
  intro π fix
  have orig := supp_supports σ π fix
  change π • St.mk (Tree.fs A (Tree.bind σ.main.1 f)) σ.thr σ.lk = _
  rw [St.smul_mk, Tree.smul_fs, commute f eqv]
  change extend f (π • σ) = _
  rw [orig]

omit [Infinite A] in
private theorem new_node {a : (thrSig A (Atomic.asig A)).Act}
    {κ : (thrSig A (Atomic.asig A)).R a → Program A X}
    (h : σ.tree Thr.main = some (Tree.node a κ)) :
    (extend f σ).tree Thr.main = some (Tree.node a fun b => Tree.bind (κ b) f) := by
  unfold extend
  have old : σ.main.1 = _ := Option.some.inj h
  rw [old, St.tree_setTree_self σ.main_mem_threads (bind_support f eqv (St.hasSupp_tree h)),
      Tree.bind_node]

private theorem replay (h : Budget c m k) (hs : RPoolStep (Atomic.mach A) c m B d n) :
    RPoolStep (Atomic.mach A) (extend f c.1, c.2) m B (extend f d.1, d.2) n := by
  obtain ⟨main, plan, kids, seen⟩ := h
  rename_i σ vs o D kidsLeft cost u
  cases hs
  case base =>
    rename_i i kind arg κ b W here fresh freshV act
    have fr := fresh.mono_right (extend_supp f eqv)
    cases i with
    | inl a =>
      rw [extend_child]
      exact .base here act fr freshV
    | inr _ =>
      have next := extend_main (σ := σ) f (κ b) (hasSupp_sub (St.hasSupp_tree here) b)
      change RPoolStep _ _ _ _ (extend f (σ.setTree Thr.main (κ b)), _) _
      rw [next]
      exact .base (new_node f eqv here) act fr freshV
  all_goals
    have here := ‹σ.tree _ = _›
    have supp := St.hasSupp_tree here
    rcases kids.actor main here with ⟨rfl, eq⟩ | ⟨i, l, v, rfl, _, rfl, eq⟩ | eq
  all_goals try
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  all_goals
    cases plan <;> first
      | exact (Tree.ret_ne_node _ _ _ eq.symm).elim
      | have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
        cases kinds
  case fork.inl.fork.refl =>
    rename_i κ a fresh fv fm _ l kPlan cost kid next
    cases Tree.node_inj eq
    have fr : a ∉ Nom.supp (𝔸 := A) (extend f σ) := fun h => fresh (extend_supp f eqv h)
    have sub := RPoolStep.fork (MR := Atomic.mach A) (new_node f eqv here) fr fv fm
    obtain ⟨v, childEq⟩ := kid
    have same : Tree.bind (κ (.inr .unit)) f = κ (.inr .unit) := by rw [childEq, child_bind]
    change RPoolStep _ _ _ _ ((extend f (σ.setTree Thr.main (κ (.inl a)))).addThr a _, _) _
    rw [extend_main f _ (hasSupp_sub supp (.inl a))]
    simp only [same] at sub
    exact sub
  case join.inl.join.refl =>
    rename_i a κ ready _ _ _ _ cost _ next
    change RPoolStep _ _ _ _ ((extend f (σ.setTree Thr.main (κ .unit))).dropThr a, _) _
    rw [extend_main f _ (hasSupp_sub supp .unit)]
    exact .join (new_node f eqv here) ready

private theorem replay_run (h : Budget c m k) (run : RPoolExitsV (Atomic.mach A) c m B x U n) :
    ∃ (σ : St A (Atomic.asig A) X) (vs : Views A), σ.Done x ∧ vs.view Thr.main = U ∧
      RPoolReaches (Atomic.mach A) (extend f c.1, c.2) m (σ.setTree Thr.main (f x), vs) n := by
  induction run generalizing k with
  | done hd =>
    refine ⟨_, _, hd, rfl, ?_⟩
    unfold extend
    rw [hd.1, Tree.ret_bind]
    exact .refl ..
  | step hs _ ih =>
    obtain ⟨_, h', _⟩ := h.step hs
    obtain ⟨σ, vs, done, view, tail⟩ := ih h'
    exact ⟨σ, vs, done, view, .step (replay f eqv h hs) tail⟩

theorem continue_reaches (hs : HasSupp (program out))
    (run : RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n) :
    ∃ (σ : St A (Atomic.asig A) X) (vs : Views A), σ.Done x ∧ vs.view Thr.main = U ∧
      RPoolReaches (Atomic.mach A) (St.init (Tree.bind (program out) f), Views.init V) m
        (σ.setTree Thr.main (f x), vs) n := by
  have e : extend f (St.init (program out)) = St.init (Tree.bind (program out) f) :=
    extend_main (σ := St.init (program out)) f _ hs
  rw [← e]
  exact replay_run f eqv (Budget.initial hs) run

end SSA.CASWinners.Flip.Proofs
