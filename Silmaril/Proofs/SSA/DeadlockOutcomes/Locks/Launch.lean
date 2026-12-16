module

public import Silmaril.SSA.DeadlockOutcomes.Locks.Defs
import Silmaril.Proofs.SSA.DeadlockOutcomes.Locks.Mutex

/-!
# Closing the two-lock example

New proofs for the fresh lock and fork nodes of Krishnaswami’s actual scheduler.
-/

universe u

namespace SSA.DeadlockOutcomes.Locks.Proofs

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {w : W} {locks : Bool → 𝔸} {tid : 𝔸}

variable {σ σ' : St 𝔸 S PUnit} {ℓ m : 𝔸}
  {t : Tree (thrSig 𝔸 S).R PUnit} {B : Finset 𝔸} {v : W}

omit [Infinite 𝔸] in
private theorem smul_code (π : FinPerm 𝔸) (i : Bool) (cs : List Cmd) :
    π • code (S := S) (names ℓ m) i cs = code (names (π ℓ) (π m)) i cs := by
  induction cs with
  | nil =>
    cases i
    · simp [code, Tree.smul_ret]
    · simp only [code, ↓reduceIte]
      erw [Tree.smul_node_mk (S := thrSig 𝔸 S)]
      simp only [Tree.smul_ret]
      rfl
  | cons a cs ih =>
    cases a with
    | take k | give k =>
      simp only [code]
      erw [Tree.smul_node_mk (S := thrSig 𝔸 S)]
      simp only [ih]
      cases k <;> rfl

omit [Infinite 𝔸] in
private theorem smul_launch (π : FinPerm 𝔸) (swap : Bool) :
    π • launch (S := S) ℓ m swap = launch (π ℓ) (π m) swap := by
  unfold launch
  erw [Tree.smul_node_mk (S := thrSig 𝔸 S)]
  congr 1
  funext r
  cases r <;> exact smul_code π _ _

private noncomputable def second (ℓ : 𝔸) (swap : Bool) : Tree (thrSig 𝔸 S).R PUnit :=
  Tree.node ⟨.inr .newlock, PUnit.unit⟩ fun m => launch ℓ m swap

omit [Infinite 𝔸] in
private theorem smul_second (π : FinPerm 𝔸) (swap : Bool) :
    π • second (S := S) ℓ swap = second (π ℓ) swap := by
  unfold second
  erw [Tree.smul_node_mk (S := thrSig 𝔸 S)]
  congr 1
  funext r
  change 𝔸 at r
  change π • launch ℓ (π⁻¹ r) swap = _
  rw [smul_launch]
  rw [show π (π⁻¹ r) = r from π.toPerm.apply_symm_apply r]

omit [Infinite 𝔸] in
private theorem supported_launch (swap : Bool) : HasSupp (launch (S := S) ℓ m swap) :=
  ⟨{ℓ, m}, fun π h => by rw [smul_launch, h ℓ (by simp), h m (by simp)]⟩

omit [Infinite 𝔸] in
private theorem supported_second (swap : Bool) : HasSupp (second (S := S) ℓ swap) :=
  ⟨{ℓ}, fun π h => by rw [smul_second, h ℓ (by simp)]⟩

omit [Infinite 𝔸] in
private theorem supported_program (swap : Bool) :
    HasSupp (program (𝔸 := 𝔸) (S := S) swap) := by
  refine ⟨∅, fun π _ => ?_⟩
  unfold program
  erw [Tree.smul_node_mk (S := thrSig 𝔸 S)]
  congr 1
  funext r
  change 𝔸 at r
  change π • second (π⁻¹ r) swap = second r swap
  rw [smul_second]
  rw [show π (π⁻¹ r) = r from π.toPerm.apply_symm_apply r]

private abbrev Job (𝔸 : Type u) (S : ActSig.{u}) := Tree (thrSig 𝔸 S).R PUnit

/-- Both administrative nodes allocate a single fresh name. -/
private inductive Boot (𝔸 : Type u) (S : ActSig.{u})
  | lock (κ : 𝔸 → Job 𝔸 S)
  | fork (κ : 𝔸 ⊕ PUnit → Job 𝔸 S)

private noncomputable def Boot.tree : Boot 𝔸 S → Job 𝔸 S
  | .lock κ => Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ
  | .fork κ => Tree.node ⟨.inr .fork, PUnit.unit⟩ κ

private noncomputable def Boot.after (σ : St 𝔸 S PUnit) (a : 𝔸) : Boot 𝔸 S → St 𝔸 S PUnit
  | .lock κ => (σ.setTree Thr.main (κ a)).setLock a .free
  | .fork κ => (σ.setTree Thr.main (κ (.inl a))).addThr a (κ (.inr PUnit.unit))

private structure Solo (σ : St 𝔸 S PUnit) (b : Boot 𝔸 S) : Prop where
  threads : σ.threads = {Thr.main}
  main : σ.tree Thr.main = some b.tree

variable {b : Boot 𝔸 S}

omit [Infinite 𝔸] in
private theorem Solo.only (h : Solo σ b) {i : Thr 𝔸} (ht : σ.tree i = some t) :
    i = Thr.main ∧ t = b.tree := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [h.threads, Finset.mem_singleton] at hi
  subst i
  exact ⟨rfl, Option.some.inj (ht.symm.trans h.main)⟩

omit [Infinite 𝔸] in
private theorem Solo.head (h : Solo σ b) {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Job 𝔸 S} (ht : σ.tree i = some (Tree.node a κ)) :
    a.kind = .inr .newlock ∨ a.kind = .inr .fork := by
  have hh := (h.only ht).2
  cases b
  · exact .inl (Tree.node_kind_eq hh)
  · exact .inr (Tree.node_kind_eq hh)

private theorem Solo.mkStep (h : Solo σ b) {a : 𝔸} (hσ : a ∉ supp σ) (hw : a ∉ supp w) :
    M.PoolStep σ w {a} (b.after σ a) w := by
  cases b
  · exact .newlock h.main hσ hw
  · exact .fork h.main hσ hw

private theorem Solo.inv (h : Solo σ b) (hs : M.PoolStep σ w B σ' v) :
    ∃ a, a ∉ supp σ ∧ a ∉ supp w ∧ B = {a} ∧ v = w ∧ σ' = b.after σ a := by
  cases hs with
  | newlock ht hσ hw =>
    obtain ⟨rfl, eq⟩ := h.only ht
    cases b with
    | lock κ =>
      cases Tree.node_inj eq
      exact ⟨_, hσ, hw, rfl, rfl, rfl⟩
    | fork _ => cases Tree.node_kind_eq eq
  | fork ht hσ hw =>
    obtain ⟨rfl, eq⟩ := h.only ht
    cases b with
    | lock _ => cases Tree.node_kind_eq eq
    | fork κ =>
      cases Tree.node_inj eq
      exact ⟨_, hσ, hw, rfl, rfl, rfl⟩
  | base ht _ _ | join ht _ | detach ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    rcases h.head ht with he | he <;> cases he

private theorem Solo.noHere (h : Solo σ b) (a : Outcome (Res 𝔸 (PUnit.{u+1} × W))) :
    a ∉ here M σ w := by
  have hen : σ.Enabled Thr.main := by
    refine ⟨_, h.main, ?_⟩
    cases b
    · exact St.enabledT_newlock _ _
    · exact St.enabledT_fork _ _
  intro ha
  cases a with
  | exit r =>
    obtain ⟨x, hx, _⟩ := ha
    exact (St.not_done_of_enabled hen) ⟨x, hx⟩
  | diverge =>
    obtain ⟨_, ht⟩ := ha
    cases b <;> exact Tree.bot_ne_node _ _ (h.only ht).2
  | deadlock =>
    rcases ha with ⟨_, hn⟩ | ⟨_, _, _, _, ht, _⟩
    · exact hn _ hen
    · rcases h.head ht with he | he <;> cases he
  | fault =>
    cases ha with
    | base ht _ | join ht _ | detach ht _ | acquire ht _ | release ht _ | destroy ht _ =>
      rcases h.head ht with he | he <;> cases he

private theorem unchanged {swap : Bool} {r : Outcome (Res 𝔸 (PUnit.{u+1} × W))}
    (hr : r ∈ results swap w) {a : 𝔸} (ha : a ∉ supp w) : restrict {a} r = r := by
  rcases hr with rfl | ⟨_, rfl⟩
  · rw [restrict, Res.nu_mk, Finset.union_empty]
    congr 1
    apply Res.mk_congr
    intro y hy
    have hz : supp (𝔸 := 𝔸) (PUnit.unit : PUnit.{u+1}) = ∅ :=
      Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))
    rw [supp_prod, hz, Finset.empty_union] at hy
    have hn : y ≠ a := fun he => ha (he ▸ hy)
    simp [hn]
  · rfl

private theorem Solo.results (h : Solo σ b) (swap : Bool)
    (ht : ∀ a ∉ supp σ, a ∉ supp w → pool M (b.after σ a) w = results swap w) :
    pool M σ w = results swap w := by
  ext r
  constructor
  · intro hr
    rcases pool_unfold.mp hr with hn | ⟨B, τ, v, r', hs, he, rfl⟩
    · exact (h.noHere r hn).elim
    obtain ⟨a, hσ, hw, rfl, rfl, rfl⟩ := h.inv hs
    rw [ht a hσ hw] at he
    rwa [unchanged he hw]
  · intro hr
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) σ ∪ supp w)
    rw [Finset.mem_union, not_or] at ha
    have hm := (ht a ha.1 ha.2).symm ▸ hr
    have := prepend (h.mkStep (M := M) ha.1 ha.2) hm
    rwa [unchanged hr ha.2] at this

/-- Start empty, allocate both locks, fork, and account for all fresh choices.
Exactly the swapped version has the additional deadlock outcome. -/
public theorem program_outcomes (swap : Bool) :
    pool M (St.init (program swap)) w = results swap w := by
  let first : Boot 𝔸 S := .lock (fun ℓ => second ℓ swap)
  have h₁ : Solo (St.init (program swap)) first :=
    ⟨St.threads_init _, St.tree_init_main (supported_program swap)⟩
  apply h₁.results swap
  intro ℓ _ _
  let s₂ := (St.init (second (S := S) ℓ swap)).setLock ℓ .free
  let b₂ : Boot 𝔸 S := .lock (fun m => launch ℓ m swap)
  have h₂ : Solo s₂ b₂ :=
    ⟨St.threads_init (second (S := S) ℓ swap), St.tree_init_main (supported_second swap)⟩
  change pool M s₂ w = _
  apply h₂.results swap
  intro m hm _
  have hℓ : ℓ ∈ supp s₂ := St.lk_dom_subset (supp_supports s₂) (by simp [s₂, St.lk_setLock])
  have hne : ℓ ≠ m := fun e => hm (e ▸ hℓ)
  have hinj : Function.Injective (names ℓ m) := by
    rintro (_ | _) (_ | _) he <;> simp_all [names]
  let s₃ := ((St.init (launch (S := S) ℓ m swap)).setLock ℓ .free).setLock m .free
  let b₃ : Boot 𝔸 S := .fork fun r => match r with
    | .inl _ => code (names ℓ m) false (script false)
    | .inr _ => code (names ℓ m) true (script swap)
  have h₃ : Solo s₃ b₃ :=
    ⟨St.threads_init (launch (S := S) ℓ m swap), by
      rw [show s₃.tree Thr.main = some (launch ℓ m swap) from
        St.tree_init_main (supported_launch (S := S) (ℓ := ℓ) (m := m) swap)]
      unfold b₃ Boot.tree launch
      congr 2
      funext r
      cases r <;> rfl⟩
  change pool M s₃ w = _
  apply h₃.results swap
  intro a _ _
  exact after_fork (tid := a) hinj swap

/-- The scheduler equates the programs at every state in the old semantics.
Its deadlock-sensitive observations distinguish them at every state. -/
public theorem swap_counterexample (hE : M.Equivariant) :
    M.withSched.out (run (St.init (program false))) w =
        M.withSched.out (run (St.init (program true))) w ∧
      outcomes M.withSched (run (St.init (program false))) w ≠
        outcomes M.withSched (run (St.init (program true))) w := by
  rw [← legacy_pool hE, ← legacy_pool hE, outcomes_run hE, outcomes_run hE,
    program_outcomes false, program_outcomes true]
  constructor
  · simp [legacy, results, Set.ext_iff, Option.forall, embed]
  · intro e
    have := Set.ext_iff.mp e .deadlock
    simp [results] at this

/-- The two proposed orders compare the swap in opposite directions. -/
public theorem swap_orders :
    pool M (St.init (program false)) w ⊂ pool M (St.init (program true)) w ∧
      Below (pool M (St.init (program true)) w) (pool M (St.init (program false)) w) := by
  rw [program_outcomes false, program_outcomes true]
  constructor
  · apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · intro a ha
      simp only [results, Set.mem_ofPred_eq, Bool.false_eq_true, false_and, or_false] at ha
      exact Or.inl ha
    · intro e
      have := Set.ext_iff.mp e .deadlock
      simp [results] at this
  · simp [Below, results]

/-- With unrestricted pre- and postconditions the partial triple holds for both.
The total triple holds exactly when the two acquisition orders agree. -/
public theorem swap_triples (hE : M.Equivariant) (swap : Bool) :
    M.withSched.Triple (run (St.init (program swap))) Set.univ Set.univ ∧
      (M.withSched.TripleTotal (run (St.init (program swap))) Set.univ Set.univ ↔
        swap = false) := by
  have exitOk : ∀ h g w : W, SepAlg.Join h g w →
      Outcome.exit (Res.mk (∅ : Finset 𝔸) (PUnit.unit, w)) ∈
        framed (Set.univ : Set (PUnit.{u+1} × W)) g := by
    intro h g w hj
    exact ⟨∅, _, h, w, rfl, Finset.disjoint_empty_left _,
      ⟨∅, fun _ _ => Set.smul_set_univ, Finset.disjoint_empty_left _⟩, hj, Set.mem_univ _⟩
  rw [triple_iff, tripleTotal_iff]
  simp only [outcomes_run hE, program_outcomes]
  refine ⟨?_, ?_, ?_⟩
  · rintro h _ g w hj _ (rfl | ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (exitOk _ _ _ hj))
    · exact Or.inl rfl
  · intro ht
    cases swap
    · rfl
    · have hi := ht _ (Set.mem_univ _) _ _ (SepAlg.join_emp (SepAlg.emp : W))
      have hd := hi (show .deadlock ∈ results true _ from .inr ⟨rfl, rfl⟩)
      simp [framed] at hd
  · rintro rfl h _ g w hj _ (rfl | ⟨he, _⟩)
    · exact exitOk _ _ _ hj
    · cases he

end SSA.DeadlockOutcomes.Locks.Proofs
