module

public import Silmaril.SSA.Refinement.Outbox.N5
public import Silmaril.SSA.Refinement.RunValidityBridge.Source
public import Silmaril.SSA.Refinement.RunBind.Defs
public import Silmaril.SSA.Refinement.RunBind.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Fork a child in Neel Krishnaswami's standard heap model.
A finite prefix with the child still live distinguishes the two tests. -/

public section

namespace SSA.Refinement.RunBind.Example.Proofs

open Nom SepAlg Pool Machine
open scoped ProdAlg Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {a t : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "SigT" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

theorem supported : FunSupports (↑D : Set A) (finish A) := by
  intro π _ a
  simp only [finish, Tree.smul_node, Tree.smul_ret]
  rfl

private theorem ret_supported (ha : a ∈ D) : Supports (↑D : Set A) (Tree.ret a : Code A) := by
  intro π fix
  rw [Tree.smul_ret, show π • a = a from fix a ha]

private theorem spawn_supported : Supports (↑D : Set A) (spawn A) := by
  refine supports_node_fun (fun _ _ => rfl) ?_ (Finset.Subset.refl D)
  intro π _ x
  cases x with
  | inl a => exact Tree.smul_ret π a
  | inr _ => exact Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π) π ‹_›

private theorem fresh_handle : ValidRuns M sem
    (fun _ => {z ∈ handles A | z.1 ∉ D}) (fun _ => ∅) D (spawn A) emp := by
  apply SafeDRev.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  refine safeD_forkRev spawn_supported (Std.precise _) rfl (join_emp emp) fun x hx => ⟨?_, ?_⟩
  · exact safeD_stopRev (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)) rfl
  · intro r hj
    exact safeD_retRev (ret_supported (Finset.mem_insert_self ..))
      ⟨join_func hj (join_comm (join_emp _)), hx⟩

omit [Infinite A] in
theorem handles_supported : Supports (↑D : Set A) (handles A) := by
  apply supports_set
  intro π _ z h
  change π • z.2 = hdl (Heap A) (π z.1) (emptyFormula A)
  rw [show z.2 = hdl (Heap A) z.1 (emptyFormula A) from h, smul_hdl]
  rfl

theorem first : ValidRuns M sem (fun _ => handles A) (fun _ => ∅) D (spawn A) emp :=
  fresh_handle.conseq (fun _ _ h => h.1) (fun _ => Set.Subset.rfl)

private theorem finish_valid {r : Owned A} {names : Set A} (ha : a ∈ D) (hn : a ∈ names)
    (hr : (a, r) ∈ handles A) :
    ValidRuns M sem (fun _ => returns A names) (fun _ => ∅) D (finish A a) r := by
  change r = hdl (Heap A) a (emptyFormula A) at hr
  subst r
  apply SafeDRev.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  have hs : Supports (↑D : Set A) (finish A a) :=
    Tree.supports_node_const (fun π fix =>
      congrArg (fun x => (⟨.inr .detach, x⟩ : (SigT).Act)) (fix a ha)) (ret_supported ha)
  exact safeD_detachRev hs (join_comm (join_emp _)) (fun _ e => e)
    (safeD_retRev (ret_supported ha) ⟨hn, rfl⟩)

theorem valid : ValidRuns M sem (fun _ => returns A (↑D : Set A)ᶜ)
    (fun _ => ∅) D (program A) emp := by
  refine RunBind.bind Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1)
    Std.mt_equivariantD16 Std.mt_noInventD16 (Std.thr A).sem_smul supported fresh_handle ?_
  intro B x r _ hx _ hr
  exact finish_valid (by simpa only [supp_name, Finset.singleton_subset_iff] using hx) hr.2 hr.1

theorem initial_only (hx : supp (𝔸 := A) a ⊆ D) {r : Owned A} (hr : (a, r) ∈ handles A) :
    ValidRuns M sem (fun _ => returns A D) (fun _ => ∅) D (finish A a) r := by
  have ha : a ∈ D := by simpa only [supp_name, Finset.singleton_subset_iff] using hx
  exact finish_valid ha ha hr

theorem test_inhabited (ht : t ∈ D) :
    ∃ r : Owned A, supp (𝔸 := A) t ⊆ D ∧ supp r ⊆ D ∧ (t, r) ∈ handles A := by
  refine ⟨hdl (Heap A) t (emptyFormula A), by simpa [supp_name], ?_, rfl⟩
  rw [supp_hdl]
  exact Finset.insert_subset ht (supp_subset fun _ _ => rfl)

theorem starts (ht : t ∈ D) :
    Start (observer A) D Tbl.nil t emp none .unit ∧ Fits sem (initial A t) emp :=
  ⟨start_still (by simp [supp_emp]) ht (by simp [supp_emp]), ⟨_, fitsAt_one (join_emp _)⟩⟩

theorem live_exit (ht : t ∈ D) (ha : a ∉ D) :
    ∃ K σ, (sys M sem (observer A)).SReach (D, initial A t, .unit) (K, σ, .unit) ∧
      a ∈ σ.pool.dom ∧ σ.th.val a = none ∧ σ.out.val t = some (a, emp) := by
  have ne : a ≠ t := fun h => ha (h.symm ▸ ht)
  let F := emptyFormula A
  let κ : A ⊕ PUnit → Code A := fun x =>
    Tree.bind (Sum.elim Tree.ret (fun _ => Tree.node ⟨.inr .stop, .unit⟩ (fun _ => ⊥)) x)
      (finish A)
  let σ := initial A t
  let U := sys M sem (observer A)
  have atFork : σ.pool.val t = some (Tree.node ⟨.inr .fork, (F, F)⟩ κ, emp) := by
    rw [show σ.pool.val t = some (program A, emp) from FMap.val_single_self t _]
    rw [show program A = Tree.node ⟨.inr .fork, (F, F)⟩ κ from Tree.bind_node ..]
  have fit : FitsAt sem σ emp emp := fitsAt_one (join_emp _)
  let T := σ.toTbl.thIns a (F, .running)
  let h := hdl (Heap A) a F
  let σ₁ := ((((σ.setThr a (κ (.inr .unit)) emp).withTbl T).setThr t
    (κ (.inl a)) h).setTok a F)
  have fork : Pool.Step M sem σ emp t {a} {a} σ₁ :=
    .fork atFork (Std.precise F) rfl (join_emp emp)
      (show a ∉ ({t} : Finset A) by simp [ne]) (Finset.notMem_empty a)
      (.fork a F rfl (join_comm (join_emp h))) fit.prod (Finset.notMem_empty a)
  let D₁ := D ∪ {a} ∪ supp (emp : Heap A)
  have h₁ : U.step (D, σ, .unit) (D₁, σ₁, .unit) :=
    EStep.mk (part := (observer A).part) (q := .unit) (D := D) fit fork (by
      change Disjoint {a} (D ∪ supp (emp : Heap A))
      simpa [supp_emp] using ha)
  have hparent : σ₁.pool.val t = some (finish A a, h) := by
    change (FMap.insert _ t _).val t = _
    rw [FMap.val_insert_self, show κ (.inl a) = finish A a from Tree.ret_bind ..]
  let σ₂ := (σ₁.withTbl (T.thDel a)).setThr t (Tree.ret a) emp
  have detach : Pool.Step M sem σ₁ emp t ∅ ∅ σ₂ :=
    .detach hparent (.detach a F .running (join_comm (join_emp h))
      (fun _ hq => hq) (FMap.val_insert_self ..) rfl)
  obtain ⟨z₁, fit₁⟩ := fork.fits ⟨_, fit⟩
  let D₂ := D₁ ∪ ∅ ∪ supp z₁.1
  have h₂ : U.step (D₁, σ₁, .unit) (D₂, σ₂, .unit) :=
    .mk fit₁ detach (Finset.disjoint_empty_left _)
  let σ₃ := (σ₂.dropThr t).putOut t a emp
  have ret : Pool.Step M sem σ₂ emp t ∅ ∅ σ₃ := .ret (FMap.val_insert_self ..)
  obtain ⟨z₂, fit₂⟩ := detach.fits ⟨_, fit₁⟩
  have h₃ : U.step (D₂, σ₂, .unit) (D₂ ∪ ∅ ∪ supp z₂.1, σ₃, .unit) :=
    .mk fit₂ ret (Finset.disjoint_empty_left _)
  refine ⟨_, σ₃, ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃, ?_, ?_, ?_⟩
  · change a ∈ (insert t (insert t (insert a σ.pool.dom))).erase t
    simp [ne]
  · exact FMap.val_erase_self ..
  · exact FMap.val_insert_self ..

theorem valid_iff {P : Set (A × Owned A)} :
    ValidRuns M sem (fun _ => P) (fun _ => ∅) D (program A) emp ↔
      ∀ a ∉ D, (a, emp) ∈ P := by
  constructor
  · intro h a ha
    obtain ⟨t, ne⟩ := exists_ne a
    have ht : t ∈ insert t D := Finset.mem_insert_self ..
    obtain ⟨st, fit⟩ := starts ht
    obtain ⟨K, σ, reach, _, _, ho⟩ := live_exit ht (a := a) (by simp [ne.symm, ha])
    have ok := h.runs (observer A) _ _ t _ _ (Finset.subset_insert ..) st
      (fun _ => rfl) fit K σ .unit reach.reach
    exact (ok.out _ _ _ ho).2
  · intro h
    refine valid.conseq ?_ (fun _ => Set.Subset.rfl)
    rintro _ ⟨a, r⟩ ⟨ha, hr⟩
    change r = emp at hr
    subst r
    exact h a ha

theorem initial_test_fails :
    (∀ x r, supp (𝔸 := A) x ⊆ D → supp r ⊆ D → (x, r) ∈ handles A →
      ValidRuns M sem (fun _ => returns A D) (fun _ => ∅) D (finish A x) r) ∧
    ¬ ValidRuns M sem (fun _ => returns A D) (fun _ => ∅) D (program A) emp := by
  refine ⟨fun _ _ hx _ hr => initial_only hx hr, fun h => ?_⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  exact ha (valid_iff.mp h a ha).1

theorem after_wide {Y : Type} [Nominal A Y] {Post : Finset A → Set (Y × Owned A)}
    {c : Tree (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).R Y}
    {l : A} (hl : l ∈ D)
    (next : ValidRuns M sem Post (fun _ => ∅) D c (Outbox.N5.part l (.num 0))) :
    ValidRuns M sem Post (fun _ => ∅) D
      (Tree.bind (Outbox.N5.wide l) (fun _ => c)) (Outbox.N5.part l (.num 0)) := by
  let f := Outbox.N5.part l (.num 0)
  have first : ValidRuns M sem (Machine.framePostD (fun _ => {z | z.2 = emp}) f)
      (fun _ => ∅) D (Outbox.N5.wide l) f :=
    RunValidity.Bridge.of_outbox
      ((Outbox.N5.run_iff (P := {v | ∃ r, Join r f v ∧ r = emp}) hl).mpr
        ⟨emp, join_comm (join_emp f), rfl⟩)
  refine RunBind.bind_framePost Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1)
    Std.mt_equivariantD16 Std.mt_noInventD16 (Std.thr A).sem_smul
    (fun π hπ _ => next.sup π hπ) first ?_
  intro B x r v more _ _ _ j hr
  change r = emp at hr
  subst r
  rw [join_func j (join_comm (join_emp f))]
  exact next.mono more

end SSA.Refinement.RunBind.Example.Proofs
