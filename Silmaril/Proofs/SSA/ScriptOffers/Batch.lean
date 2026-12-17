module

public import Silmaril.SSA.ScriptOffers.Batch.Defs

/-! Cutting a sound marked loop at a batch of any depth. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
variable {v : Site E X} {n : ℕ}

/-- A bound on the source batch comes from the body and the initial input. -/
theorem batch_support (hc : FunSupports (↑sc : Set A) c) {D : Finset A} (base : sc ⊆ D)
    {x : X} (hx : supp x ⊆ D) (n : ℕ) :
    Supports (↑D : Set A) (Tree.rounds c n x) := by
  intro π fix
  rw [funSupports_rounds hc n π (fun i hi => fix i (base hi)), (supports_iff_supp.mpr hx) π fix]

omit [Nominal A Z] in
/-- Names of a test with an arbitrary supported continuation. -/
theorem observer_named {B : Type} [Nominal A B] {f : B → (thr A).Tr (Y ⊕ B)}
    (e : Entry sc J d τ v) (hf : FunSupports (↑sc : Set A) f) :
    (observer E f).Named v.names := by
  exact e.known.env.resume Heap.w1
    (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)
    (Ref.Model.mt_equivariant (I := model A) equivariantD16)
    (Ref.Model.mt_noInvent (I := model A) noInventD16 Heap.w1)
    (thr A).sem_smul hf.resume e.base (fun _ _ _ h => h)

omit [Nominal A Z] in
/-- The side pool and its entire combined frame begin with known names. -/
theorem observer_start (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c) {g : Owned A}
    (frame : BigJoin ((v.pool.sansD16 v.root).part (E.part v.state)) (v.pool.sansD16 v.root).slots g) :
    Start (observer E c) v.names v.pool.toTbl v.root v.part (v.pool.tok.val v.root)
      (v.pool.sansD16 v.root, g, v.state) := by
  obtain ⟨tid, _, part⟩ := Cfg.supports_thr e.known.pool e.head
  have pool : Supports (↑v.names : Set A) (v.pool.sansD16 v.root) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr e.known.pool tid) tid) Tbl.supports_nil
  have ambient : Supports (↑v.names : Set A) (E.part v.state) := fun π fix => by
    rw [← e.known.env.part π fix, e.known.state π fix]
  exact ⟨observer_named e hc, tid, Cfg.supports_tbl e.known.pool, part,
    fun _ h => (Cfg.supports_tok e.known.pool h).2,
    supports_pair pool (supports_pair (Cfg.supports_prod pool ambient frame) e.known.state)⟩

omit [Nominal A Z] in
/-- Split a sound, infinitely marked source loop at any batch length.
D4 bounds the scheduler's knowledge at every recorded boundary. -/
theorem extract (e : Entry sc J d τ v) (hc : FunSupports (↑sc : Set A) c)
    (sound : Sound (model A).Mt (thr A).sem E (shadow c v))
    (inf : (sys (model A).Mt (thr A).sem E).Inf (shadow c v))
    (n : ℕ) {U : Set A} (hu : U.Infinite) :
    ∃ r : Batch v c n, ∀ i, (↑(r.xs i).1 : Set A) ⊆ ↑v.names ∪ U := by
  obtain ⟨g, frame⟩ := split_sideD16 e.head e.fit
  let side : Peers E := (v.pool.sansD16 v.root, g, v.state)
  let core := v.single (Tree.rounds c n v.input)
  have br := split_brelD16 (d := Tree.go c) e.head e.fit frame (Finset.Subset.refl v.names)
    (Cfg.ids_of_supportsD16 e.known.pool) (Tree.rounds c n v.input)
  rw [Tree.rounds_go] at br
  have rel := br.frel (I := Sound (model A).Mt (thr A).sem E) rfl sound
  have yes := (resume_split_sound Heap.w1).inf rel inf
  have h : (sys (model A).Mt (thr A).sem (observer E c)).Inf (core.withEnv side) :=
    inf_resume_iff.mpr (Sys3.inf_apart_false_iff.mpr yes)
  have known := (observer_start e hc frame).known (batch_support hc e.base e.input n)
  obtain ⟨w, xs, q, first, init, run, bound⟩ :=
    record_within (s := core) (Ref.Model.mt_equivariant (I := model A) equivariantD16)
      (thr A).sem_smul Heap.w1 known hu h
  have eq : w.frame 0 = g := (run.frame 0).trans (congrArg (observer E c).part init)
  refine ⟨⟨w, xs, q, run, first, ?_, ?_⟩, bound⟩
  · rwa [eq]
  · rwa [eq]

end SSA.Designated.SC.Std.ScriptOffers.Proofs
