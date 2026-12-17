module

import Silmaril.SSA.TotalRuns.Hereditary.Thms
import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotClSeq.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms

/-!
# Hereditary termination beyond threadwise partial safety

This client uses **Neel Krishnaswami**'s N6 fork and join and
Silmaril's comparison on runs. See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.TotalRuns.Hereditary.Examples

open Nom SepAlg Pool Refinement.NaturalOrder.N6
open scoped Pointwise ProdAlg

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "Cell" => Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg (Tok ℕ (Std.Fml ℕ)) := NomSepAlg.toSepAlg ℕ

private abbrev pre (l : ℕ) := Heap.single l (.num 0)
private def post (l : ℕ) : Set (PUnit × Cell) := {(.unit, pre l, emp)}

/-- At an inhabited, concrete holding, replace the tree by a return
with name l + 1 additionally reserved. -/
theorem hereditary (l : ℕ) {D : Finset ℕ} (mem : l ∈ D) :
    SC.Pool.TotCl M Std.Fml.sem (fun _ => 0) (retPost True (post l)) (fun _ _ => ∅)
      D (program l) (pre l, emp) ⊤ ∅ := by
  have h : (M).SafeDTotRev True Std.Fml.sem (fun _ => 0) (retPost True (post l)) (fun _ _ => ∅)
      D (Tree.ret PUnit.unit) (pre l, emp) ⊤ ∅ :=
    Machine.safeDTot_retRev (Tree.supports_ret_iff.mpr (fun _ _ => rfl)) ⟨rfl, fun _ => rfl⟩
  have same := (RunCong.Closed.Examples.n6_equiv mem).1
  have valid := h.validRuns (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl)
  have no : (fun D : Finset ℕ => {p : Cell | ∃ O : Finset ℕ, p ∈ (fun _ _ => (∅ : Set Cell)) O D}) = fun _ => ∅ := by
    funext D
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, e⟩ => e
  rw [no] at valid
  have low := same.validRuns Heap.w1 (fun _ _ _ _ _ _ mem => mem) valid
  have sub : D ⊆ insert (l + 1) D := Finset.subset_insert ..
  have upper := Machine.SafeDTotRev.weaken h sub (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl)
  apply SC.Pool.TotCl.of_le _ sub (same.mono sub)
    (SC.Pool.TotCl.of_safeDTot (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl) upper)
  rw [no]
  exact low

/-- No threadwise partial proof exists, for any reservation or posts. -/
theorem outside (l : ℕ) {D : Finset ℕ} {Q : Finset ℕ → Set (PUnit × Cell)} {Sp : Finset ℕ → Set Cell} :
    ¬ (M).SafeDRev Std.Fml.sem Q Sp D (program l) (pre l, emp) := not_safe

/-- The scheduler has the framed total triple by hereditary adequacy. -/
theorem scheduler (l : ℕ) :
    (M).withSched.TripleTotal (run (St.init (program l).forget)) {pre l} (Machine.plus (post l)) := by
  let x : PUnit × Cell := (.unit, pre l, emp)
  have supported : Supports (↑(supp x : Finset ℕ) : Set ℕ) (post l) := by
    intro π hπ
    change π • ({x} : Set (PUnit × Cell)) = {x}
    rw [Set.smul_set_singleton, supp_supports x π hπ]
  apply total_triple (sem := Std.Fml.sem) (lvl := fun _ => 0) Heap.w1
    (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1) Std.mt_equivariantD16 Std.mt_noInventD16
    (Designated.SC.Std.thr ℕ).sem_smul Designated.SC.Std.mt_not_blocked supported
  rintro _ rfl
  exact ⟨{l}, hereditary l (Finset.mem_singleton_self l)⟩

/-- The actual initialized scheduler can exit with unchanged whole
heap at address zero and has exactly this nominal observation. -/
theorem initialized :
    (M).withSched.outPlus (run (St.init (program 0).forget)) (pre 0) =
      some {some (some (Res.mk ∅ (PUnit.unit, pre 0)))} :=
  RunCong.Closed.Examples.n6_outPlus (join_emp (pre 0))

/-- Compose at the hereditary relation, including the enlarged
reservations and parts contributed by the first fork and join. -/
theorem twice (l : ℕ) :
    SC.Pool.TotCl M Std.Fml.sem (fun _ => 0) (retPost True (post l)) (fun _ _ => ∅)
      {l} ((program l).bind (fun _ => program l)) (pre l, emp) ⊤ ∅ := by
  have first := hereditary l (Finset.mem_singleton_self l)
  apply SC.Pool.TotCl.bind Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1)
    Std.mt_equivariantD16 Std.mt_noInventD16 (Designated.SC.Std.thr ℕ).sem_smul
    (fun π fix _ => first.validRuns.sup π fix) subset_rfl first
  rintro O D y p sub _ ⟨ok, empty⟩
  have part : p = (pre l, emp) := (Prod.mk.inj ok).2
  rw [empty trivial, part]
  exact hereditary l (sub (Finset.mem_singleton_self l))

/-- Arbitrary observer moves can interleave with both executions. -/
theorem noAutonomousTail (l : ℕ) {E : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) PUnit}
    [MulAction (FinPerm ℕ) E.Q] {D : Finset ℕ} {T : Tbl ℕ (Heap ℕ) (Std.Fml ℕ)}
    {i : ℕ} {q : E.Q} (hl : l ∈ D) (st : Start E D T i (pre l, emp) none q)
    (fit : Fits Std.Fml.sem (Cfg.one T i ((program l).bind (fun _ => program l)) (pre l, emp) none) (E.part q))
    (r : E.Q) :
    ¬ DivAt M Std.Fml.sem E D (Cfg.one T i ((program l).bind (fun _ => program l)) (pre l, emp) none) q r := by
  apply not_divAt Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1) Std.mt_equivariantD16
    Std.mt_noInventD16 (Designated.SC.Std.thr ℕ).sem_smul (twice l) (Finset.singleton_subset_iff.mpr hl) st _ fit r
  intro V
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, e⟩ => e

/-- Every live copy may start at its own zero cell. The fit check
accounts for disjointness between copies and the observer. -/
theorem parallel {E : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) PUnit} [MulAction (FinPerm ℕ) E.Q]
    {σ : Cfg ℕ (Std.modelD16 ℕ).sig (Heap ℕ) (Std.Fml ℕ) PUnit} {D : Finset ℕ} {q : E.Q}
    (kn : Known E D σ q) (fit : Fits Std.Fml.sem σ (E.part q))
    (copies : ∀ i c p, σ.pool.val i = some (c, p) → ∃ l ∈ D, c = program l ∧ p = (pre l, emp))
    (r : E.Q) : ¬ DivAt M Std.Fml.sem E D σ q r := by
  apply pool_not_divAt (lvl := fun _ => 0) Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1)
    Std.mt_equivariantD16 Std.mt_noInventD16 (Designated.SC.Std.thr ℕ).sem_smul kn fit _ r
  intro i c p hit
  obtain ⟨l, hl, rfl, rfl⟩ := copies i c p hit
  refine ⟨{l}, _, _, _, _, Finset.singleton_subset_iff.mpr hl, hereditary l (Finset.mem_singleton_self l), ?_⟩
  cases σ.tok.val i with
  | none => exact fun _ => Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, e⟩ => e
  | some _ => exact fun _ _ ⟨_, e⟩ => e.elim

noncomputable section
local instance : SepAlg Cell := NomSepAlg.toSepAlg ℕ

private def watcher : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) PUnit where
  Q := Bool
  part _ := emp
  move b B N k mark b' := B = ∅ ∧ N = ∅ ∧ k = .quiet ∧ mark = true ∧ b' = !b

private instance : MulAction (FinPerm ℕ) watcher.Q where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem named (D : Finset ℕ) : watcher.Named D where
  part π _ _ := (NomSepAlg.smul_emp π).symm
  move := by
    rintro π _ b _ _ _ _ b' ⟨rfl, rfl, rfl, rfl, flip⟩
    exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl, flip⟩
  known := by rintro _ _ _ _ _ _ ⟨rfl, rfl, _⟩; exact subset_rfl
  made := by rintro _ _ _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  fresh := by rintro _ _ _ _ _ _ ⟨rfl, _, rfl, _⟩; exact subset_rfl

private abbrev R := Pool.sys M Std.Fml.sem watcher
private abbrev cell : Cell := (pre 0, emp)
private abbrev names := insert 0 (supp (𝔸 := ℕ) cell)
private abbrev cfg := Cfg.one Tbl.nil 0 ((program 0).bind (fun _ => program 0)) cell none
private abbrev init (b : Bool) := (names, cfg, (b : watcher.Q))

/-- Beside the initialized double fork and join, the observer can flip its
bit and mark infinitely often. Neither endpoint permits an autonomous tail. -/
theorem moving :
    R.move (init false) true (init true) ∧ R.Inf (init false) ∧
    (∀ b : watcher.Q, ¬ DivAt M Std.Fml.sem watcher names cfg false b) := by
  have fit (b : Bool) : FitsAt Std.Fml.sem cfg (watcher.part b) cell := fitsAt_one (join_emp (pre 0))
  have mv (b : Bool) : R.move (init b) true (init (!b)) := by
    have e := EMove.mk (D := names) (part := watcher.part)
      (mv := fun q B N k q' => watcher.move q B N k true q')
      (q := b) (q' := !b) (l := .quiet) (B := ∅) (N := ∅) (fit b)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (Move.quiet rfl) ⟨_, fit (!b)⟩ (Finset.disjoint_empty_left _)
    have h : supp (𝔸 := ℕ) cell.1 ⊆ names := by
      unfold names
      rw [show supp cell = supp cell.1 ∪ supp cell.2 from supp_prod ..]
      exact Finset.subset_union_left.trans (Finset.subset_insert ..)
    rw [Finset.union_empty, Finset.union_eq_left.mpr h] at e
    exact e
  have start : Start watcher names Tbl.nil 0 cell none false :=
    ⟨named _, Finset.mem_insert_self .., Tbl.supports_nil, Finset.subset_insert ..,
      fun _ e => (nomatch e), fun _ _ => rfl⟩
  refine ⟨mv false, ?_, noAutonomousTail 0 (Finset.mem_insert_self ..) start ⟨_, fit false⟩⟩
  refine ⟨fun x => ∃ b, x = init b, ⟨false, rfl⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact ⟨_, _, .refl _, mv b, !b, rfl⟩

end
end SSA.TotalRuns.Hereditary.Examples
