module

import Silmaril.SSA.StageOccupied.Thms
import Silmaril.SSA.StageForward.Entry.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Occupied marked moves on Neel Krishnaswami's standard SC heap.
The body returns its input as feedback. The lower observer can change
its heap at address 0, and cannot collect any result. -/
namespace SSA.Pool.StageOccupied.Example
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D S M R Y J J₀ Code)
open SSA.Pool.StageForward.Client (C one YN zero inside fit)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev cell : Heap ℕ := (emp : Heap ℕ).set 0 (.num 0)
abbrev piece (w : Heap ℕ) : R := (w, (emp : R).2)

abbrev E : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Y where
  Q := Heap ℕ
  part := piece
  move _ B N l b w := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ b = true ∧ (w = emp ∨ w = cell)

theorem cannot_collect (q B N t v p tk b q') : ¬ E.move q B N (.cont t v p tk) b q' :=
  by intro h; cases h.2.2.1

theorem cell_sup : Supports (↑D : Set ℕ) cell := by
  intro π h
  unfold cell
  rw [Heap.smul_set, NomSepAlg.smul_emp, h 0 (Finset.mem_singleton_self _)]
  rfl

theorem nonempty : cell ≠ emp := by
  intro eq
  have h := congrArg (fun w : Heap ℕ => w.val 0) eq
  change some (.num 0 : Y) = none at h
  cases h

theorem named : E.Named D := by
  have sup {w : Heap ℕ} (hw : w = emp ∨ w = cell) : Supports (↑D : Set ℕ) w := by
    rcases hw with rfl | rfl
    · exact fun π _ => NomSepAlg.smul_emp π
    · exact cell_sup
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π _ w
    apply Prod.ext
    · rfl
    · have empEq := congrArg Prod.snd (NomSepAlg.smul_emp (W := R) π).symm
      exact empEq
  · rintro π hπ _ _ _ _ _ w ⟨rfl, rfl, rfl, rfl, ok⟩
    exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl, by rw [sup ok π hπ]; exact ok⟩
  · exact fun _ _ _ _ _ _ h => h.1 ▸ Finset.empty_subset _
  · rintro s _ _ _ _ _ _ sub _ ⟨_, _, rfl, _, ok⟩
    exact ⟨(sup ok).mono (Finset.coe_subset.2
      (sub.trans (Finset.subset_union_left.trans Finset.subset_union_left))), fun _ _ => rfl⟩
  · rintro _ _ _ _ _ _ ⟨_, _, rfl, _⟩
    exact Finset.empty_subset _

abbrev c (a : ℕ) : Code YN := Tree.ret (.inr a)
abbrev fz : YN → Y := Sum.elim id (fun _ => .num 0)
abbrev F (_ : E.Q) := False
abbrev watch := SSA.SC.Pool.Env.liberal M Std.Fml.sem E F
abbrev old (w : Heap ℕ) : watch.Q := SSA.SC.Pool.LibSt.start S Y (piece w) w
abbrev P := SSA.Vc314fd3e.SC.Pool.Env.goOn M Std.Fml.sem E F (Tree.go c)
abbrev Rs := StageLink.Rs D J c id
abbrev L := Env.lazyOf M Std.Fml.sem E D Rs F
abbrev full := one (Tree.dagger c 0)

theorem part (w : Heap ℕ) : watch.part (old w) = piece w := SSA.SC.Pool.stripTok_empty _

theorem back : BackHyp M Std.Fml.sem E (id : Y → Y) Heap.dom D :=
  StandardLazyBack.backHyp named (fun _ _ => rfl)

theorem hyp : UnifHypR M Std.Fml.sem J J ∅ c c id := by
  have supp : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) c := by
    intro π _ a; unfold c; rw [Tree.smul_ret]; rfl
  have valid (K : Finset ℕ) (a : ℕ) (p : R) (s : Supports (↑K : Set ℕ) (Tree.ret a : Code ℕ))
      (m : (a, p) ∈ J K) :
      ValidRuns M Std.Fml.sem (fun K => sumPost Set.univ (J K)) (fun _ => ∅) K (c a) p :=
    ValidRuns.ret (by
      intro π h
      rw [Tree.smul_ret, show π • (.inr a : YN) = .inr (π • a) from rfl, Tree.supports_of_ret s π h])
      (fun _ sub => ⟨m.1, m.2.trans sub⟩)
  have h := StageForward.Client.hyp false
  exact ⟨back.w1, back.pers, back.equiv, back.noInv, back.semEq, h.hJ, h.hJ, supp, supp, h.hτs,
    fun K a p _ => valid K a p, fun K a p _ => valid K a p, h.hτJ⟩

theorem forward : SSA.Vc314fd3e.SC.Pool.FwdHyp M Std.Fml.sem E fz Heap.dom D Rs F
    (Sum.map id id) (Tree.go c) (StageLink.Jr D J) := by
  have he : ∀ (π : FinPerm ℕ) z, fz (π • z) = π • fz z := by intro π z; cases z <;> rfl
  have sub : (↑(∅ : Finset ℕ) : Set ℕ) ⊆ ↑D := Finset.coe_subset.2 (Finset.empty_subset _)
  exact StageLink.fwdHyp (hyp.hcs.mono sub) (hyp.hτs.mono sub)
    (fun _ _ => Set.smul_set_univ) (StandardLazyBack.backHyp named he)
    (fun _ _ _ _ _ _ h => h.2.1.trans h.1.symm) (fun _ _ _ h => h)

theorem loop : Tree.dagger c 0 = ⊥ := by
  by_contra h
  obtain ⟨a, _, ne, _⟩ := Tree.dagger_ne_bot h
  exact ne a rfl

theorem active : StageForward.Active M Std.Fml.sem watch 0 (D, full, old emp) := by
  intro u path tail
  clear tail
  have inv : u.2.1.pool.val 0 = some (⊥, emp) := by
    induction path with
    | refl => unfold full; rw [loop]; exact FMap.val_single_self _ _
    | tail _ tr ih =>
      rcases tr with hs | ⟨b, hm⟩
      · cases hs with
        | mk _ step _ => exact step.keeps_bot ih
      · cases hm with
        | mk _ _ mv _ _ => rw [mv.pool_eq]; exact ih
  exact FMap.mem_dom_iff.mpr ⟨_, inv⟩

end
end SSA.Pool.StageOccupied.Example
