module
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import all tests.ssa.«stage-link».Binding

/-! Independent tests on Neel Krishnaswami's SC heap with a marked observer. -/

namespace SSA.Pool.StageForward.Client
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R lib old E F laws J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped Pointwise ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev C (X : Type) := Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) X
abbrev YN := Y ⊕ ℕ

def body (exits : Bool) (_ : ℕ) : Code YN :=
  if exits then Tree.ret (.inl (.num 0)) else ⊥

abbrev one {X : Type} (z : Code X) : C X := Cfg.one Tbl.nil 0 z emp none
abbrev full (d : Bool) := one (Tree.dagger (body d) 0)

theorem hj : Supports (↑(∅ : Finset ℕ) : Set ℕ) J₀ := fun _ _ => Set.smul_set_univ
theorem back : BackHyp M Std.Fml.sem E (id : Y → Y) Heap.dom ∅ :=
  { laws.back with fzEq := fun _ _ => rfl }
theorem zero : Supports (↑D : Set ℕ) (0 : ℕ) := fun _ h => h 0 (Finset.mem_singleton_self _)
theorem inside : (0, emp) ∈ J D := ⟨True.intro, by simp [supp_emp]⟩
theorem fit {X : Type} (z : Code X) : FitsAt Std.Fml.sem (one z) emp emp :=
  fitsAt_one (join_emp (emp : Heap ℕ))
theorem part : lib.part old = emp := SSA.SC.Pool.stripTok_empty _

theorem hyp (d : Bool) : UnifHypR M Std.Fml.sem J J ∅ (body d) (body d) id := by
  have mono : ∀ U V : Finset ℕ, U ⊆ V → J U ⊆ J V := fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩
  have supp : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (body d) := by
    intro π _ a
    cases d
    · exact Tree.smul_bot π
    · rw [body, body]; simp only [↓reduceIte, Tree.smul_ret]; rfl
  have valid (D : Finset ℕ) (a : ℕ) (p : R) :
      ValidRuns M Std.Fml.sem (fun K => sumPost Set.univ (J K)) (fun _ => ∅) D (body d a) p := by
    cases d
    · exact ValidRuns.bot _ _ _ _
    · exact ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)
  exact ⟨back.w1, back.pers, back.equiv, back.noInv, back.semEq, mono, mono, supp, supp,
    fun _ _ _ => rfl, fun D a p _ _ _ => valid D a p, fun D a p _ _ _ => valid D a p, fun _ _ _ h => h⟩

theorem compare (d : Bool) : Compare M Std.Fml.sem J ∅ (body d) (body d) id := by
  intro D a p _ _ _
  cases d
  · change LeRet _ _ _ (Tree.bind ⊥ _) ⊥ p
    rw [Tree.bot_bind]
    exact LeR.refl (ValidRuns.bot _ _ _ _)
  · change LeRet _ _ _ (Tree.bind (Tree.ret _) _) (Tree.ret _) p
    rw [Tree.ret_bind]
    change LeRet M Std.Fml.sem D (Tree.ret (.inl (.num 0)) : Code YN) (Tree.ret (.inl (.num 0))) p
    exact LeR.refl (ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => Set.mem_univ _))

theorem boundary (d : Bool) : StageReader.Next M Std.Fml.sem E Heap.dom J₀ J ∅ ∅ (body d) (body d) id
    D Tbl.nil 0 0 emp none old 1 (D, full d, ()) (full d) := by
  have st : Start E D Tbl.nil 0 emp none () :=
    ⟨back.named.mono (Finset.empty_subset _), Finset.mem_singleton_self _, Tbl.supports_nil,
      by simp [supp_emp], (fun _ h => nomatch h), fun _ _ => rfl⟩
  let u : Full S E := (D, full d, ())
  have m : (sys M Std.Fml.sem E).move u true (D ∪ ∅ ∪ supp (emp : Heap ℕ), full d, ()) :=
    EMove.mk (part := E.part) (q := ()) (q' := ()) (fit _) ⟨rfl, rfl, rfl, rfl⟩ (.quiet rfl)
      ⟨_, fit _⟩ (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at m
  have inf : (sys M Std.Fml.sem E).Inf u := by
    refine ⟨(· = u), rfl, ?_⟩
    rintro _ rfl
    exact ⟨_, _, .refl _, m, rfl⟩
  exact StageReader.initial (hyp d) subset_rfl hj back (Finset.empty_subset _) zero inside st ⟨_, fit _⟩ inf

theorem botLoop : Tree.dagger (body false) 0 = ⊥ := by
  rw [Tree.dagger_fix, body, ite_eq_right Bool.false_ne_true, Tree.bot_bind]

theorem botBatch (n : ℕ) (pos : 0 < n) : Tree.rounds (body false) n 0 = ⊥ := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ pos).elim
  | succ n => exact Tree.bot_bind (Sum.elim (fun y => Tree.ret (.inl y)) (Tree.rounds (body false) n))

theorem active : Active M Std.Fml.sem lib 0 (D, full false, old) := by
  intro u path tail
  clear tail
  have inv : u.2.1.pool.val 0 = some (⊥, emp) := by
    induction path with
    | refl => unfold full; rw [botLoop]; exact FMap.val_single_self _ _
    | tail _ tr ih =>
      rcases tr with hs | ⟨b, hm⟩
      · cases hs with
        | mk _ step _ => exact step.keeps_bot ih
      · cases hm with
        | mk _ _ mv _ _ => rw [mv.pool_eq]; exact ih
  exact FMap.mem_dom_iff.mpr ⟨_, inv⟩

end
end SSA.Pool.StageForward.Client
