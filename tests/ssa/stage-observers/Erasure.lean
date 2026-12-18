module

import Silmaril.SSA.Krishnaswami.Run.Sim.Thms
import Silmaril.SSA.StageObservers.Thms
import Silmaril.SSA.StageLink.Suffix.Thms
import Silmaril.SSA.StageDemand.Heap.Thms
import Silmaril.SSA.StageReader.Initial.Thms

/-! A map erasing a name outside the permanent support on Neel Krishnaswami's
standard heap. The two-tag loop follows `tests/ssa/krishnaswami/UnifRuns.lean`. -/

namespace SSA.Pool.StageObservers.Erasure
open StageForward (Compare)
open Nom SepAlg
open StageDemand.Example (M S Y R E D)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ
abbrev Wst (X : Type) := X ⊕ Unit
abbrev Round (X : Type) := Wst X → Tree (thrSigF ℕ (Std.Fml ℕ) S).R (Y ⊕ Wst X)
def tick (X : Type) : Round X
  | .inl _ => .ret (.inr (.inr ()))
  | .inr _ => .ret (.inl (.num 0))
def erase : Wst ℕ → Wst Unit
  | .inl _ => .inl ()
  | .inr _ => .inr ()
abbrev J₀ (X : Type) : Set (Wst X × R) := Set.univ
abbrev J (X : Type) [Nominal ℕ X] := Machine.namesPost (J₀ X)

private theorem support (X : Type) [Nominal ℕ X] : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (tick X) := by
  rintro π _ (x | y) <;> rw [tick, Tree.smul_ret] <;> rfl

private theorem val (X : Type) [Nominal ℕ X] (K : Finset ℕ) (x : Wst X) (p : R)
    (mem : (x, p) ∈ J X K) : ValidRuns M Std.Fml.sem (fun L => sumPost Set.univ (J X L)) (fun _ => ∅) K (tick X x) p := by
  cases x
  · exact ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun L sub => ⟨True.intro, mem.2.trans sub⟩)
  · exact ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)

theorem hyp : UnifHypR M Std.Fml.sem (J ℕ) (J Unit) ∅ (tick ℕ) (tick Unit) erase := by
  obtain ⟨bk, _⟩ := StageDemand.Example.assumptions
  exact ⟨bk.w1, bk.pers, bk.equiv, bk.noInv, bk.semEq,
    fun _ _ sub _ m => ⟨m.1, m.2.trans sub⟩, fun _ _ sub _ m => ⟨m.1, m.2.trans sub⟩,
    support ℕ, support Unit, by rintro π _ (x | y) <;> rfl,
    fun K x p _ _ mem => val ℕ K x p mem, fun K x p _ _ mem => val Unit K x p mem, fun _ _ _ h => h⟩

theorem compare : Compare M Std.Fml.sem (J ℕ) ∅ (tick ℕ) (tick Unit) erase := by
  intro K x p _ _ mem
  have eq : Tree.bind (tick ℕ x) (Tree.rmap erase) = tick Unit (erase x) := by
    cases x <;> rw [tick, Tree.ret_bind] <;> rfl
  rw [eq]
  exact LeR.refl ((val Unit K (erase x) p mem).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl))

private theorem loop (i : ℕ) : Tree.dagger (tick ℕ) (.inl i) = Tree.dagger StageDemand.Example.body 0 := by
  rw [Tree.dagger_fix, tick, Tree.ret_bind]
  change Tree.dagger (tick ℕ) (.inr ()) = _
  rw [Tree.dagger_fix, tick, Tree.ret_bind]
  rw [Tree.dagger_fix, StageDemand.Example.body, Tree.ret_bind]
  rfl

abbrev bigger := D ∪ {1}
abbrev input : Wst ℕ := .inl 1
abbrev dest := (bigger, Cfg.one Tbl.nil 0 (Tree.dagger (tick Unit) (erase input)) (emp : R) none, (.num 0 : Y))
theorem erasedAtInput : ¬ (supp (𝔸 := ℕ) input ⊆ D ∪ supp (erase input) ∪ supp (emp : R)) := by
  intro bad
  change supp (𝔸 := ℕ) (Sum.inl 1 : Wst ℕ) ⊆
    D ∪ supp (Sum.inl () : Wst Unit) ∪ supp (emp : R) at bad
  rw [Res.supp_inl, supp_name, Res.supp_inl, SSA.Std.supp_punit, NomSepAlg.supp_emp] at bad
  exact (by decide : 1 ∉ (D ∪ ∅ ∪ ∅)) (bad (Finset.mem_singleton_self _))

/-- The failed batch premise and the true marked conclusion concern the
same public loop at the same boundary. -/
theorem extraErasure :
    ¬ KeepsNames D (J₀ ℕ) erase ∧ (sys M Std.Fml.sem E).Inf dest ∧
    ¬ StageReader.BatchProgress M Std.Fml.sem E Heap.dom (J₀ ℕ) (J Unit)
      ∅ D (tick ℕ) (tick Unit) erase bigger 0 dest := by
  obtain ⟨bk, _, _, _, _, mem, st, fit⟩ := StageDemand.Example.assumptions
  have sup : Supports (↑bigger : Set ℕ) input := fun π hp => congrArg Sum.inl (hp 1 (by decide))
  have sub : D ⊆ bigger := Finset.subset_union_left
  have loop1 : Tree.dagger (tick ℕ) input = Tree.dagger StageDemand.Example.body 0 := loop 1
  have known : Known E D (StageDemand.Example.pool StageDemand.Example.body) (.num 0) := by
    apply st.known
    rw [Tree.dagger_fix, StageDemand.Example.body, Tree.ret_bind]
    exact fun π _ => Tree.smul_ret π _
  have fitted : Fits Std.Fml.sem (Cfg.one Tbl.nil 0 (Tree.dagger (tick ℕ) input) (emp : R) none) (E.part (.num 0)) := by
    rw [loop1]
    exact fit
  have inf : Infs M Std.Fml.sem E bigger (Cfg.one Tbl.nil 0 (Tree.dagger (tick ℕ) input) emp none) (.num 0) := by
    rw [loop1]
    exact StageLink.inf_union bk.w1 bk.equiv bk.semEq known {1} StageDemand.Example.external_inf
  have haveMem : (input, emp) ∈ J ℕ bigger := ⟨True.intro, mem.2.trans sub⟩
  have entered := StageReader.initial hyp (Finset.empty_subset _) (fun _ _ => Set.smul_set_univ)
    bk sub sup haveMem (st.mono sub) fitted inf
  exact ⟨fun h => erasedAtInput (h input emp trivial), (waiting_boundary StageDemand.Example.waits (by rfl)
    entered subset_rfl (.refl _) hyp compare bk.loc bk.tokNamed bk.named sup haveMem).2⟩

/-- Removing collections alone does not preserve marks for this valid
loop. Its principal departs, so the activity premise is essential. -/
theorem collected : Infs M Std.Fml.sem E D (StageDemand.Example.pool StageDemand.Example.body) (.num 0) ∧
    ¬ Infs M Std.Fml.sem (withoutCollection E) D (StageDemand.Example.pool StageDemand.Example.body) (.num 0) := by
  refine ⟨StageDemand.Example.external_inf, ?_⟩
  have wait : Waits E {(.num 0 : Y)} := by
    rintro q B N l b q' init ⟨_, _, _, _, ⟨_, eq⟩ | ⟨eq, _⟩⟩ nc
    · exact (nc _ _ _ _ eq).elim
    · change q = .num 0 at init
      cases init.symm.trans eq
  intro inf
  obtain ⟨_, _, path, mark, _⟩ := inf.unfold
  exact waits_no_mark wait (by rfl) path mark

end
end SSA.Pool.StageObservers.Erasure
