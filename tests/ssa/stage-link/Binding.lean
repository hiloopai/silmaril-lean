module

import Silmaril.SSA.StageLink.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms

/-! A pending feedback on Neel Krishnaswami's standard SC heap. The read
result has forgotten a name. The lazy continuation returns stand-in 1,
and the future binding exchanges 1 and 2. -/

namespace SSA.Pool.StageLink.Binding

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped ProdAlg Pointwise
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ
abbrev Y := Val ℕ
abbrev Z := Y ⊕ Unit
abbrev Code (X : Type) := Tree (thrSigF ℕ (Std.Fml ℕ) S).R X
-- A marked quiet observer permits infinite suffixes even if the remaining
-- round has no threads. It reports no fresh names.
abbrev E : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Y where
  Q := Unit
  part _ := emp
  move _ b n l acc _ := b = ∅ ∧ n = ∅ ∧ l = .quiet ∧ acc = true
abbrev F (_ : E.Q) := False
abbrev lib := SSA.SC.Pool.Env.liberal M Std.Fml.sem E F
abbrev J₀ : Set (ℕ × R) := Set.univ
abbrev J := Machine.namesPost J₀
def body (a : ℕ) : Code (Y ⊕ ℕ) := Tree.ret (.inl (.name a))
def read (_ : ℕ) : Unit := ()
def fz : Z → Y := Sum.elim id (fun _ => .num 0)

private theorem hc : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) body := by
  intro π _ a
  rw [body, Tree.smul_ret]
  rfl

private theorem ht : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) read := fun _ _ _ => rfl

private theorem hj : Supports (↑(∅ : Finset ℕ) : Set ℕ) J₀ := fun _ _ => Set.smul_set_univ

private theorem exit (a : ℕ) : Tree.dagger body a = Tree.ret (.name a) := by
  rw [Tree.dagger_fix, body, Tree.ret_bind]
  rfl

/-- The forward hypotheses for the proposed result relation are inhabited. -/
theorem laws : SSA.Vc314fd3e.SC.Pool.FwdHyp M Std.Fml.sem E fz Heap.dom ∅
    (Rs ∅ J body read) F (Sum.map id read) (Tree.go body) (Jr ∅ J) := by
  have named : E.Named ∅ := by
    refine ⟨fun π _ _ => (NomSepAlg.smul_emp π).symm, ?_, ?_, ?_, ?_⟩
    · rintro π _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl⟩
    · exact fun _ _ _ _ _ _ h => h.1 ▸ Finset.empty_subset _
    · rintro _ _ _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ _ _ _ _ _ ⟨_, _, rfl, _⟩
      exact Finset.empty_subset _
  have he : ∀ (π : FinPerm ℕ) z, fz (π • z) = π • fz z := by
    intro π z
    cases z <;> rfl
  exact fwdHyp hc ht hj (StandardLazyBack.backHyp named he)
    (fun _ _ _ _ _ _ h => h.2.1.trans h.1.symm) (fun _ _ _ h => h)

abbrev D : Finset ℕ := {0}
abbrev B : Finset ℕ := {1}
abbrev bs : List (ℕ × ℕ) := [(1, 2)]
abbrev D₁ : Finset ℕ := D ∪ B ∪ supp (𝔸 := ℕ) (emp : R).1
abbrev K : Finset ℕ := D₁ ∪ (bs.map Prod.snd).toFinset
abbrev old : LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Y E.Q := LibSt.start S Y emp ()
abbrev before := LzSt.start S Y (emp : R) old D
abbrev label : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Z := .cont 0 (.inr ()) emp none
abbrev resumed := (old.pool.setThr 0 (Tree.ret (.name 1)) emp).putTok 0 none
abbrev after : LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) Y lib.Q :=
  ⟨resumed, emp, old, ∅ ∪ B, ∅, [], D ∪ B ∪ label.names, emp⟩
abbrev idle : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Z :=
  ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩
abbrev pending := idle.putOut 0 (.inr ()) emp
abbrev cleared := (pending.dropOut 0).dropTok 0

private theorem empD : Supports (↑D : Set ℕ) (emp : R) := fun π _ => NomSepAlg.smul_emp π

private theorem knownPool : Supports (↑D : Set ℕ) pending := by
  have hi : Supports (↑D : Set ℕ) idle := Cfg.supports_iff.mpr
    ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty, empD, FMap.supports_empty⟩
  exact Cfg.supports_putOut hi (by simp [D]) (fun _ _ => rfl) empD

private theorem pre : PreStart M Std.Fml.sem E ∅ (Rs ∅ J body read) F D pending emp old D := by
  have H := laws.back
  have hlib : lib.Named ∅ :=
    SSA.SC.Pool.Env.Named.liberal H.w1 H.pers H.equiv H.noInv H.semEq H.named laws.fEq
  have named : (Env.lazyOf M Std.Fml.sem E ∅ (Rs ∅ J body read) F).Named ∅ :=
    SSA.Ve2a996fe.SC.Pool.Env.Named.lazy H.w1 H.pers H.equiv H.noInv H.semEq
      (fun π hπ _ _ _ h => Rs.smul hc ht hj π hπ h) hlib (fun _ _ _ h => h) (fun _ _ _ => rfl)
  have hp : Supports (↑D : Set ℕ) old.pool := Cfg.supports_iff.mpr
    ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty, empD, FMap.supports_empty⟩
  have ho : Supports (↑D : Set ℕ) old := LibSt.supports_iff.mpr
    ⟨hp, empD, fun _ _ => rfl, Finset.empty_subset _, Finset.empty_subset _⟩
  have hx : Supports (↑D : Set ℕ) before := LzSt.supports_iff.mpr
    ⟨hp, empD, ho, Finset.empty_subset _, Finset.empty_subset _, by simp [before, LzSt.start],
      subset_rfl, empD⟩
  refine { known := ⟨named.mono (Finset.empty_subset _), knownPool, fun π h => congrArg Sum.inl (hx π h)⟩
           seen := ⟨subset_rfl, Finset.empty_subset _, ho, empD⟩
           libProd := ?_
           conf := ⟨D, knownPool, Finset.disjoint_empty_right _⟩
           libConf := ⟨D, hp, fun _ _ => rfl, Finset.disjoint_empty_right _⟩
           outThr := Finset.disjoint_empty_right _
           libThr := Finset.disjoint_empty_left _
           libTok := Finset.disjoint_empty_left _
           libPrivThr := Finset.disjoint_empty_left _
           libOld := ⟨Finset.union_subset subset_rfl subset_rfl, Finset.disjoint_empty_left _⟩
           tkFree := Finset.disjoint_empty_right _
           gFree := Finset.disjoint_empty_right _
           oldTok := fun _ _ => Finset.disjoint_empty_right _ }
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [Cfg.slots, old, LibSt.start, Tbl.nil] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem cont : LzThr M Std.Fml.sem lib ∅ (Rs ∅ J body read) before B B label after := by
  have allowed : Rs ∅ J body read (.inr ()) emp (Tree.ret (.name 1)) :=
    (Rs.inr_iff hc ht hj ()).mpr ⟨1, True.intro, rfl, (exit 1).symm⟩
  refine LzThr.resume (by simp) (by simp) allowed ?_ ?_
  · intro s _ _ π hπ
    rw [Tree.smul_ret]
    exact congrArg (fun a => Tree.ret (Val.name a)) (hπ 1 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_singleton_self 1))))
  · change BigJoin (resumed.part (SSA.SC.Pool.stripTok ∅ (emp : R))) resumed.slots emp
    rw [SSA.SC.Pool.stripTok_empty]
    refine SSA.V35c1ddb8.BigJoin.of_all_emp ?_
    intro i hi
    simp [Cfg.slots, resumed, Cfg.setThr, Cfg.putTok, old, LibSt.start, Tbl.nil] at hi
    rcases hi with rfl | rfl | rfl <;> rfl

private theorem shown : LzSt.shown after = emp := by
  change SSA.SC.Pool.markHeld (∅ \ ∅) (SSA.SC.Pool.stripTok ∅ (emp : R)) = emp
  rw [Finset.sdiff_empty, SSA.SC.Pool.stripTok_empty, SSA.SC.Pool.markHeld_empty]

private theorem mv : Move Std.Fml.sem pending emp label cleared (LzSt.shown after) := by
  rw [shown]
  exact Move.cont (by simp [pending, Cfg.putOut]) (join_emp emp) (join_emp emp)

private theorem prophecy : PrAt bs after := by
  have sub : label.names ⊆ D := mv.given_subset knownPool
  have off : 2 ∉ label.names := fun h => (by decide : 2 ∉ D) (sub h)
  refine ⟨bs, rfl, ?_⟩
  constructor
  · simp [bs, B]
  · intro b h
    have e : b = (1, 2) := List.mem_singleton.mp h
    subst b
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (by decide : 2 ∉ D ∪ B) h
    · exact off h
  · simp [bs]
  · simp
  · simp

/-- A genuine binding moves the name returned by the continuation. -/
theorem exchanged : bdPerm bs • Tree.dagger body 1 = Tree.ret (.name 2) := by
  rw [exit, Tree.smul_ret]
  rfl

/-- Reserving only the names known just after collection misses the new name. -/
theorem needsBindingName : ¬ Supports (↑D₁ : Set ℕ) (bdPerm bs • Tree.dagger body 1) := by
  rw [exchanged, Tree.supports_ret_iff, supports_iff_supp, Val.supp_name]
  change ¬ {2} ⊆ D ∪ B ∪ supp (emp : Heap ℕ)
  rw [supp_emp, Finset.union_empty]
  decide

/-- Literal target equality from an inhabited entry, collection and prophecy. -/
theorem collected (av : Finset ℕ) :
    ∃ (a : ℕ) (j : Finset ℕ), Disjoint j (av ∪ K) ∧ (a, emp) ∈ J (K ∪ j) ∧
      (bdPerm bs • after.pool).withTbl cleared.toTbl =
        Cfg.one cleared.toTbl 0 (Tree.dagger body a) emp none := by
  obtain ⟨_, z, j, hd, _, _, hm, he, pool⟩ :=
    link_target hc ht hj pre cont mv (by decide) prophecy emp av
  cases z with
  | inl y => cases he
  | inr a => exact ⟨a, j, hd, hm, pool⟩

end
end SSA.Pool.StageLink.Binding
