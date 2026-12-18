module

import Silmaril.SSA.StageAbsorption.Thms
import Silmaril.SSA.StageLink.Thms
import Silmaril.SSA.StandardLazyBack.Heap.Thms
import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms

/-! A genuine first collection in Neel Krishnaswami's standard heap.
Thread 0 returns feedback. Peer 1 is still running. The lazy continuation
returns stand-in 2 and a future binding exchanges it with 3. The public
continuation silently loops. No peer validity or body refinement is asserted. -/

namespace SSA.Pool.StageAbsorption.Example

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_start)
open scoped ProdAlg Pointwise
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev P := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg P := NomSepAlg.toSepAlg ℕ
abbrev Z := ℕ ⊕ Unit
abbrev Code (X : Type) := Tree (thrSigF ℕ (Std.Fml ℕ) S).R X
abbrev C (X : Type) := Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) X
abbrev E := SSA.Pool.Env.still ℕ (emp : P)
abbrev F (_ : E.Q) := False
abbrev lib := SSA.SC.Pool.Env.liberal M Std.Fml.sem E F
abbrev old : lib.Q := LibSt.start S ℕ emp .unit
def exitBody (n : ℕ) : Code (ℕ ⊕ ℕ) := Tree.ret (.inl n)
def forget (_ : ℕ) := ()
abbrev R := StageLink.Rs ∅ (Machine.namesPost (Set.univ : Set (ℕ × P))) exitBody forget
abbrev L := Env.lazyOf M Std.Fml.sem E ∅ R F
def repeatBody (b : Unit) : Code Z := Tree.ret (.inr b)
abbrev d := Tree.go repeatBody
abbrev child : Code Z := Tree.ret (.inr ())
abbrev D : Finset ℕ := {0, 1}
abbrev B : Finset ℕ := {2}
abbrev bs : List (ℕ × ℕ) := [(2, 3)]
abbrev D₁ := D ∪ B ∪ supp (𝔸 := ℕ) (emp : P).1
abbrev K := D₁ ∪ (bs.map Prod.snd).toFinset

abbrev idle (X : Type) : C X := ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩
abbrev peer := (idle Z).setThr 1 child emp
abbrev pending := peer.putOut 0 (.inr ()) emp
abbrev after := (pending.dropOut 0).dropTok 0
abbrev both := ((idle ℕ).setThr 1 (d (.inr ())) emp).setThr 0 (d (.inr ())) emp
abbrev startState := LzSt.start S ℕ (emp : P) old D
abbrev label : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Z := .cont 0 (.inr ()) emp none
abbrev resume := ((idle ℕ).setThr 0 (Tree.ret 2) emp).putTok 0 none
abbrev x : LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) ℕ lib.Q :=
  ⟨resume, emp, old, ∅ ∪ B, ∅, [], D ∪ B ∪ label.names, emp⟩

theorem noEquivariantReader : ¬ ∃ f : Z → ℕ, ∀ (π : FinPerm ℕ) z, f (π • z) = π • f z := by
  rintro ⟨f, h⟩
  have bound : Supports (↑(∅ : Finset ℕ) : Set ℕ) (f (.inr ())) :=
    fun π _ => (h π (.inr ())).symm
  exact Finset.notMem_empty _ (mem_of_supports_name bound)

theorem loops : d (.inr ()) = ⊥ := Tree.dagger_batch_zero repeatBody ()

private theorem original : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) exitBody := by
  intro π _ n
  rw [exitBody, Tree.smul_ret]
  rfl

private theorem ignored : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) forget := fun _ _ _ => rfl

private theorem invariant : Supports (↑(∅ : Finset ℕ) : Set ℕ) (Set.univ : Set (ℕ × P)) :=
  fun _ _ => Set.smul_set_univ

private theorem h : BackHyp M Std.Fml.sem E (id : ℕ → ℕ) Heap.dom ∅ :=
  StandardLazyBack.backHyp (Env.still_named (by rw [supp_emp])) (fun _ _ => rfl)

private theorem hp : Supports (↑D : Set ℕ) (emp : P) := fun π _ => NomSepAlg.smul_emp π

private theorem hi (X : Type) [Nominal ℕ X] : Supports (↑D : Set ℕ) (idle X) :=
  Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty, hp, FMap.supports_empty⟩

private theorem known : Supports (↑D : Set ℕ) pending := by
  have hc : Supports (↑D : Set ℕ) child := fun π _ => Tree.smul_ret π _
  have hs : Supports (↑D : Set ℕ) peer := Cfg.supports_setThr (hi _) (by simp [D]) hc hp
  exact Cfg.supports_putOut hs (by simp [D]) (fun _ _ => rfl) hp

private theorem prod : BigJoin (old.pool.part (E.part old.env)) old.pool.slots old.prod := by
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [Cfg.slots, old, LibSt.start, Tbl.nil] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem pre : PreStart M Std.Fml.sem E ∅ R F D pending emp old D := by
  have nlib : lib.Named ∅ := SSA.SC.Pool.Env.Named.liberal h.w1 h.pers h.equiv h.noInv h.semEq h.named
    (fun _ _ _ hf => hf)
  have n : L.Named ∅ := SSA.Ve2a996fe.SC.Pool.Env.Named.lazy h.w1 h.pers h.equiv h.noInv h.semEq
    (fun π hπ _ _ _ a => StageLink.Rs.smul original ignored invariant π hπ a)
    nlib (fun _ _ _ hf => hf) (fun _ _ _ => rfl)
  have ho : Supports (↑D : Set ℕ) old := LibSt.supports_iff.mpr
    ⟨hi _, hp, fun _ _ => rfl, Finset.empty_subset _, Finset.empty_subset _⟩
  have hx : Supports (↑D : Set ℕ) startState := LzSt.supports_iff.mpr
    ⟨hi _, hp, ho, Finset.empty_subset _, Finset.empty_subset _, fun _ hb => (List.not_mem_nil hb).elim,
      subset_rfl, hp⟩
  exact {
    known := ⟨n.mono (Finset.empty_subset _), known, fun π hπ => congrArg Sum.inl (hx π hπ)⟩
    seen := ⟨subset_rfl, Finset.empty_subset _, ho, hp⟩
    libProd := prod
    conf := ⟨D, known, Finset.disjoint_empty_right _⟩
    libConf := ⟨D, hi _, fun _ _ => rfl, Finset.disjoint_empty_right _⟩
    outThr := by change Disjoint (insert 0 ∅) (insert 1 ∅ : Finset ℕ); decide
    libThr := Finset.disjoint_empty_left _
    libTok := Finset.disjoint_empty_left _
    libPrivThr := Finset.disjoint_empty_left _
    libOld := ⟨Finset.union_subset subset_rfl subset_rfl, Finset.disjoint_empty_left _⟩
    tkFree := Finset.disjoint_empty_right _
    gFree := Finset.disjoint_empty_right _
    oldTok := fun _ _ => Finset.disjoint_empty_right _ }

private theorem fit : FitsAt Std.Fml.sem pending emp emp := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl, fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩,
    ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩,
    pre.outThr.symm⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [pending, peer, Cfg.slots, Cfg.putOut, Cfg.setThr, Tbl.nil] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

private theorem cont : LzThr M Std.Fml.sem lib ∅ R startState B B label x := by
  have ok : R (.inr ()) emp (Tree.ret 2) := by
    apply (StageLink.Rs.inr_iff original ignored invariant ()).mpr
    refine ⟨2, True.intro, rfl, ?_⟩
    rw [Tree.dagger_fix, exitBody, Tree.ret_bind]
    rfl
  refine LzThr.resume (Finset.notMem_empty _) (Finset.notMem_empty _) ok ?_ ?_
  · intro s _ _ π hπ
    rw [Tree.smul_ret]
    exact congrArg Tree.ret (hπ 2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_singleton_self 2))))
  · change BigJoin (resume.part (SSA.SC.Pool.stripTok ∅ (emp : P))) resume.slots emp
    rw [SSA.SC.Pool.stripTok_empty]
    apply SSA.V35c1ddb8.BigJoin.of_all_emp
    intro i hi
    simp [Cfg.slots, resume, Cfg.setThr, Cfg.putTok, Tbl.nil] at hi
    rcases hi with rfl | rfl | rfl <;> rfl

private theorem shown : LzSt.shown x = emp := (collected cont).1

private theorem mv : Move Std.Fml.sem pending emp label after (LzSt.shown x) := by
  rw [shown]
  exact Move.cont (by simp [pending, Cfg.putOut]) (join_emp emp) (join_emp emp)

private theorem empty : after.out = FMap.empty := FMap.eq_empty_of_dom (by
  change (insert 0 ∅ : Finset ℕ).erase 0 = ∅
  decide)

private theorem fit' : Fits Std.Fml.sem after (LzSt.shown x) := by
  rw [shown]
  refine ⟨emp, ?_, fit.agree, fit.good, by rw [empty]; exact Finset.disjoint_empty_right _⟩
  exact Cfg.bigJoin_cont fit.prod (t := 0) (x := .inr ()) (by simp [pending, Cfg.putOut]) (join_emp emp) (join_emp emp)

private theorem pr : PrAt bs x := by
  have sub : label.names ⊆ D := mv.given_subset known
  refine ⟨bs, rfl, ?_⟩
  constructor
  · simp [bs, B]
  · intro b hb
    have he : b = (2, 3) := List.mem_singleton.mp hb
    subst b
    exact fun h => (Finset.mem_union.mp h).elim (by decide : 3 ∉ D ∪ B)
      (fun h' => (by decide : 3 ∉ D) (sub h'))
  · simp [bs]
  · simp
  · simp

private theorem event : L.move (.inl startState) B B label false (.inl x) := by
  refine ⟨.inl ⟨cont, by simp, Finset.disjoint_empty_right _⟩, Finset.disjoint_empty_right _, ?_,
    Finset.subset_union_right.trans Finset.subset_union_left, fun _ _ e => (nomatch e)⟩
  change Disjoint label.names (∅ ∪ B)
  rw [Finset.empty_union]
  exact (by decide : Disjoint D B).mono_left (mv.given_subset known)

/-- The lazy system makes an actual unmarked move, including the fresh-name checks. -/
theorem lazy_move : (sys M Std.Fml.sem L).move (D, pending, .inl startState) false (D₁, after, .inl x) := by
  have fresh : Disjoint B (D ∪ supp (𝔸 := ℕ) (emp : P).1) := by
    change Disjoint B (D ∪ supp (emp : Heap ℕ))
    rw [supp_emp, Finset.union_empty]
    decide
  have eq : L.part (.inl startState) = emp := LzSt.shown_start _ _ _
  exact EMove.mk (eq.symm ▸ fit) event (eq.symm ▸ mv) fit' fresh

end
end SSA.Pool.StageAbsorption.Example
