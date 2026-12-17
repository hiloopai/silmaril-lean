module

import Silmaril.SSA.RAOpenRuns.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms
import Silmaril.SSA.Refinement.OpenLock.Standard.Thms

/-!
# Neel Krishnaswami's N6 fork/join beside an active writer

One cell travels to the child and back before the parent reads it. A
second cell belongs to the observer, which can keep writing the same
value. These writes advance the observer's timestamp. Every pending
return keeps the zero cell and has an extending, current view.
-/

namespace SSA.RAOpenRuns.Example

open Nom SepAlg Pool Refinement.NaturalOrder.N6
open scoped ProdAlg

noncomputable section

local notation "O" => RAV.overT ℕ
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "S" => Ref.ModelD16.sig (Std.modelD16 ℕ)
local notation "F" => Std.Fml ℕ
local notation "sem" => Std.Fml.sem
local instance : SepAlg (Tok ℕ F) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (Part ℕ (Heap ℕ) F) := NomSepAlg.toSepAlg ℕ

private def cell (a : ℕ) : Part ℕ (Heap ℕ) F := (Heap.single a (.num 0), emp)

private def writer (a : ℕ) : Pool.Env ℕ (Heap ℕ) F Unit where
  Q := Unit
  part _ := cell a
  move _ B N l b _ := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ b = true

private instance (a : ℕ) : MulAction (FinPerm ℕ) (writer a).Q :=
  inferInstanceAs (MulAction (FinPerm ℕ) Unit)

private def write (a : ℕ) : Plan S (writer a) :=
  fun _ _ => .act (.inl .write) (a, .num 0) ()

private theorem named {a : ℕ} {D : Finset ℕ} (ha : supp (cell a) ⊆ D) : (writer a).Named D := by
  refine ⟨fun π fix _ => ((supp_supports _).mono (Finset.coe_subset.mpr ha) π fix).symm, ?_, ?_, ?_, ?_⟩
  · rintro π _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl⟩
  · rintro _ _ _ _ _ _ ⟨rfl, _⟩
    exact Finset.empty_subset _
  · rintro _ _ _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro _ _ _ _ _ _ ⟨_, _, rfl, _⟩
    exact Finset.empty_subset _

private theorem compatible (a : ℕ) : Compatible M (writer a) (write a) := by
  rintro D q q' _ _ _ f w w' hn hq ⟨rfl, rfl, _, _⟩ _ j j'
  have names := hn.supp_part (Finset.Subset.refl D) hq
  change supp (cell a) ⊆ D at names
  rw [cell, supp_prod, Heap.supp_single, Val.supp_num] at names
  obtain rfl := join_func j j'
  have val := (Std.of_join_single (join_comm j)).1
  have act := RAV.std_write (Heap.mem_dom_of_eq_some val) (.num 0)
  rw [Std.set_eq_self val] at act
  refine ⟨?_, ?_, ?_, ?_⟩
  · change supp (𝔸 := ℕ) (a, Val.num (𝔸 := ℕ) 0) ⊆ D
    rw [supp_prod, supp_name, Val.supp_num, Finset.union_empty]
    exact Finset.subset_union_left.trans names
  · change supp (𝔸 := ℕ) () ⊆ _
    exact supp_subset (fun _ _ => rfl)
  · have eq := (Std.mt_stepD16 .write (a, .num 0) (Heap.single a (.num 0))).trans
      (RAV.std_write (Std.mem_dom_single a (.num 0)) (.num 0))
    exact fun h => Option.some_ne_none _ (eq.symm.trans h)
  · exact ⟨_, (Std.mt_stepD16 _ _ _).trans act, Set.mem_singleton _, Finset.empty_subset _, by simp⟩

private theorem advances {a : ℕ} {h h' : History ℕ (RAV.Mem ℕ)}
    (ex : Executes O .env h (cell a).1 (cell a).1 ∅ (write a () ()) h') :
    (h.view .env).ts a < (h'.view .env).ts a := by
  obtain ⟨V, m, ⟨o, hs, hm, hn, _⟩, rfl⟩ := ex
  have sc : (RAV.mach ℕ).step ⟨.write, ((a, .num 0), h.view .env)⟩ h.mem = some o := hs
  obtain ⟨_, hx, _⟩ := RAV.write_ne_none (fun eq => Option.some_ne_none _ (sc.symm.trans eq))
  obtain ⟨_, _, t, _, lt, _, e, _⟩ := RAV.write_mem hx sc hm hn
  simpa [History.update, e] using lt

private def names (l a : ℕ) : Finset ℕ := insert l (supp (cell l) ∪ supp (cell a))

private def base (l a : ℕ) : Base S (writer a) :=
  (names l a, Cfg.one ⟨FMap.empty, FMap.empty⟩ l (program l) (cell l) none, ())

private def heap (l a : ℕ) := (Heap.single l (.num 0)).set a (.num 0)

-- When the observer uses abstract exchange on this same edge, the
-- owned part is unchanged. No such move can advance its timestamp.
private theorem exchange_stutters {a : ℕ} {u v : State S (writer a) (RAV.Mem ℕ)}
    (hv : Visit O sem (writer a) (external S (writer a)) u true v) : v.2 = u.2 := by
  cases hv with
  | quiet _ _ _ _ _ ex _ =>
    rcases ex with ⟨_, eq⟩ | ⟨ne, _⟩
    · exact eq
    · exact (ne rfl).elim
  | sync _ hm _ _ _ hr =>
    rw [hm.2.2.1] at hr
    cases hr

private theorem concurrent {l a : ℕ} (ne : a ≠ l) :
    let x := base l a
    let h := History.init O (heap l a)
    let U := system O sem (writer a) (write a)
    (∀ obs, shows O sem (writer a) (write a) (x, h) obs ↔
      shows O sem (writer a) (external S (writer a)) (x, h) obs) ∧
    (∀ D τ q H i v p, U.Reach (x, h) ((D, τ, q), H) → τ.out.val i = some (v, p) →
      i = l ∧ p = cell l ∧ h.view (.thr l) ≤ H.view (.out i) ∧ (O).CurAt (H.view (.out i)) p.1 H.mem) ∧
    ∃ h', U.move (x, h) true (x, h') ∧ (h.view .env).ts a < (h'.view .env).ts a ∧
      U.Inf (x, h') ∧ (∀ v, U.Reach (x, h') v → ¬ FaultAt O sem (writer a) v) ∧
      ∃ τ, τ.out.val l = some ((), cell l) ∧ shows O sem (writer a) (write a) (x, h') (.ends τ ()) := by
  intro x h U
  have j : Join (cell l) (cell a) (heap l a, emp) :=
    ⟨Heap.join_single (by simpa [cell] using ne) _, join_emp emp⟩
  have hf : FitsAt sem x.2.1 (cell a) (heap l a, emp) := fitsAt_closed j
  have hl : l ∈ names l a := Finset.mem_insert_self _ _
  have hk : Start (writer a) (names l a) ⟨FMap.empty, FMap.empty⟩ l (cell l) none () :=
    ⟨named (Finset.subset_union_right.trans (Finset.subset_insert _ _)), hl,
      Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩,
      Finset.subset_union_left.trans (Finset.subset_insert _ _), fun _ hn => (nomatch hn), fun _ _ => rfl⟩
  have eq := RunCong.Closed.Examples.n6_equiv hl
  have hn : supp (heap l a) ⊆ names l a := (hk.known eq.1.valid.sup).supp_whole hf
  have hr : Ready O sem (writer a) (x, h) :=
    start eq.1.valid (Finset.Subset.refl _) hk (stopOk_empty _) ⟨_, hf⟩ (initial O hf.prod hn)
  have offer : (writer a).move () ∅ ∅ .quiet true () := ⟨rfl, rfl, rfl, rfl⟩
  have ha := compatible a _ _ _ _ _ _ _ _ _ hk.env hk.state offer (Finset.disjoint_empty_left _)
    (join_comm j.1) (join_comm j.1)
  have em : (O).erase h.mem = heap l a := (O).erase_lift _
  have hj : Join (cell a).1 (cell l).1 ((O).erase h.mem) := by rw [em]; exact join_comm j.1
  obtain ⟨h', ex, e⟩ := execute_exists (hr.current.cur .env) (hr.current.views .env)
    hr.current.memory (Finset.disjoint_empty_left _) hj (join_comm j.1) (by rw [em]; exact ha)
  have mv : Visit O sem (writer a) (write a) (x, h) true (x, h') := by
    have step := Visit.quiet (D := names l a) hf offer rfl hf (Finset.disjoint_empty_left _) ex e
    simpa [x, base, Finset.union_eq_left.mpr hn] using step
  have hc := compatible a
  have hr' := ready_visit hc hr mv
  refine ⟨fun o => (shows_iff hc hr o).trans (shows_iff external_compatible hr o).symm,
    ?_, h', mv, advances ex, ?_, fun _ run => no_fault hc hr' run, ?_⟩
  · intro D τ q H i v p run ho
    have valid : ValidRuns M sem (fun _ => {z | z.2 = cell l}) (fun _ => ∅)
        (names l a) (program l) (cell l) :=
      eq.1.validRuns Heap.w1 (fun _ _ _ _ _ _ h => h)
        (ValidRuns.ret eq.2.valid.sup (fun _ _ => rfl))
    exact outbox_post hc valid (Finset.Subset.refl _) hk (stopOk_empty _) ⟨_, hf⟩ hr.current run ho
  · apply (shows_iff hc hr' .infs).mpr
    refine ⟨(· = x), rfl, ?_⟩
    rintro _ rfl
    exact ⟨x, x, .refl x, erase_visit mv, rfl⟩
  · let ret : Cfg ℕ S (Heap ℕ) F Unit := Cfg.one ⟨FMap.empty, FMap.empty⟩ l (Tree.ret ()) (cell l) none
    let τ := (ret.dropThr l).putOut l () (cell l)
    have fit : FitsAt sem ret (cell a) (heap l a, emp) := fitsAt_closed j
    refine ⟨τ, by simp [τ, Cfg.putOut], (shows_iff hc hr' _).mpr ?_⟩
    apply (eq.2.poolLeR_one (writer a) (Finset.Subset.refl _) hk (stopOk_empty _) ⟨_, fit⟩).le.ends
    refine ⟨by simp [τ, ret, Cfg.putOut, Cfg.dropThr, Cfg.one],
      names l a ∪ ∅ ∪ supp (heap l a), .single (.inl ?_)⟩
    exact EStep.mk (part := (writer a).part) (q := ()) fit (.ret (FMap.val_single_self _ _))
      (Finset.disjoint_empty_left _)

open Refinement.OpenLock Refinement.OpenLock.Standard

-- G4. The observer holds m and offers to take l. The two acquisition
-- orders disagree at the observer's initial endpoint.
private theorem competition {l m : ℕ} (ne : l ≠ m) :
    let D := {l, m} ∪ supp (emptyInv ℕ)
    let E := rival (Heap ℕ) Unit l m (emptyInv ℕ)
    let cfg := startCfg (Heap ℕ) {l, m} {m} (emptyInv ℕ) l
    let σ := cfg (forward.den (locks l m))
    let τ := cfg (backward.den (locks l m))
    ∃ h, shows O sem E (external S E) ((D, σ, ⟨false⟩), h) (.stuck ⟨false⟩) ∧
      ¬ shows O sem E (external S E) ((D, τ, ⟨false⟩), h) (.stuck ⟨false⟩) ∧
      shows O sem E (external S E) ((D, τ, ⟨false⟩), h) (.stuck ⟨true⟩) := by
  intro D E cfg σ τ
  have hl : l ∈ D := by simp [D]
  have hm : m ∈ D := by simp [D]
  have hk := rival_start (W := Heap ℕ) (X := Unit) (R := emptyInv ℕ)
    (ℓ := l) (m := m) hl Finset.subset_union_left Finset.subset_union_right
  obtain ⟨z, hf⟩ := fits (K := {l, m}) (H := {m}) (Std.thr_preciseD16 (emptyInv ℕ))
    (fun _ _ _ => rfl) l (forward.den (locks l m))
  have hf' := (fitsAt_one_iff (c' := backward.den (locks l m))).mp hf
  have safe := (two_orders ne hl hm).1.1
  have hv := safe.safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have hv' := safe.safe'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have hn := (hk.known hv.sup).supp_whole hf
  have hs := start hv (Finset.Subset.refl _) hk (stopOk_empty _) ⟨z, hf⟩ (initial O hf.prod hn)
  have ht := start hv' (Finset.Subset.refl _) hk (stopOk_empty _) ⟨z, hf'⟩ (initial O hf'.prod hn)
  obtain ⟨a, b, c⟩ := two_locks (D := D) (t := l) ne
  exact ⟨_, (shows_iff external_compatible hs _).mpr a,
    fun bad => b ((shows_iff external_compatible ht _).mp bad),
    (shows_iff external_compatible ht _).mpr c⟩

end

open Designated Designated.Ref Designated.SC Designated.SC.Std RunEffects.TotalInvariant

/-- G1 has two typed fillings. Substitution also works at open, stopping programs. -/
private theorem forkEquation :
    Equation (RAV.overT ℕ) T.sem (regTy post pre) ∅ (regFill parallel) (regFill serial) :=
  regionEq (RAV.overT ℕ) RunEffects.TotalInvariant.equation

private theorem scheduler :
    RARunContexts.CtxEq (RAV.overT ℕ) T.sem (regTy post pre) ∅ (regFill parallel) (regFill serial) :=
  forkEquation.closed T.sem_smul (Model.mt_not_blocked (I := model ℕ) not_blocked)

end SSA.RAOpenRuns.Example
