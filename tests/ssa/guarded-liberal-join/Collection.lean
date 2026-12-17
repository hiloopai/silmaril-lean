module

import Silmaril.SSA.GuardedLiberalJoin.Thms
import Silmaril.SSA.LiberalJoinCounterexample.Thms

/-! An independent result-collection test on Neel Krishnaswami's standard heap
and interpretation. The optional token must belong to the same side as the result.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.GuardedLiberalJoin.Collection

open Pool Nom SepAlg
open SC.Pool (LibSt stripTok)
open V6807f849.SC.Pool (LibJoinX LibMg)
open LiberalJoinCounterexample (M S sem Resource Config child resourceAlg outside)
open scoped ProdAlg Pointwise
attribute [local instance] resourceAlg

noncomputable section

abbrev env : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := Unit
  part _ := emp
  move _ B N l acc _ := B = ∅ ∧ N = ∅ ∧ l = .cont 1 () emp none ∧ acc = true

abbrev liberal := SC.Pool.Env.liberal M sem env (fun _ => False)

private theorem supported {s : Set ℕ} (h : 1 ∈ s) :
    Supports s (.cont 1 () emp none : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit) := by
  intro π hf
  change MvLbl.cont (π 1) () (π • (emp : Resource)) none = _
  rw [hf 1 h, NomSepAlg.smul_emp]

theorem named : env.Named {1} where
  part π _ _ := (NomSepAlg.smul_emp π).symm
  move := by
    rintro π fix _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Finset.map_empty _, Finset.map_empty _, supported (s := ↑({1} : Finset ℕ)) (by simp) π fix, rfl⟩
  known := by rintro _ _ _ _ _ _ ⟨rfl, _⟩; exact Finset.empty_subset _
  made := by
    rintro s _ _ _ _ _ _ incl _ ⟨_, _, rfl, _⟩
    exact ⟨fun _ _ => rfl, supported (Finset.mem_union_left _ (Finset.mem_union_left _ (incl (by simp))))⟩
  fresh := by rintro _ _ _ _ _ _ ⟨_, _, rfl, _⟩; exact Finset.empty_subset _

def outer (crossed : Bool) : Config := if crossed then outside.setTok 1 child else outside
def old : Config := outside.putOut 1 () emp
def merged (crossed : Bool) : Config := (outer crossed).putOut 1 () emp
def observer (σ : Config) : LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit env.Q := ⟨σ, emp, (), ∅, ∅⟩
def source (b : Bool) : Source S env := ({1}, outer b, observer old)
def dest (b : Bool) : Target S env := ({1}, merged b, ())
def next (b : Bool) : Source S env := ({1}, outer b, observer ((old.dropOut 1).dropTok 1))
def whole (b : Bool) : Resource := if b then runTok _ 1 child else emp

private theorem empty_prod : BigJoin (outside.part emp) outside.slots (emp : Resource) := by
  rw [show outside.slots = {.rest, .env} by simp [outside, Cfg.slots, Tbl.nil]]
  exact .insert (by simp) (BigJoin.singleton _ _) (join_emp _)

private theorem outer_fit (b : Bool) : FitsAt sem (outer b) emp (whole b) := by
  have prod : BigJoin ((outer b).part emp) (outer b).slots (whole b) := by
    cases b
    · exact empty_prod
    · change BigJoin ((outside.setTok 1 child).part emp) (outside.setTok 1 child).slots _
      rw [Cfg.part_setTok, Cfg.slots_setTok]
      exact BigJoin.put (by simp [outside, Cfg.slots, Tbl.nil]) empty_prod (join_emp _)
  have agree : Tbl.Agree Tbl.nil (whole b) := by
    cases b <;> exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩
  have good : Tbl.Good sem Tbl.nil :=
    ⟨fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
  cases b <;> exact ⟨prod, agree, good, Finset.disjoint_empty_left _⟩

private theorem merged_fit (b : Bool) : FitsAt sem (merged b) emp (whole b) := by
  have h := outer_fit b
  refine ⟨?_, h.agree, h.good, by cases b <;> exact Finset.disjoint_empty_left _⟩
  rw [merged, Cfg.part_putOut, Cfg.slots_putOut]
  refine BigJoin.put ?_ h.prod (join_comm (join_emp _))
  cases b <;> simp [Cfg.out_mem_slots, outer, outside, Cfg.setTok]

private theorem support_outer (b : Bool) : Supports (↑({1} : Finset ℕ) : Set ℕ) (outer b) := by
  have e : Supports (↑({1} : Finset ℕ) : Set ℕ) outside :=
    Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
      fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
  cases b
  · exact e
  · exact Cfg.supports_setTok e (by simp) (fun _ _ => rfl)

private theorem support_merged (b : Bool) : Supports (↑({1} : Finset ℕ) : Set ℕ) (merged b) :=
  Cfg.supports_putOut (support_outer b) (by simp) (fun _ _ => rfl) (fun π _ => NomSepAlg.smul_emp π)

private theorem shown (σ : Config) : liberal.part (observer σ) = emp := SC.Pool.stripTok_empty _

theorem related (b : Bool) : LibJoinX M sem env {1} 1 (source b) (dest b) (merged b) := by
  have mg : LibMg (outer b) (observer old) (merged b) := by
    cases b <;> exact ⟨Mix.empty_right _, Mix.empty_right _, (Mix.empty_right _).symm,
      join_emp _, fun _ => (ite_self _).symm, fun _ => (ite_self _).symm⟩
  have hn : liberal.Named {1} := SC.Pool.Env.Named.liberal Heap.w1
    (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1) (Ref.ModelD16.mt_equivariant Std.equivariantD16)
    (Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1) (Std.thrD16 ℕ).sem_smul named (fun _ _ _ h => h)
  have s := support_outer b
  have t := support_merged false
  have sq : Supports (↑({1} : Finset ℕ) : Set ℕ) () := fun _ _ => rfl
  have so : Supports (↑({1} : Finset ℕ) : Set ℕ) (observer old) :=
    LibSt.supports_iff.mpr ⟨t, fun π _ => NomSepAlg.smul_emp π, sq, Finset.empty_subset _, Finset.empty_subset _⟩
  have fit : Fits sem (outer b) (liberal.part (observer old)) := by rw [shown]; exact ⟨_, outer_fit b⟩
  refine ⟨⟨fun _ _ => rfl, mg, (one_smul _ _).symm, rfl, fit, ⟨_, merged_fit b⟩,
    (merged_fit false).prod, ⟨hn, s, so⟩, ⟨named, support_merged b, sq⟩,
    ⟨{1}, s, t, sq, Finset.disjoint_empty_right _⟩, ?_, Finset.disjoint_empty_left _⟩,
    ⟨{1}, subset_rfl, subset_rfl, s, t, sq, Finset.disjoint_empty_right _⟩, Finset.disjoint_empty_left _⟩
  simp [source, observer, old, outside, Cfg.putOut, Tbl.nil]

/-- Taking the old result is quiet at the outside pool. -/
theorem take (b : Bool) : Inherited sem env (source b) true (next b) := by
  have ho : old.out.val 1 = some ((), emp) := FMap.val_insert_self _ _ _
  have ht : Join (emp : Resource) (old.tokPart 1) emp := join_emp _
  have post := Cfg.bigJoin_cont (σ := old) (merged_fit false).prod ho ht (join_emp _)
  have bs : BsEnv sem env (old, emp, ()) ∅ ∅ .quiet true (((old.dropOut 1).dropTok 1), emp, ()) :=
    .take ⟨rfl, rfl, rfl, rfl⟩ ho ht (join_emp _) post
  have fit : FitsAt sem (outer b) (stripTok ∅ emp) (whole b) := by
    rw [SC.Pool.stripTok_empty]; exact outer_fit b
  have mv : Inherited sem env (source b) true
      ({1} ∪ ∅ ∪ supp (whole b).1, outer b, observer ((old.dropOut 1).dropTok 1)) :=
    .mk fit ⟨bs, rfl, rfl⟩ (.quiet rfl) ⟨_, fit⟩ (Finset.disjoint_empty_left _)
  have eq : (whole b).1 = emp := by cases b <;> rfl
  rw [eq, NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty] at mv
  exact mv

/-- There is no other side's token at the result key. The quiet inherited
permission is matched by a genuine base move despite the change of label. -/
theorem matched :
    ∃ π u m, (sys M sem env).move (dest false) true u ∧
      Guarded M sem env {1} (ReflectsEmpty sem ∅) π (next false) u m := by
  have guard : Guarded M sem env {1} (Fresh ((∅ : Finset ℕ) ∪ ∅)) 1 (source false) (dest false) (merged false) :=
    ⟨related false, by simp [slotIds, source, outer, outside], fun _ _ _ => by simp [Fresh]⟩
  exact inherited_reflectsEmpty (Std.thrD16 ℕ).sem_smul named (of_fresh (Std.tokNamed ℕ) guard) (take false)

/-- The weak reading has no overlapping token slots, and *all* formulas
avoid the hidden keys. An outside token occupies the old result's key. -/
theorem crossed :
    LibJoinX M sem env {1} 1 (source true) (dest true) (merged true) ∧
    Disjoint (outer true).tok.dom old.tok.dom ∧
    (∀ φ : Std.Fml ℕ, Fresh ((observer old).priv ∪ (observer old).free) φ) ∧
    ¬ Disjoint (slotIds (outer true)) (slotIds old) := by
  refine ⟨related true, (related true).base.mg.tok.disjoint, fun _ => by simp [Fresh, observer], ?_⟩
  simp [slotIds, outer, old, outside, Cfg.setTok, Cfg.putOut]

/-- The merged result comes with a token. No permission accepts it.
There are no threads for a step, even if a marked move may match a step. -/
theorem no_target (acc : Bool) (u : Target S env) :
    ¬ (sys M sem env).step (dest true) u ∧ ¬ (sys M sem env).move (dest true) acc u := by
  constructor
  · rintro ⟨_, st, _⟩
    exact Finset.notMem_empty _ st.mem_pool
  · rintro ⟨_, per, mv, _, _⟩
    cases mv with
    | quiet | node => cases per.2.2.1
    | cont ho _ _ =>
      have eq := MvLbl.cont.inj per.2.2.1
      obtain ⟨rfl, _, _, no⟩ := eq
      simp [merged, outer, Cfg.putOut, Cfg.setTok] at no

end

end SSA.GuardedLiberalJoin.Collection
