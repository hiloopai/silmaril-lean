module

public import Silmaril.SSA.HeapObservationCongruence.Defs

/-! A uniformly visible return whose observation has no footprint at
an allocation alias. Use the ordinary coarse-cell typing on fresh replies. -/

public section
namespace SSA.HeapObservationCongruence.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Standard BasePreservation Escape HeapTypicality Guarded
open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N]
local notation "I" => model N
local notation "E" => effects N

private theorem functional (γ : (I).env [Addr, Addr]) : ((offer N).fam γ).Functional :=
  fun _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm

theorem path : Observed.Path Coarse.Data 5 2 (code N).c :=
  .new (.op .alloc _ (.observe _ (functional N) (.op .read _ (.op .free _ (.jump (n := 0) (d := 0) _)))))

theorem typing : Proven (code N).typing := by
  let L := LTyR.arr Coarse.Data (freshExit (Weakening.result N)) Fx.one
  let e : Tm sig .pure [Addr, Addr] Addr := .var .z
  let T := ((offer N).subst e).star .emp
  let U := T.wk.and (Assn.eqTop e)
  have points : U.Entails (Coarse.points N .z) := by
    rintro ⟨γ, b⟩ w ⟨⟨p, _, hp, rfl, j⟩, hb⟩
    change b = (I).val e γ at hb
    rw [hb, join_func j (join_emp p)]
    exact hp.2.2
  have h : Proven (.reg .tot L.wk.wk.wk (Coarse.inspect N .z) U Fx.detNb) := by
    refine (Coarse.inspect_iff .z points).mpr ?_
    rintro ⟨⟨⟨γ, a⟩, k⟩, b⟩ _ y
    refine (freshExit_iff γ _ _).mpr ⟨y, ?_, (Weakening.result_iff _ _ _).mpr ⟨rfl, rfl⟩⟩
    rw [Weakening.empty_support]
    exact Finset.notMem_empty _
  have tail := (Coarse.contract_unit h).1
  simp only [RTm.subst₁, Weakening.load, RTm.subst, Tm.subst, Subst.lift, Subst.cons, Subst.id, Tm.up_pure] at tail
  let φ := Fx.one.both Fx.detNb
  have obs : Proven (.reg .tot L.wk.wk (.observe Addr (offer N) (Weakening.load .z)) T φ) :=
    .observe (𝓔 := E) (ε := Fx.detNb) e (functional N) tail
  refine .subEffectReg (𝓔 := E) (ε := Fx.detNb.both (Fx.detNb.both φ)) ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
  refine .new (𝓔 := E) (ε := Fx.detNb.both φ) (.conseq
    (.opFresh (Sg := specs N) (𝓔 := E) (f := .alloc) (ε := φ) (F := .emp) (Weakening.ptr .z) .unit rfl
      (.conseq obs ?_)) (fun _ w hw => ⟨w, emp, hw.1, rfl, join_emp w⟩))
  rintro ⟨⟨γ, a⟩, k⟩ w ⟨⟨p, _, hp, rfl, j⟩, fresh⟩
  refine ⟨p, emp, ⟨rfl, fresh, (Coarse.points_at _ _ _).mpr ⟨a, ?_⟩⟩, rfl, j⟩
  change p = Heap.single k ((I).val (Weakening.ptr .z) (γ, a)) at hp
  simpa only [e, Model.val_var, Weakening.val_ptr, Model.var] using hp

theorem rejects : emp ∉ Observed.safe (code N).c () := by
  intro h
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) (() : (I).env []))
  obtain ⟨_, _, _, g, rfl, k, j⟩ := h x hx
  obtain rfl := join_func (join_comm j) (join_emp g)
  have t := k x (fun _ => by rw [supp_unit]; exact Finset.disjoint_empty_right _) _ rfl _ (join_emp _)
  obtain ⟨_, _, _, ⟨_, hf, _⟩, _⟩ := t
  change Disjoint (supp (𝔸 := N) x) (supp (𝔸 := N) (((), x) : (I).env [Addr])) at hf
  rw [supp_prod, supp_name, Finset.disjoint_singleton_left] at hf
  exact hf (Finset.mem_union_right _ (Finset.mem_singleton_self _))

theorem visible : ProducerTest.Escaping (code N) ∧ ∀ γ, ¬ IsolatedCell.Hidden (code N).Q γ := by
  refine ⟨⟨⟨(), emp, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨⟩ _ y v w _ h
    obtain ⟨rfl, rfl⟩ := (Weakening.result_iff y v w).mp h
    change y ∈ supp (𝔸 := N) (Val.name y, (emp : Heap N))
    rw [supp_prod, Val.supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · rintro ⟨⟩ ⟨y, v, w, _, h, key, _⟩
    rw [(Weakening.result_iff y v w).mp h |>.2] at key
    exact Finset.notMem_empty _ key

end SSA.HeapObservationCongruence.Proofs
