module

public import Silmaril.SSA.BasePreservation.CallDomain.Test.Defs

/-! A full replacement with an inhabited caller and a disabled escaping input.
The producer proof admits both inputs. -/

public section
noncomputable section

namespace SSA.BasePreservation.CallDomain.Test.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open Coarse (Data)
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig}

abbrev off (N : Type) [DecidableEq N] [Infinite N] : (model N).env args := ((), .inl ())
abbrev on (N : Type) [DecidableEq N] [Infinite N] : (model N).env args := ((), .inr ())

theorem left_post (a : N) (x : Val N) (w : Heap N) :
    w ∈ (post N).sat ((off N, a), x) ↔ x = .num 0 ∧ w = emp := by
  change x = (model N).val select (off N, a) ∧ w = emp ↔ _
  simp only [select, Model.val, Model.var, off, val_numT]

theorem right_post (a : N) (x : Val N) (w : Heap N) :
    w ∈ (post N).sat ((on N, a), x) ↔ x = .name a ∧ w = emp := by
  change x = (model N).val select (on N, a) ∧ w = emp ↔ _
  simp only [select, Model.val, Model.var, on, Weakening.val_ptr]

theorem empty_support (γ : (model N).env args) : supp (𝔸 := N) γ = ∅ :=
  Finset.subset_empty.mp (supp_subset (by intro π _; obtain ⟨u, x | x⟩ := γ <;> rfl))

abbrev D := On (specs N) (HeapTypicality.effects N) NoReplace
local macro "ok" : term => `(by unfold NoReplace; decide)

private abbrev L (N : Type) [DecidableEq N] [Infinite N] := LTyR.arr Data (freshExit (post N)) Fx.one

private theorem wkD {j : Site.J N} (d : D j) (A : sig.Ty) : D (wk A j) := by
  rw [← wk_subst]
  exact on_wk (heapSubst N) ok (fun _ => ok) (fun h => h rfl) d A

private theorem second :
    D (.reg .tot (L N).wk (Coarse.issue N []).wk.wk
      ((Assn.emp (I := model N) (Γ := args)).wk.and (Assn.inrTop (.var .z))) Fx.detNb) := by
  let G : Assn (model N) (.unit :: args) := (Assn.inrTop (.var .z)).and .emp
  have h := wkD (wkD (regular_insert (Coarse.total (N := N)) trivial) flag) .unit
  refine .conseq ok (.narrowReg ok (.frameReg ok h G) (.arr ?_ (Fx.le_refl _))) ?_
  · rintro ⟨⟨⟨u, b⟩, c⟩, x⟩ w ⟨p, f, hp, ⟨hb, rfl⟩, j⟩
    rw [join_func j (join_emp p)]
    change (model N).val (Γ := args) (.var .z) (u, b) = .inr c at hb
    simp only [Model.val, Model.var] at hb
    subst b
    change p ∈ (freshExit (Weakening.result N)).sat (u, x) at hp
    obtain ⟨a, _, ha⟩ := (freshExit_iff _ _ _).mp hp
    exact (freshExit_iff (on N) x p).mpr
      ⟨a, by rw [empty_support]; exact Finset.notMem_empty _, (right_post _ _ _).mpr ((Weakening.result_iff _ _ _).mp ha)⟩
  · rintro γ w ⟨hw, hb⟩
    exact ⟨w, emp, hw, ⟨hb, rfl⟩, join_emp _⟩

theorem producer : D (site N).produce := by
  change D (.reg .tot (L N) (branch N) .emp Fx.detNb)
  unfold branch
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.one.both Fx.detNb) ok
    (.case (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (ε' := Fx.detNb) ok ?_ second)
    (Fx.le_both (Fx.one_le _) (Fx.le_refl _))
  refine .conseq ok (.app ok (.stoup ok) (numT 0) (Fx.one_le _)) ?_
  rintro ⟨⟨u, b⟩, c⟩ w ⟨hw, hb⟩
  change (model N).val (Γ := args) (.var .z) (u, b) = .inl c at hb
  simp only [Model.val, Model.var] at hb
  subst b
  change w ∈ (freshExit (post N)).sat (off N, (model N).val (Γ := .unit :: args) (numT 0) (off N, c))
  rw [val_numT]
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) (off N))
  exact (freshExit_iff _ _ _).mpr ⟨a, ha, (left_post _ _ _).mpr ⟨rfl, hw⟩⟩

theorem left : D (site N).left := by
  have t : D (.lab .part (site N).L (.lam (site N).r) (L N)) :=
    .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok
      (.conseq ok (.app ok (.stoup ok) (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial))
  refine .conseq ok (.sletReg ok t (.forgetReg ok producer)) ?_
  rintro γ w ⟨p, f, hp, ⟨_, rfl⟩, j⟩
  rwa [join_func j (join_emp p)]

theorem right : D (site N).right := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects N)
    (ε := Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one))) ok ?_ (Fx.le_none _)
  refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both Fx.one)) ok .unit ?_ ?_
  · intro γ w p u q v x y hj hk hu hv
    have e : u = v := (site N).exactPre γ hu hv
    cases e
    exact ⟨rfl, join_cancel hj hk⟩
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one) ok
    (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok ?_)
  exact .conseq ok (.app ok (.stoup ok) (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial)

theorem valid : (site N).produce.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) (toDer producer)

private theorem unbound : Live.Unbound (site N) (off N) emp := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) (off N))
  have p := (left_post a (.num 0) emp).mpr ⟨rfl, rfl⟩
  apply (Live.unbound_iff (site N) valid rfl ha p).mpr
  change a ∉ supp (𝔸 := N) ((Val.num 0 : Val N), (emp : Heap N))
  simp only [supp_prod, Val.supp_num, NomSepAlg.supp_emp, Finset.union_empty]
  exact Finset.notMem_empty _

theorem exposes : Live.Exposes (site N) (Subst.ofRen (Ren.wk (A := Addr))) := by
  by_contra hn
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) (on N))
  have p := (right_post a (.name a) emp).mpr ⟨rfl, rfl⟩
  have u := (Live.location_iff (site N)).mp hn (on N) emp rfl
  have h := (Live.unbound_iff (site N) valid rfl ha p).mp u
  apply h
  change a ∈ supp (𝔸 := N) (Val.name a, (emp : Heap N))
  rw [supp_prod, Val.supp_name]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

private theorem caller {γ : (model N).env args} {f : Heap N} (h : f ∈ (site N).F.sat γ) : γ = off N := by
  obtain ⟨u, b⟩ := γ
  have he : b = (model N).val (Γ := []) (.inl .unit) u := h.1
  simp only [Model.val] at he
  cases he
  rfl

theorem recovers (σ : Subst args Δ) : Proven (subst (heapSubst N) (site N).equation σ) := by
  apply (remaining_iff (site N) σ ((covered_of_noReplace producer).substitute σ)
    ((covered_of_noReplace left).substitute σ) ((covered_of_noReplace right).substitute σ)).mpr
  refine .conseqEq (.botEq _ _) ?_
  rintro δ w ⟨⟨p, f, hp, hf, _⟩, hm⟩
  have no := ((changed_iff (site N) σ valid δ hp w).mp hm).2
  change p = emp at hp
  rw [hp, caller hf] at no
  exact no unbound

theorem inhabited (a : N) :
    emp ∈ (input (site N) (Subst.ofRen (Ren.wk (A := Addr)))).sat (((), .inl ()), a) := by
  refine ⟨emp, emp, rfl, ?_, join_emp _⟩
  change emp ∈ (site N).F.sat ((model N).substEnv (Subst.ofRen (Ren.wk (A := Addr))) (off N, a))
  rw [Model.substEnv_ofRen, Model.renEnv_wk]
  refine ⟨?_, rfl⟩
  change Sum.inl () = (model N).val (Γ := []) (.inl .unit) ()
  simp only [Model.val]

end SSA.BasePreservation.CallDomain.Test.Proofs
