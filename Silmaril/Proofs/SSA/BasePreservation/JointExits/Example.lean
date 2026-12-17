module

public import Silmaril.SSA.BasePreservation.JointExits.Example.Defs
public import Silmaril.SSA.BasePreservation.JointExits.Inline.Thms
public import Silmaril.SSA.BasePreservation.ObservedBlock.Example.Thms

/-! The trial uses the fresh allocation rule. The footprint also accepts the
added location as a key while keeping the observation reply fixed. -/

public section

namespace SSA.BasePreservation.JointExits.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg ObservedBlock.Example
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N]

theorem inline_trial (N : Type) [DecidableEq N] [Infinite N] (k : ℕ) :
    Proven (ProtectedNames.trial (inlined N k)) := by
  let W := freshExit (output N k)
  let L := LTyR.arr .unit W Fx.one
  let H := footprint N k
  let h : Tm sig .pure (Addr :: Params) Addr := .var (.s .z)
  let y : Tm sig .pure (Addr :: Addr :: Params) Addr := .var .z
  let Z : Assn (model N) (Addr :: Addr :: Params) := (W.subst .unit).wk.wk
  let E := HeapTypicality.effects N
  let D := On (specs N) E (fun a => a ≠ Rule.replace)
  have free : D (.reg .tot L.wk.wk (dispose N (Addr :: Params))
      ((((specs N).sp .free).preAt y .unit).star Z) (Fx.detNb.both .one)) := by
    refine .op (𝓔 := E) (ε := Fx.one) (f := SEOp.free) (by decide) y .unit ?_
    rw [free_postAt]
    refine .conseq (by decide) (.app (by decide) (.stoup (by decide)) .unit (Fx.le_refl _)) ?_
    rintro _ _ ⟨_, q, rfl, hq, j⟩
    rw [join_func (join_comm j) (join_emp q)]
    exact hq
  rw [free_preAt] at free
  have aux : ((((H.subst h).star .emp).wk).and (Assn.eqTop h)).Entails ((ptAny y).star Z) := by
    rw [Std.star_emp]
    rintro ⟨⟨γ, a⟩, b⟩ w ⟨⟨_, ⟨s, t, hs, ht, j⟩, _⟩, hv⟩
    refine ⟨s, t, ?_, ht, j⟩
    change b = (model N).val h (γ, a) at hv
    rw [Model.val_var] at hv
    subst b
    change s = Heap.single ((model N).val (.var .z) γ) ((model N).val (numT 0) γ) at hs
    refine ⟨(model N).val (numT 0) γ, ?_⟩
    simpa only [y, Model.val_var, Model.var] using hs
  have hf : ∀ δ, (H.fam δ).Functional := fun _ _ _ _ _ _ _ _ _ _ a b => a.1.trans b.1.symm
  have obs := On.observe (𝓔 := E) (ε := Fx.detNb.both .one) (by decide) h hf (.conseq (by decide) free aux)
  rw [Std.star_emp] at obs
  have ent : (((((specs N).sp .alloc).postAt (numT k) .unit).star (input N).wk).and .fresh).Entails
      (H.subst h) := by
    rintro ⟨γ, a⟩ _ ⟨⟨p, q, hp, hq, j⟩, hz⟩
    exact ⟨rfl, ⟨q, p, hq, ⟨a, hp, hz⟩, join_comm j⟩, hz⟩
  have act := On.opFresh (𝓔 := E) (ε := Fx.one.both (Fx.detNb.both .one)) (f := SEOp.alloc)
    (by decide) (numT k) .unit rfl (On.conseq (by decide) obs ent)
  have d : D (inlined N k).typing :=
    .subEffectReg (by decide) (.conseq (by decide) act (fun _ w i => ⟨emp, w, rfl, i, join_comm (join_emp w)⟩))
      ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial, trivial⟩⟩
  apply ProtectedNames.trial_iff.mpr
  exact toDer (weaken (heapSubst N) (by decide) (fun _ => by decide) (by decide) d Addr)

private theorem old_mem (γ : (model N).env Params) : γ.2 ∈ supp (𝔸 := N) γ := by
  rw [show supp (𝔸 := N) γ = _ from supp_cons γ.1 γ.2, supp_name]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

private theorem start (γ : (model N).env Params) : Heap.single γ.2 (.num 0) ∈ (input N).sat γ := by
  change _ = Heap.single ((model N).val (.var .z) γ) ((model N).val (numT 0) γ)
  rw [Model.val_var, val_numT]
  rfl

private theorem finish (k : ℕ) (γ : (model N).env Params) (b : N) (u : Heap N) :
    u ∈ (output N k).sat ((γ, b), ()) ↔ u = Heap.single b (.num k) := by
  change u = Heap.single b ((model N).val (numT k) γ) ↔ _
  rw [val_numT]

private theorem offer (k : ℕ) (γ : (model N).env Params) {a b : N}
    (ha : a ∉ supp γ) (hb : b ∉ supp γ) :
    (Heap.single γ.2 (.num 0)).set b (.num k) ∈ (footprint N k).sat ((γ, a), γ.2) := by
  have ne : b ≠ γ.2 := fun e => hb (e ▸ old_mem γ)
  refine ⟨?_, ⟨_, _, start γ, ?_, Heap.join_single (by simpa using ne) _⟩, ?_⟩
  · change γ.2 = (model N).val (Γ := Addr :: Params) (.var (.s .z)) (γ, a)
    rw [Model.val_var]
    rfl
  · exact (freshExit_iff (Q := output N k) γ () _).mpr ⟨b, hb, (finish _ _ _ _).mpr rfl⟩
  · change Disjoint (supp a) (supp γ)
    rwa [supp_name, Finset.disjoint_singleton_left]

theorem inline_exposes (k : ℕ) (γ : (model N).env Params) (z : N) (hz : z ∉ supp γ) :
    Exposes γ.2 z (inlined N k).c γ := by
  refine .alloc (supp γ) fun b hb => .obs ?_
  rintro x ⟨w, hx, _⟩
  change x = (model N).val (Γ := Addr :: Params) (.var (.s .z)) (γ, b) at hx
  rw [Model.val_var] at hx
  change x = γ.2 at hx
  obtain rfl := hx
  refine ⟨⟨_, _, rfl, by rw [Model.val_var]; rfl⟩, ?_⟩
  intro p h hn
  obtain ⟨_, ⟨a, c, ha, hc, j⟩, _⟩ := h
  obtain ⟨y, hy, co⟩ := (freshExit_iff (Q := output N k) γ () _).mp hc
  rw [(finish _ _ _ _).mp co, (code N k).exactPre γ ha (start γ)] at j
  have ne : z ≠ y := by
    intro e
    rw [Heap.join_dom j, e] at hn
    simp at hn
  refine ⟨.num k, _, Heap.single y (.num k), Heap.join_set j (by simpa using ne) _, offer _ γ hb hz,
    by simpa using ne⟩

theorem cannot_normalize {A : sig.Ty} (k : ℕ) (t : RTm (model N) (Addr :: Params) (.arr A) (.lab (.arr .unit)))
    {Q : Assn (model N) (A :: Addr :: Addr :: Params)} (hq : NoChoice Q) (ε : Fx) :
    ¬ Proven (.reg .tot (.arr A (freshExit Q) .one) (.slet t (inlined N k).c.wk)
      ((input N).wk.and .fresh) ε) := by
  obtain ⟨y⟩ := Infinite.nonempty N
  let γ : (model N).env Params := (((), y), y)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  have hw : Heap.single γ.2 (.num 0) ∈ (((input N).wk (A := Addr)).and .fresh).sat (γ, z) :=
    ⟨start γ, by change Disjoint (supp z) (supp γ); rwa [supp_name, Finset.disjoint_singleton_left]⟩
  have hin : z ∈ supp (𝔸 := N) (γ, z) := by rw [supp_prod, supp_name]; simp
  have hout : z ∉ (Heap.single γ.2 (.num 0)).dom := by
    rw [Heap.single_dom, Finset.mem_singleton]
    exact fun e => hz (e ▸ old_mem γ)
  have h := (inline_exposes k γ z hz).substitute (Subst.ofRen (Ren.wk (A := Addr))) (γ, z)
    (by rw [Model.substEnv_ofRen, Model.renEnv_wk])
  rw [← wk_eq_subst] at h
  exact (Exposes.slet (u := t) h).no_replace (H := HeapTypicality.effects N) hq hin hw hout ε .one

end SSA.BasePreservation.JointExits.Proofs
