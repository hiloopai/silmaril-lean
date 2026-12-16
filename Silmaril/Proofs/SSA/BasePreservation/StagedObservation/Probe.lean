module

public import Silmaril.SSA.BasePreservation.StagedObservation.Defs

/-! An inversion test for allocation prefixes. In contrast to an
operational run, the observation must accept *every* heap in its
footprint at the given witness. Carry an arbitrary frame throughout
the test to exclude derivations applying a frame rule prematurely. -/

public section
namespace SSA.BasePreservation.StagedObservation.Proofs
open Nom Ref SSA.Std BaseStructure Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {γ : (model N).env Γ} {r : RTm (model N) Γ l .reg} {w z : Heap N} {x : (model N).lab l}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {H : EffAlg (model N)}

theorem sound {j : Judg (model N) H} (d : Der (specs N) H j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) d

omit [Infinite N] in
theorem empty_of_card {p : Heap N} (h : p.dom.card = 0) : p = emp :=
  Heap.ext_val (funext fun a => Heap.val_eq_none (by rw [Finset.card_eq_zero.mp h]; exact Finset.notMem_empty a))

omit [Infinite N] in
theorem card {p f : Heap N} (j : Join p f w) : w.dom.card = p.dom.card + f.dom.card := by
  rw [Heap.join_dom j, Finset.card_union_of_disjoint (Heap.join_iff.mp j).1]

omit [Infinite N] in
private theorem empty {p q : Heap N} (j : Join p q emp) : p = emp ∧ q = emp := by
  have h : 0 = p.dom.card + q.dom.card := card j
  exact ⟨empty_of_card (by omega), empty_of_card (by omega)⟩

/-- Test an exit `(x,z)`. The external heap cannot help to cover the
observation. Allocation may skip any finite set of extra addresses. -/
inductive Probe : {Γ : Ctx sig} → {l : sig.LTy} → RTm (model N) Γ l .reg →
    (model N).env Γ → Heap N → (model N).lab l → Heap N → Prop
  | alloc {Γ : Ctx sig} {l : sig.LTy} {γ : (model N).env Γ}
      {w z : Heap N} {x : (model N).lab l} {v : Tm sig .pure Γ (.base .val)} {r : RTm (model N) (Addr :: Γ) l .reg}
      (skip : Finset N) :
      ¬ (model N).M.RoOut ((RTm.op (I := model N) .alloc v r).den γ) w →
      (∀ a ∉ skip, ∀ u, Join (Heap.single a ((model N).val v γ)) w u → Probe r (γ, a) u x z) →
      Probe (.op .alloc v r) γ w x z
  | obs {Γ : Ctx sig} {l : sig.LTy} {γ : (model N).env Γ}
      {w z : Heap N} {x : (model N).lab l} {A : sig.Ty}
      {Q : Assn (model N) (A :: Γ)} {r : RTm (model N) (A :: Γ) l .reg} :
      ¬ (model N).M.RoOut ((RTm.observe A Q r).den γ) w →
      (∀ a p f, p ∈ Q.sat (γ, a) → Join p f w → f = emp ∧
        ∀ D : Finset N, ∃ u ∈ Q.sat (γ, a), ∃ B, (model N).M.Exits (r.den (γ, a)) u B x z ∧ Disjoint B D) →
      Probe (.observe A Q r) γ w x z

private theorem Probe.active (h : Probe r γ w x z) : ¬ (model N).M.RoOut (r.den γ) w := by
  cases h <;> assumption

private theorem Probe.reindex (h : Probe r γ w x z) (σ : Subst Γ Δ) (δ : (model N).env Δ)
    (e : (model N).substEnv σ δ = γ) : Probe (r.subst σ) δ w x z := by
  have k : ¬ (model N).M.RoOut ((r.subst σ).den δ) w := by rw [RTm.den_subst, e]; exact h.active
  induction h generalizing Δ with
  | alloc S _ a ih =>
    refine .alloc S k ?_
    intro y hy u j
    rw [Model.val_subst, e] at j
    exact ih y hy u j σ.lift (δ, y) (by rw [Model.substEnv_lift, e])
      (by rw [RTm.den_subst, Model.substEnv_lift, e]; exact (a y hy u j).active)
  | obs _ h =>
    refine .obs k ?_
    intro a
    simp only [Assn.substS, Assn.map, RTm.den_subst]
    rw [Model.substEnv_lift, e]
    exact h a

private def Forced (L : LTyR (model N) Γ l) (r : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) :=
  ∀ {γ p f w x z}, p ∈ P.sat γ → Join p f w → Probe r γ w x z → f = emp ∧ z ∈ L.at γ x

private theorem action {F : Assn (model N) Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
    {e : Tm sig .pure Γ ((specs N).sp f).G} {r : RTm (model N) (sig.etrg f :: Γ) l .reg}
    (h : Forced L.wk r (((((specs N).sp f).postAt v e).star F.wk).and .fresh)) :
    Forced L (.op f v r) ((((specs N).sp f).preAt v e).star F) := by
  rintro γ p t w x z ⟨u, q, hp, hq, j⟩ jt g
  cases g with
  | @alloc _ _ _ _ _ _ v _ S _ a =>
    change u = emp at hp
    rw [hp] at j
    rw [join_func (join_comm j) (join_emp q)] at jt
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (S ∪ supp (𝔸 := N) γ ∪ w.dom)
    simp only [Finset.mem_union, not_or] at hy
    let b := Heap.single y ((model N).val v γ)
    have jw : Join b w (b.union w) := Heap.join_iff.mpr
      ⟨by rw [Heap.single_dom, Finset.disjoint_singleton_left]; exact hy.2, rfl⟩
    obtain ⟨_, i, k⟩ := join_assoc' jw jt
    have hi : Disjoint (supp (𝔸 := N) y) (supp γ) := by
      rw [supp_name, Finset.disjoint_singleton_left]; exact hy.1.2
    have d := h (γ := (γ, y)) ⟨⟨b, q, rfl, hq, i⟩, hi⟩ k (a y hy.1.1 _ jw)
    rwa [LTyR.at_wk] at d

private theorem observation {Q : Assn (model N) (A :: Γ)} {e : Tm sig .pure Γ A}
    {r : RTm (model N) (A :: Γ) l .reg} {F : Assn (model N) Γ}
    (d : TypReg L.wk r (((Q.subst e).star F).wk.and (Assn.eqTop e))) :
    Forced L (.observe A Q r) ((Q.subst e).star F) := by
  rintro γ p t w x z ⟨b, q, hp, hq, j⟩ jt g
  cases g with
  | obs _ a =>
    obtain ⟨f, jf, k⟩ := join_assoc j jt
    let δ : (model N).env (A :: Γ) := (γ, (model N).val e γ)
    obtain ⟨rfl, alt⟩ := a _ _ _ hp k
    obtain ⟨rfl, rfl⟩ := empty jf
    obtain ⟨u, hu, B, ret, hs⟩ := alt (supp δ)
    obtain ⟨s, js, post⟩ := (d δ).exits (L.wk.supports_post δ) ⟨⟨u, emp, hu, hq, join_emp u⟩, rfl⟩
      (join_emp u) ret (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hs)
    rw [LTyR.post_wk] at post
    exact ⟨rfl, join_func js (join_emp s) ▸ post⟩

private def Test : Judg (model N) H → Prop
  | .reg _ L r P _ => Forced L r P
  | _ => True

private theorem invert {j : Judg (model N) H} (d : Der (specs N) H j) : Test j := by
  induction d with
  | forgetReg _ h | subEffectReg _ _ h | eqEffectReg _ _ _ h _ _ => exact h
  | conseq _ a h => exact fun hp j g => h (a _ hp) j g
  | narrowReg _ a h =>
    intro γ _ _ _ x _ hp j g
    obtain ⟨f, k⟩ := h hp j g
    exact ⟨f, a.sound.1 γ x k⟩
  | or _ _ h k => exact fun hp j g => hp.elim (fun t => h t j g) (fun t => k t j g)
  | bot => exact fun hp _ _ => hp.elim
  | exReg _ h =>
    rintro γ _ _ _ x z ⟨u, hu⟩ j g
    have a := h (γ := (γ, u)) hu j (x := x) (z := z)
    rw [wk_eq_subst, LTyR.at_wk] at a
    exact a (g.reindex _ _ (by rw [Model.substEnv_ofRen, Model.renEnv_wk]))
  | thenReg _ _ h =>
    intro _ _ _ _ _ _ hp j g
    rw [LTyR.at_seq]
    exact h hp j g
  | frameReg _ _ h =>
    rintro _ _ _ _ _ z ⟨p, q, hp, hq, j⟩ jt g
    obtain ⟨_, jf, k⟩ := join_assoc j jt
    obtain ⟨rfl, hi⟩ := h hp k g
    obtain ⟨rfl, rfl⟩ := empty jf
    rw [LTyR.at_star]
    exact ⟨rfl, z, emp, hi, hq, join_emp z⟩
  | roInv d hr _ _ _ _ =>
    rintro γ _ _ _ _ _ ⟨p, _, ⟨hp, _⟩, _, j⟩ jt g
    obtain ⟨_, _, jf⟩ := join_assoc j jt
    exact (g.active (((sound d γ).2 .ro hr).1 p hp _ _ jf)).elim
  | op _ _ _ h => exact action (fun hp j g => h hp.1 j g)
  | opFresh _ _ _ _ h => exact action h
  | observe _ _ t _ => exact observation (ValidReg.typ (sound t))
  | _ => first | exact trivial | intro _ _ _ _ _ _ _ _ g; cases g

theorem necessary {m : Mode} {ε : H.E Γ} (d : Der (specs N) H (.reg m L r P ε))
    (hw : w ∈ P.sat γ) (g : Probe r γ w x z) : z ∈ L.at γ x :=
  (invert d hw (join_emp w) g).2

end SSA.BasePreservation.StagedObservation.Proofs
