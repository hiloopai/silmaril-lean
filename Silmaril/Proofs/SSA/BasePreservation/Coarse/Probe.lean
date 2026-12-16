module

public import Silmaril.Proofs.SSA.BasePreservation.Coarse.Programs

/-! A syntactic exit test. At an observation the rule has to accept
alternative heaps, even ones never produced by the preceding action. -/

public section

namespace SSA.BasePreservation.Coarse.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}

open scoped Pointwise ProdAlg

variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r : RTm (model N) Γ l .reg} {γ : (model N).env Γ} {x : (model N).lab l} {w : Heap N}
  {H : EffAlg (model N)}

theorem sound {j : Judg (model N) H} (d : Der (specs N) H j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) d

/-- A return to the empty heap, with bound names avoiding any requested set. -/
@[expose] def Clears (r : RTm (model N) Γ l .reg) (γ : (model N).env Γ) (w : Heap N)
    (x : (model N).lab l) : Prop :=
  ∀ S : Finset N, ∃ B, (model N).M.Exits (r.den γ) w B x emp ∧ Disjoint B S

/-- Input and output heaps at the outer constructors are empty.
At the unit observation the input is consumed entirely by its footprint. -/
inductive Probe : {Γ : Ctx sig} → {l : sig.LTy} → RTm (model N) Γ l .reg →
    (model N).env Γ → Heap N → (model N).lab l → Prop
  | new {Γ : Ctx sig} {l : sig.LTy} {γ : (model N).env Γ} {x : (model N).lab l}
      {r : RTm (model N) (Addr :: Γ) l .reg} :
      (∀ a, Probe r (γ, a) emp x) → Probe (.new r) γ emp x
  | alloc {Γ : Ctx sig} {l : sig.LTy} {γ : (model N).env Γ} {x : (model N).lab l}
      {r : RTm (model N) (Addr :: Γ) l .reg} {v : Tm sig .pure Γ Data} :
      (∀ a, Probe r (γ, a) (Heap.single a ((model N).val v γ)) x) → Probe (.op .alloc v r) γ emp x
  | obs {Γ : Ctx sig} {l : sig.LTy} {γ : (model N).env Γ} {w : Heap N} {x : (model N).lab l}
      {r : RTm (model N) (.unit :: Γ) l .reg} {Q : Assn (model N) (.unit :: Γ)} :
      (∀ p f, p ∈ Q.sat (γ, ()) → Join p f w → f = emp) →
      (∃ u, u ∈ Q.sat (γ, ()) ∧ Clears r (γ, ()) u x) →
      (∃ B y, (model N).M.Exits ((RTm.observe .unit Q r).den γ) w B y emp) →
      Probe (.observe .unit Q r) γ w x

theorem probe_subst (h : Probe r γ w x) (σ : Subst Γ Δ) (δ : (model N).env Δ)
    (e : (model N).substEnv σ δ = γ) : Probe (r.subst σ) δ w x := by
  induction h generalizing Δ with
  | new _ ih =>
    exact .new (fun a => ih a σ.lift (δ, a) (by rw [Model.substEnv_lift, e]))
  | alloc _ ih =>
    refine .alloc (fun a => ?_)
    rw [Model.val_subst, e]
    exact ih a σ.lift (δ, a) (by rw [Model.substEnv_lift, e])
  | @obs Γ l γ w x r Q hf ht hd =>
    have eq : (Q.substS σ.lift).sat (δ, ()) = Q.sat (γ, ()) := by
      change Q.sat ((model N).substEnv σ.lift (δ, ())) = _
      rw [Model.substEnv_lift, e]
    refine .obs ?_ ?_ ?_
    · exact fun p f hp j => hf p f (eq ▸ hp) j
    · obtain ⟨u, hu, hr⟩ := ht
      refine ⟨u, eq.symm ▸ hu, ?_⟩
      unfold Clears
      rw [RTm.den_subst, Model.substEnv_lift, e]
      exact hr
    · change ∃ B y, (model N).M.Exits (((RTm.observe .unit Q r).subst σ).den δ) w B y emp
      rwa [RTm.den_subst, e]

omit [Infinite N] in
private theorem empty_frame {p f : Heap N} (h : Join p f emp) : f = emp := by
  have hd : f.dom = ∅ := (Finset.union_eq_empty.mp (Heap.join_dom h).symm).2
  exact Heap.ext_val (funext fun a => Heap.val_eq_none (by rw [hd]; exact Finset.notMem_empty a))

private theorem empty_out {B C : Finset N} {y : (model N).lab l} {u : Heap N}
    (h : Res.mk B (x, (emp : Heap N)) = Res.mk C (y, u)) : u = emp := by
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp h
  exact (congrArg Prod.snd he).symm.trans (NomSepAlg.smul_emp π)

private theorem frame {p f : Heap N} (h : Probe r γ w x) (ht : TypReg L r P) (hp : p ∈ P.sat γ)
    (hj : Join p f w) : f = emp := by
  cases h with
  | new | alloc => exact empty_frame hj
  | obs _ _ hd =>
    obtain ⟨_, _, he⟩ := hd
    obtain ⟨_, _, _, hu, eq, hs⟩ := he.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
      (supp f ∪ supp γ)
    obtain ⟨_, hj', _⟩ := (ht γ).exits (L.supports_post γ) hp hj hu hs
    rw [empty_out eq] at hj'
    exact empty_frame hj'

private theorem ro (h : Probe r γ w x) (ht : (model N).M.RoOut (r.den γ) w) : w = emp := by
  cases h with
  | new | alloc => rfl
  | obs _ _ hd =>
    obtain ⟨B, y, he⟩ := hd
    rcases ht.2 with ha | ⟨_, _, _, hu⟩
    · exact (ha.2 _ ⟨B, y, emp, he, rfl⟩).elim
    · exact empty_out (hu _ ⟨B, y, emp, he, rfl⟩)

private theorem fresh (γ : (model N).env Γ) :
    ∃ a : N, ∀ w, w ∈ (Assn.fresh (A := Addr)).sat (γ, a) := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  refine ⟨a, fun _ => ?_⟩
  change Disjoint (supp (𝔸 := N) a) (supp γ)
  rwa [supp_name, Finset.disjoint_singleton_left]

private def Forces (L : LTyR (model N) Γ l) (r : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) :=
  ∀ γ w x, w ∈ P.sat γ → Probe r γ w x → emp ∈ L.at γ x

private theorem action {F : Assn (model N) Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
    {e : Tm sig .pure Γ ((specs N).sp f).G} {r : RTm (model N) (sig.etrg f :: Γ) l .reg}
    (h : Forces L.wk r (((((specs N).sp f).postAt v e).star F.wk).and Assn.fresh)) :
    Forces L (.op f v r) ((((specs N).sp f).preAt v e).star F) := by
  rintro γ w x ⟨p, q, _, hq, hj⟩ g
  cases g with
  | @alloc _ _ _ _ _ v ha =>
    obtain rfl := empty_frame hj
    obtain ⟨a, hf⟩ := fresh γ
    have hp := h (γ, a) (Heap.single a ((model N).val v γ)) x
      ⟨⟨_, emp, rfl, hq, join_emp _⟩, hf _⟩ (ha a)
    rwa [LTyR.at_wk] at hp

private theorem inspect_test {Q : Assn (model N) (A :: Γ)} {e : Tm sig .pure Γ A}
    {r : RTm (model N) (A :: Γ) l .reg} {F : Assn (model N) Γ}
    (ht : TypReg L.wk r (((Q.subst e).star F).wk.and (Assn.eqTop e))) :
    Forces L (.observe A Q r) ((Q.subst e).star F) := by
  rintro γ w x ⟨p, q, hp, hq, hj⟩ g
  cases g with
  | obs f h _ =>
    obtain rfl := f p q hp hj
    obtain ⟨u, hu, hd⟩ := h
    let δ : (model N).env (.unit :: Γ) := (γ, ())
    obtain ⟨B, he, hs⟩ := hd (supp δ)
    obtain ⟨q, j, hpost⟩ := (ht δ).exits (L.wk.supports_post δ) ⟨⟨u, emp, hu, hq, join_emp u⟩, rfl⟩
      (join_emp u) he (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hs)
    rw [empty_frame (join_comm j), LTyR.post_wk] at hpost
    exact hpost

private def Test : Judg (model N) H → Prop
  | .reg _ L r P _ => Forces L r P
  | _ => True

private theorem test {j : Judg (model N) H} (d : Der (specs N) H j) : Test j := by
  induction d with
  | forgetReg _ ih | subEffectReg _ _ ih | eqEffectReg _ _ _ ih _ _ => exact ih
  | conseq _ h ih => exact fun γ w x hw => ih γ w x (h γ hw)
  | narrowReg _ h ih => exact fun γ w x hw g => h.sound.1 γ x (ih γ w x hw g)
  | or _ _ ih k => exact fun γ w x hw g => hw.elim (fun a => ih γ w x a g) (fun a => k γ w x a g)
  | bot => exact fun _ _ _ h => h.elim
  | exReg _ ih =>
    rintro γ w x ⟨a, ha⟩ g
    have h := ih (γ, a) w x ha
    rw [wk_eq_subst, LTyR.at_wk] at h
    exact h (probe_subst g _ _ (by rw [Model.substEnv_ofRen, Model.renEnv_wk]))
  | thenReg _ _ ih =>
    intro γ w x hw g
    rw [LTyR.at_seq]
    exact ih γ w x hw g
  | frameReg d _ ih =>
    rintro γ w x ⟨p, q, hp, hq, j⟩ g
    obtain rfl := frame g (ValidReg.typ (sound d)) hp j
    obtain rfl := join_func j (join_emp p)
    rw [LTyR.at_star]
    exact ⟨emp, emp, ih γ _ x hp g, hq, join_emp emp⟩
  | roInv d hr _ _ _ ih =>
    rintro γ w x ⟨p, q, ⟨hp, hi⟩, hq, j⟩ g
    obtain rfl := ro g (((sound d γ).2 .ro hr).1 p hp q w j)
    obtain rfl := empty_frame j
    obtain rfl := empty_frame (join_comm j)
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨emp, emp, ⟨ih γ _ x hp g, hi⟩, hq, join_emp emp⟩
  | new _ ih =>
    rintro γ w x hw g
    cases g with
    | new hg =>
      obtain ⟨a, ha⟩ := fresh γ
      have h := ih (γ, a) emp x ⟨hw, ha _⟩ (hg a)
      rwa [LTyR.at_wk] at h
  | newInhaleTotal =>
    intro γ w x hw g
    cases g with
    | new hg => obtain ⟨a⟩ := Infinite.nonempty N; cases hg a
  | op _ _ _ ih => exact action (fun γ w x hw => ih γ w x hw.1)
  | opFresh _ _ _ _ ih => exact action ih
  | observe _ _ t _ => exact inspect_test (ValidReg.typ (sound t))
  | _ => first | exact trivial | intro _ _ _ _ g; cases g

theorem necessary {ε : H.E Γ} (d : Der (specs N) H (.reg μ L r P ε))
    (hw : w ∈ P.sat γ) (g : Probe r γ w x) : emp ∈ L.at γ x :=
  test d γ w x hw g

end SSA.BasePreservation.Coarse.Proofs
