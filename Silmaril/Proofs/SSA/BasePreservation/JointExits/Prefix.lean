module

public import Silmaril.Proofs.SSA.BasePreservation.JointExits.Loss

/-! Induct on the entire derivation. Preserve both the real loss and the
conflicting exit obligations, including under stoup composition. -/

public section

namespace SSA.BasePreservation.JointExits.Proofs
open Nom Ref SepAlg SSA.Std BaseStructure BaseStructure.Standard
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {l : sig.LTy} {γ : (model N).env Γ} {r : RTm (model N) Γ l .reg}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {H : EffAlg (model N)}
  {q z : N} {w : Heap N}
local notation "Md" => model N
local notation "Addr" => Ty.base Std.SBase.loc

theorem Exposes.substitute (h : Exposes q z r γ) (σ : Subst Γ Δ)
    (δ : (Md).env Δ) (e : (Md).substEnv σ δ = γ) : Exposes q z (r.subst σ) δ := by
  induction h generalizing Δ with
  | obs g =>
    refine .obs fun x hx => ?_
    rw [RTm.fam_substS, e] at hx ⊢
    obtain ⟨b, a⟩ := g x hx
    exact ⟨StartsFree.substitute b _ _ (by rw [Model.substEnv_lift, e]), a⟩
  | new K _ ih => exact .new K (fun b h => ih b h σ.lift (δ, b) (by rw [Model.substEnv_lift, e]))
  | alloc K _ ih => exact .alloc K (fun b h => ih b h σ.lift (δ, b) (by rw [Model.substEnv_lift, e]))
  | slet _ ih => exact .slet (ih σ δ e)

private theorem obs_step {U : Assn Md (A :: Γ)} {t : RTm Md (A :: Γ) l .reg}
    (a : (Md).ty A) (hf : (U.fam γ).Functional) {p s : Heap N}
    (h : p ∈ (U.fam γ).sat a) (j : Join p s w) :
    (Md).M.Step ((RTm.observe A U t).den γ) w ∅ (t.den (γ, a)) w := by
  have incl : supp (𝔸 := N) a ⊆ supp (U.fam γ) ∪ supp w := by
    rw [Heap.w1 _ _ _ j]
    exact (hf.supp_witness h).trans (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left)
  let u := observeSet (U.fam γ) w
  have mem : Res.mk ∅ (a, w) ∈ u := ⟨a, s, p, join_comm j, h, by rw [Finset.sdiff_eq_empty_iff_subset.mpr incl]⟩
  let act : (Md).sig.Act := ⟨.inr (.observe A), U.fam γ⟩
  have k : (Md).M.step act w = some u := by
    change orFault u = some u
    rw [orFault, ite_eq_right (Set.nonempty_iff_ne_empty.mp ⟨_, mem⟩)]
  refine ⟨act, fun x => t.den (γ, x), u, a, ?_, k, mem, Finset.empty_subset _,
    ⟨_, (RTm.observe A U t).supports_den γ, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  rw [RTm.den, Tree.node_eq_bind]
  rfl

private def Forces (L : LTyR Md Γ l) (r : RTm Md Γ l .reg) (P : Assn Md Γ) : Prop :=
  ∀ γ h s w q z, h ∈ P.sat γ → Join h s w → z ∉ w.dom → Exposes q z r γ →
    Drops (r.den γ) w q ∧ Cross z s (L.post γ) (L.post γ)

private theorem obs {U : Assn Md (A :: Γ)} {t : RTm Md (A :: Γ) l .reg} {F : Assn Md Γ}
    (e : Tm sig .pure Γ A) (hf : ∀ γ, (U.fam γ).Functional) {ε : H.E (A :: Γ)}
    (d : Der (specs N) H (.reg .tot L.wk t ((((U.subst e).star F).wk).and (Assn.eqTop e)) ε)) :
    Forces L (.observe A U t) ((U.subst e).star F) := by
  rintro γ h s w q z hh j hz hx
  cases hx with
  | obs g =>
    let x := (Md).val e γ
    let δ : (Md).env (A :: Γ) := (γ, x)
    obtain ⟨b, c, hb, hc, k⟩ := hh
    obtain ⟨_, _, jt⟩ := join_assoc k j
    obtain ⟨ft, ofr⟩ := g x ⟨b, hb⟩
    have hP : h ∈ ((U.subst e).star F).sat γ := ⟨b, c, hb, hc, k⟩
    have loss := free_drops d (γ := δ) ⟨hP, rfl⟩ j ft
    refine ⟨⟨loss.1, fun D => ?_⟩, ?_⟩
    · obtain ⟨B, y, v, run, hd, hm⟩ := loss.2 D
      exact ⟨_, y, v, .step (obs_step x (hf γ) hb jt) run, by rwa [Finset.empty_union], hm⟩
    · have c := ofr.cross (F := F.sat γ) hP j hz
      have td : (Md).M.TripleTotal (t.den δ) (star ((U.fam γ).sat x) (F.sat γ)) (L.post γ) := by
        have k := (valid d δ).1
        rw [LTyR.post_wk] at k
        exact ⟨fun _ h => k.1 _ ⟨h, rfl⟩, fun _ h => k.2 _ ⟨h, rfl⟩⟩
      exact c.bind (t := fun _ => t.den δ) (fun _ => ⟨_, t.supports_den δ⟩)
        (L.supports_post γ) (L.supports_post γ) (fun _ => td) (fun _ => td.1)

private theorem new_step {t : RTm Md (Addr :: Γ) l .reg} {b : N}
    (hg : b ∉ supp γ) (hw : b ∉ supp w) :
    (Md).M.Step ((RTm.new t).den γ) w {b} (t.den (γ, b)) w := by
  let act : (Md).sig.Act := ⟨.inr .new, ()⟩
  refine ⟨act, fun x => t.den (γ, x), newSet w, b, ?_, rfl, ⟨b, hw, rfl⟩, ?_,
    ⟨_, (RTm.new t).supports_den γ, Finset.disjoint_singleton_left.mpr hg⟩,
    Finset.disjoint_singleton_left.mpr hw, rfl⟩
  · rw [RTm.den, Tree.node_eq_bind]; rfl
  · change {b} ⊆ supp (𝔸 := N) (b, w)
    rw [supp_prod, supp_name]; exact Finset.subset_union_left

private theorem alloc_step {t : RTm Md (Addr :: Γ) l .reg} {b : N}
    (v : Tm sig .pure Γ (sig.esrc .alloc)) (hg : b ∉ supp γ) (hw : b ∉ supp w) :
    (Md).M.Step ((RTm.op (I := Md) SEOp.alloc v t).den γ) w {b} (t.den (γ, b)) (w.set b ((Md).val v γ)) := by
  let a : Val N := (Md).val v γ
  let act : (Md).sig.Act := ⟨.inl SEOp.alloc, a⟩
  have ha : b ∉ supp (𝔸 := N) a := fun hb => hg (supp_val v γ hb)
  refine ⟨act, fun x => t.den (γ, x), _, b, ?_, Std.step_alloc a w, ⟨b, hw, ha, rfl⟩, ?_,
    ⟨_, (RTm.op (I := Md) SEOp.alloc v t).supports_den γ, Finset.disjoint_singleton_left.mpr hg⟩,
    Finset.disjoint_singleton_left.mpr hw, rfl⟩
  · rw [RTm.den, Tree.node_eq_bind]; rfl
  · change {b} ⊆ supp (𝔸 := N) (b, w.set b a)
    rw [supp_prod, supp_name]; exact Finset.subset_union_left

private theorem fresh {s : Heap N} {t : RTm Md (Addr :: Γ) l .reg} (K : Finset N)
    (step : ∀ b ∉ K, b ∉ supp γ → b ∉ supp w → b ≠ z → b ≠ q →
      ∃ u, (Md).M.Step (r.den γ) w {b} (t.den (γ, b)) u ∧ (q ∈ u.dom → q ∈ w.dom) ∧
        Drops (t.den (γ, b)) u q ∧ Cross z s (L.post γ) (L.post γ)) :
    Drops (r.den γ) w q ∧ Cross z s (L.post γ) (L.post γ) := by
  have go (D : Finset N) : q ∈ w.dom ∧ Cross z s (L.post γ) (L.post γ) ∧
      ∃ B x u, (Md).M.Exits (r.den γ) w B x u ∧ Disjoint B D ∧ q ∉ u.dom := by
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert z (insert q (K ∪ (supp γ ∪ (supp w ∪ D)))))
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hb
    simp only [not_or] at hb
    obtain ⟨bz, bq, bk, bg, bw, bd⟩ := hb
    obtain ⟨_, i, k, h, cross⟩ := step b bk bg bw bz bq
    obtain ⟨B, x, u, e, hd, hn⟩ := h.2 D
    exact ⟨k h.1, cross, _, x, u, .step i e,
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr bd, hd⟩, hn⟩
  exact ⟨⟨(go ∅).1, fun D => (go D).2.2⟩, (go ∅).2.1⟩

private theorem generated {t : RTm Md (Addr :: Γ) l .reg} (k : Forces L.wk t (P.wk.and .fresh)) :
    Forces L (.new t) P := by
  rintro γ h s w q z hh j hz e
  cases e with
  | new K h' =>
    refine fresh (t := t) K fun b bk bg bw _ _ => ?_
    have f : Disjoint (supp (𝔸 := N) b) (supp γ) := by rwa [supp_name, Finset.disjoint_singleton_left]
    have o := k (γ, b) h s w q z ⟨hh, f⟩ j hz (h' b bk)
    rw [LTyR.post_wk] at o
    exact ⟨w, new_step bg bw, id, o⟩

private theorem action {F : Assn Md Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
    {e : Tm sig .pure Γ ((specs N).sp f).G} {t : RTm Md (sig.etrg f :: Γ) l .reg}
    (k : Forces L.wk t (((((specs N).sp f).postAt v e).star F.wk).and .fresh)) :
    Forces L (.op f v t) ((((specs N).sp f).preAt v e).star F) := by
  rintro γ h s w q z ⟨p, u, hp, hu, a⟩ j hz c
  cases c with
  | @alloc _ _ v t _ K h' =>
    obtain rfl := hp
    have eq := join_func (join_comm a) (join_emp u)
    subst h
    refine fresh (t := t) K fun b bk bg bw bz bq => ?_
    have f : Disjoint (supp (𝔸 := N) b) (supp γ) := by rwa [supp_name, Finset.disjoint_singleton_left]
    let value : Val N := (Md).val v γ
    obtain ⟨s', v', j'⟩ := join_assoc' (join_comm (Heap.join_single (fun a => bw (Heap.dom_subset_supp w a)) value)) j
    have nw : z ∉ (w.set b value).dom := by simp [bz.symm, hz]
    have o := k (γ, b) s' s _ q z ⟨⟨_, u, rfl, hu, v'⟩, f⟩ j' nw (h' b bk)
    rw [LTyR.post_wk] at o
    exact ⟨_, alloc_step v bg bw, by simp [bq.symm], o⟩

private theorem compose {k : sig.LTy} {M : LTyR Md Γ k} {t : RTm Md Γ l (.lab k)}
    {u : RTm Md Γ k .reg} {ε : Fx} (body : Forces M u P)
    (hu : ValidReg .tot M u P ε) (ht : ValidLab .tot L t M) : Forces L (.slet t u) P := by
  rintro γ h s w q z hh j hz e
  cases e with
  | slet k =>
    obtain ⟨loss, ov⟩ := body γ h s w q z hh j hz k
    have hd := t.funSupports_den γ
    refine ⟨⟨loss.1, fun D => ?_⟩, ov.bind (t := t.den γ) (fun x => ⟨_, hd.apply x⟩)
      (L.supports_post γ) (L.supports_post γ) (fun x => (ht γ x).1) (fun x => (ht γ x).triple)⟩
    obtain ⟨B, x, w', a, hB, no⟩ := loss.2 (D ∪ (supp s ∪ supp γ))
    rw [Finset.disjoint_union_right] at hB
    obtain ⟨_, k, hx⟩ := (hu γ).triple.exits (M.supports_post γ) hh j a hB.2
    obtain ⟨C, y, w'', b, hC, nq⟩ := avoids_key (hd.apply x) (ht γ x).1 hx k no D
    exact ⟨_, y, w'', a.bind hd (hB.2.mono_right Finset.subset_union_right) b,
      Finset.disjoint_union_left.mpr ⟨hB.1, hC⟩, nq⟩

private def Forced : Judg Md H → Prop
  | .reg m L r P _ => m = .tot → Forces L r P
  | _ => True

private theorem forced {j : Judg Md H} (d : Der (specs N) H j) : Forced j := by
  induction d with
  | subEffectReg _ _ ih | eqEffectReg _ _ _ ih _ _ => exact ih
  | narrowReg _ sub ih =>
    intro m γ h s w q z u j hz p
    obtain ⟨loss, c⟩ := ih m γ h s w q z u j hz p
    exact ⟨loss, c.mono (fun a k => sub.sound.1 γ a.1 k) (fun a k => sub.sound.1 γ a.1 k)⟩
  | thenReg _ _ ih =>
    intro m γ h s w q z u j hz p
    rw [LTyR.post_seq]
    exact ih m γ h s w q z u j hz p
  | conseq _ k ih => exact fun m γ h s w q z e => ih m γ h s w q z (k γ e)
  | or _ _ a b => exact fun m γ h s w q z e => e.elim (a m γ h s w q z) (b m γ h s w q z)
  | bot => exact fun _ _ _ _ _ _ _ e => e.elim
  | exReg _ ih =>
    rintro m γ h s w q z ⟨x, hx⟩ j hz p
    have t := ih m (γ, x) h s w q z hx j hz
    rw [RTm.den_wk, LTyR.post_wk, wk_eq_subst] at t
    exact t (Exposes.substitute p _ _ (by rw [Model.substEnv_ofRen, Model.renEnv_wk]))
  | frameReg _ _ ih =>
    rintro m γ _ s w q z ⟨a, b, ha, hb, k⟩ j hz p
    obtain ⟨t, u, l⟩ := join_assoc k j
    obtain ⟨loss, c⟩ := ih m γ a t w q z ha l hz p
    rw [LTyR.post_star]
    exact ⟨loss, c.frame u hb⟩
  | roInv d hr _ _ _ ih =>
    rintro m γ _ s w q z ⟨a, b, ⟨ha, _⟩, _, k⟩ j hz p
    obtain ⟨t, _, l⟩ := join_assoc k j
    exact (Drops.not_ro (ih m γ a t w q z ha l hz p).1 (((valid d γ).2 .ro hr).1 a ha t w l)).elim
  | op _ _ _ ih => exact fun m => action (fun γ h s w q z k => ih m γ h s w q z k.1)
  | opFresh _ _ _ _ ih => exact fun m => action (ih m)
  | new _ ih => exact fun m => generated (ih m)
  | observe e hf d _ => rintro rfl; exact obs e hf d
  | sletReg a b _ ih => rintro rfl; exact compose (ih rfl) (valid b) (valid a)
  | newInhaleTotal =>
    rintro _ _ _ _ _ _ _ _ _ _ c
    cases c with
    | new K t =>
      obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset K
      cases t b hb
  | forgetReg => exact fun m => Mode.noConfusion m
  | _ => first | exact trivial | rintro _ _ _ _ _ _ _ _ _ _ p; cases p

/-- Every total derivation admits two ownerships of z at the same return.
At least one real execution loses q. The crossed heaps need not be executions. -/
theorem Exposes.force {ε : H.E Γ} (p : Exposes q z r γ) (d : Der (specs N) H (.reg .tot L r P ε))
    {h s : Heap N} (hh : h ∈ P.sat γ) (j : Join h s w) (hz : z ∉ w.dom) :
    Drops (r.den γ) w q ∧ Cross z s (L.post γ) (L.post γ) :=
  forced d rfl γ _ _ _ _ _ hh j hz p

/-- No choice of one-name replacement specification repairs this producer,
even after arbitrary totally typed postcomposition. -/
theorem Exposes.no_replace {r : RTm Md Γ (.arr A) .reg} (p : Exposes q z r γ)
    {Q : Assn Md (A :: Addr :: Γ)} (hq : NoChoice Q) (hz : z ∈ supp γ) {w : Heap N}
    (hw : w ∈ P.sat γ) (hn : z ∉ w.dom) (ε : H.E Γ) (φ : Fx) :
    ¬ Der (specs N) H (.reg .tot (.arr A (freshExit Q) φ) r P ε) :=
  fun d => no_cross φ hq hz (Exposes.force p d hw (join_emp w) hn).2

end SSA.BasePreservation.JointExits.Proofs
