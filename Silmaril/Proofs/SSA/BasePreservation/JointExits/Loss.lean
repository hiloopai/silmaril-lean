module

public import Silmaril.SSA.BasePreservation.JointExits.Inline.Defs
public import Silmaril.SSA.BasePreservation.JointExits.Thms

/-! At a free, apply the two-run lemma to the continuation with the freed key
added back as a hypothetical frame. This is where totality matters. -/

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

theorem Drops.not_ro {c : (Md).T ((Md).lab l)} (h : Drops c w q) : ¬ (Md).M.RoOut c w := by
  obtain ⟨B, x, t, run, _, ho⟩ := h.2 ∅
  rintro ⟨_, ⟨_, no⟩ | ⟨y, _, _, uniq⟩⟩
  · exact no _ ⟨B, x, t, run, rfl⟩
  obtain ⟨π, eq, hπ⟩ := Res.mk_eq_mk.mp (uniq _ ⟨B, x, t, run, rfl⟩).symm
  have f : π • (y, w) = (y, w) := supp_supports _ _ fun a ha => (hπ a ha).1 (Finset.notMem_empty _)
  have e : w = t := congrArg Prod.snd (f.symm.trans eq)
  exact ho (e ▸ h.1)

theorem valid {j : Judg (model N) H} (d : Der (specs N) H j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) d

private theorem free_step (v : Tm sig .pure Γ Addr) (r : RTm Md (.unit :: Γ) l .reg)
    (hq : (Md).val v γ = q) (h : q ∈ w.dom) :
    (Md).M.Step ((RTm.op (I := Md) SEOp.free v r).den γ) w ∅ (r.den (γ, ())) (w.erase q) := by
  let a : (Md).sig.Act := ⟨.inl SEOp.free, q⟩
  have ha : (Md).M.step a w = some {Res.mk ∅ ((), w.erase q)} := by
    change (mach N).step ⟨SEOp.free, q⟩ w = _
    exact (Std.step_free q w).trans (ite_eq_left h)
  let c := RTm.op (I := Md) SEOp.free v r
  refine ⟨a, fun x => r.den (γ, x), _, (), ?_, ha, rfl, Finset.empty_subset _,
    ⟨_, c.supports_den γ, Finset.disjoint_empty_left _⟩, Finset.disjoint_empty_left _, rfl⟩
  rw [RTm.den, hq, Tree.node_eq_bind]
  rfl

theorem StartsFree.substitute (h : StartsFree r γ q) (σ : Subst Γ Δ)
    (δ : (Md).env Δ) (e : (Md).substEnv σ δ = γ) : StartsFree (r.subst σ) δ q := by
  obtain ⟨v, t, rfl, ev⟩ := h
  exact ⟨_, _, rfl, by rw [Model.val_subst, e, ev]⟩

private def Needs : Judg Md H → Prop
  | .reg m _ r P _ => m = .tot → ∀ γ h s w q, h ∈ P.sat γ → Join h s w →
    StartsFree r γ q → Drops (r.den γ) w q
  | _ => True

private theorem free_rule {F : Assn Md Γ} {r : RTm Md (.unit :: Γ) l .reg} {v : Tm sig .pure Γ Addr}
    {e : Tm sig .pure Γ .unit} {ε : Fx}
    (hr : ValidReg .tot L.wk r ((((specs N).sp SEOp.free).postAt v e).star F.wk) ε)
    {h s : Heap N} (hh : h ∈ ((((specs N).sp SEOp.free).preAt v e).star F).sat γ)
    (hj : Join h s w) (ev : (Md).val v γ = q) :
    Drops ((RTm.op (I := Md) SEOp.free v r).den γ) w q := by
  obtain ⟨a, b, ⟨u, hu⟩, hb, j⟩ := hh
  change a = Heap.single ((Md).val v γ) u at hu
  rw [ev] at hu
  obtain rfl := hu
  obtain ⟨t, ht, k⟩ := join_assoc j hj
  have hn := Heap.not_mem_right k (l := q) (by simp)
  have he := join_func (join_comm k) (Heap.join_single hn u)
  have mem : q ∈ w.dom := by rw [he]; simp
  have erase : w.erase q = t := by rw [he, Heap.erase_set hn]
  let δ : (Md).env (.unit :: Γ) := (γ, ())
  have post : b ∈ ((((specs N).sp SEOp.free).postAt v e).star F.wk).sat δ :=
    ⟨emp, b, rfl, hb, join_comm (join_emp _)⟩
  refine ⟨mem, fun D => ?_⟩
  obtain ⟨B, x, v', run, hd, hm⟩ := avoids_key (r.supports_den δ) (hr δ).1 post ht hn D
  rw [← erase] at run
  exact ⟨_, x, v', .step (free_step v r ev mem) run, by rwa [Finset.empty_union], hm⟩

private theorem needs {j : Judg Md H} (d : Der (specs N) H j) : Needs j := by
  induction d with
  | subEffectReg _ _ ih | eqEffectReg _ _ _ ih _ _ | narrowReg _ _ ih | thenReg _ _ ih => exact ih
  | conseq _ p ih => exact fun m γ h s w q e => ih m γ h s w q (p γ e)
  | or _ _ a b => exact fun m γ h s w q e => e.elim (a m γ h s w q) (b m γ h s w q)
  | bot => exact fun _ _ _ _ _ _ e => e.elim
  | exReg _ ih =>
    rintro m γ h s w q ⟨x, hx⟩ j e
    have t := ih m (γ, x) h s w q hx j
    rw [RTm.den_wk, wk_eq_subst] at t
    exact t (StartsFree.substitute e _ _ (by rw [Model.substEnv_ofRen, Model.renEnv_wk]))
  | frameReg _ _ ih =>
    rintro m γ _ s w q ⟨a, b, ha, _, k⟩ j e
    obtain ⟨t, _, l⟩ := join_assoc k j
    exact ih m γ a t w q ha l e
  | roInv _ _ _ _ _ ih =>
    rintro m γ _ s w q ⟨a, b, ⟨ha, _⟩, _, k⟩ j e
    obtain ⟨t, _, l⟩ := join_assoc k j
    exact ih m γ a t w q ha l e
  | op v e d _ =>
    rintro rfl γ _ _ _ q hh j ⟨_, _, eq, ev⟩
    cases eq
    exact free_rule (valid d) hh j ev
  | opFresh _ _ f _ _ =>
    rintro _ _ _ _ _ _ _ _ ⟨_, _, eq, _⟩
    cases eq
    cases f
  | forgetReg => exact fun m => Mode.noConfusion m
  | _ => first | exact trivial | rintro _ _ _ _ _ _ _ _ ⟨_, _, eq, _⟩; cases eq

/-- An arbitrary typed inline continuation cannot always restore a freed address. -/
theorem free_drops {ε : H.E Γ} (d : Der (specs N) H (.reg .tot L r P ε))
    {h s : Heap N} (hh : h ∈ P.sat γ) (j : Join h s w) (t : StartsFree r γ q) :
    Drops (r.den γ) w q := needs d rfl γ _ _ _ _ hh j t

end SSA.BasePreservation.JointExits.Proofs
