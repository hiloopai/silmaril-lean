module

public import Silmaril.Proofs.SSA.BasePreservation.ObservedBlock.Observation

/-! Hide the action reply in the extracted label’s entry. Preserve
fresh-action typing and use stoup β outside the action. All structural
steps, including active invariance, retain their original grades. -/

public section
namespace SSA.BasePreservation.ObservedBlock.Proofs
open Ref Nom SSA.Std BaseStructure Standard Footprints Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {L : LTyR (model N) Γ l} {m : Mode} {ε : Fx}
  {R : Assn (model N) Γ} {H : Assn (model N) (A :: Γ)} {u : RTm (model N) (A :: Γ) l .reg}

local notation "E" => HeapTypicality.effects N

private noncomputable def scopedHeap (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) : Assn (model N) Γ where
  sat γ := {w | supp (𝔸 := N) w ⊆ supp γ}
  smul_mem _ _ _ h _ hx := mem_supp_smul.mpr (h (mem_supp_smul.mp hx))

private theorem part {p q w : Heap N} {γ : (model N).env Γ} (j : Join p q w)
    (h : w ∈ (scopedHeap N Γ).sat γ) : p ∈ (scopedHeap N Γ).sat γ := by
  change supp (𝔸 := N) w ⊆ supp γ at h
  rw [Heap.w1 _ _ _ j] at h
  exact Finset.subset_union_left.trans h

private theorem postOwned (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f))
    (e : Tm sig .pure Γ ((specs N).sp f).G) :
    Owned ((((specs N).sp f).postAt v e).star (R.and (scopedHeap N Γ)).wk) := by
  have hx : HeapTypicality.Exact (((specs N).sp f).postAt v e) := by
    cases f <;> intro δ u hu w hw
    case read => exact hu.2.trans hw.2.symm
    all_goals exact hu.trans hw.symm
  rintro ⟨γ, a⟩ w ⟨s, t, hs, ⟨_, ht⟩, j⟩
  rw [Heap.w1 _ _ _ j]
  refine Finset.union_subset (Owned.of_exact hx _ _ hs) ?_
  rw [supp_prod]
  exact ht.trans Finset.subset_union_left

private theorem cut {X : sig.Ty} {T : Assn (model N) (X :: Γ)} {U : Assn (model N) (A :: X :: Γ)}
    (h : Owned T) (b : RTm (model N) (A :: Γ) l .reg)
    (d : Proven (.reg m L.wk (.observe A U (.app (RTm.lam b).wk.wk (.var .z))) T ε)) :
    ∃ M, Proven (.lab m L (.lam b) M) ∧
      Proven (.reg m M.wk (.observe A U (.app .stoup (.var .z))) T ε) := by
  obtain ⟨t, r⟩ := block h (b := b.ren Ren.wk.lift) d
  let M := LTyR.arr A (reached U T) ε
  have a : Proven (.lab m L.wk (RTm.lam b).wk M) := t
  refine ⟨M.ex, .exLab a, ?_⟩
  have q := Der.thenReg r ε
  refine .subEffectReg (.narrowReg q (.arr (fun δ _ k => ⟨δ.1.2, k⟩) ⟨And.right, And.right, And.right⟩)) ?_
  exact ⟨fun k => ⟨trivial, k⟩, fun k => ⟨trivial, k⟩, fun k => ⟨trivial, k⟩⟩

theorem receive_subst (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (H : Assn (model N) (A :: sig.etrg f :: Γ))
    (σ : Subst Γ Δ) :
    (receive f v H).subst σ = receive f (v.subst σ) (H.substS σ.lift.lift) := by
  simp only [receive, RTm.subst, Tm.subst, Tm.up_pure, Subst.lift]

private def Head : Site.J N → Prop
  | .reg (Γ := Γ) (l := l) m L r P ε =>
    ∀ (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) A (H : Assn (model N) (A :: sig.etrg f :: Γ))
      (b : RTm (model N) (A :: Γ) l .reg), r = (receive f v H).ssubst (.lam b) →
      Proven (.reg m L (.slet (.lam b) (receive f v H)) (P.and (scopedHeap N Γ)) ε)
  | _ => True

private theorem heads {j : Site.J N} (d : Proven j) : Head j := by
  induction d with
  | @op m Γ l L f v e F r ε d _ =>
    rintro g w A H b h
    cases h
    obtain ⟨M, t, s⟩ := cut (postOwned (R := F) f v e) b
      (.conseq d (fun _ _ ⟨p, q, hp, hq, j⟩ => ⟨p, q, hp, hq.1, j⟩))
    refine .conseq (.sletReg t (.op (𝓔 := E) (ε := ε) v e s)) ?_
    rintro γ _ ⟨⟨p, q, hp, hq, k⟩, ha⟩
    exact ⟨p, q, hp, ⟨hq, part (join_comm k) ha⟩, k⟩
  | @opFresh m Γ l L f v e F r ε fr d _ =>
    rintro g w A H b h
    cases h
    let T := ((((specs N).sp f).postAt v e).star (F.and (scopedHeap N Γ)).wk).and Assn.fresh
    obtain ⟨M, t, s⟩ := cut (T := T) (fun γ w h => postOwned (R := F) f v e γ w h.1) b
      (.conseq d (fun _ _ ⟨⟨p, q, hp, hq, j⟩, a⟩ => ⟨⟨p, q, hp, hq.1, j⟩, a⟩))
    refine .conseq (.sletReg t (.opFresh (𝓔 := E) (ε := ε) v e fr s)) ?_
    rintro γ _ ⟨⟨p, q, hp, hq, k⟩, ha⟩
    exact ⟨p, q, hp, ⟨hq, part (join_comm k) ha⟩, k⟩
  | eqEffectReg d e u ih _ _ =>
    rintro f v A H b rfl
    have z := ih f v A H b rfl
    have a := Der.stoupBetaReg (toMode_reg z (Mode.Below.part _))
      (.conseq (toMode_reg d (Mode.Below.part _)) (fun _ _ h => h.1))
    exact .eqEffectReg z (.transReg a (.conseqEq e (fun _ _ h => h.1))) (.conseq u (fun _ _ h => h.1))
  | conseq _ hp ih => exact fun _ _ _ _ _ e => .conseq (ih _ _ _ _ _ e) (fun γ _ h => ⟨hp γ h.1, h.2⟩)
  | narrowReg _ hl ih => exact fun _ _ _ _ _ e => .narrowReg (ih _ _ _ _ _ e) hl
  | or _ _ ih ik =>
    exact fun _ _ _ _ _ e => .conseq (.or (ih _ _ _ _ _ e) (ik _ _ _ _ _ e))
      (fun _ _ h => h.1.elim (fun a => .inl ⟨a, h.2⟩) (fun a => .inr ⟨a, h.2⟩))
  | @exReg m Γ l L X P r ε _ ih =>
    rintro f v A H b rfl
    let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := X))
    have k := ih f (v.subst σ) A (H.substS σ.lift.lift) (b.subst σ.lift)
      (by rw [wk_eq_subst, ssubst_subst, receive_subst, RTm.subst])
    have eq : (RTm.slet (.lam b) (receive f v H)).wk (A := X) =
        .slet (.lam (b.subst σ.lift)) (receive f (v.subst σ) (H.substS σ.lift.lift)) := by
      rw [wk_eq_subst, RTm.subst, RTm.subst, receive_subst]
    rw [← eq] at k
    refine .conseq (.exReg k) ?_
    rintro γ w ⟨⟨x, hp⟩, hw⟩
    refine ⟨x, hp, ?_⟩
    change supp (𝔸 := N) w ⊆ supp (γ, x)
    rw [supp_prod]
    exact hw.trans Finset.subset_union_left
  | bot => exact fun _ _ _ _ _ _ => .conseq .bot (fun _ _ h => h.1)
  | frameReg _ F ih =>
    rintro _ _ _ _ _ e
    refine .conseq (.frameReg (ih _ _ _ _ _ e) F) ?_
    rintro _ _ ⟨⟨p, q, hp, hq, j⟩, hs⟩
    exact ⟨p, q, ⟨hp, part j hs⟩, hq, j⟩
  | roInv _ hr G F δ ih =>
    rintro _ _ _ _ _ e
    refine .conseq (.roInv (ih _ _ _ _ _ e) hr G F δ) ?_
    rintro _ _ ⟨⟨p, q, ⟨hp, hg⟩, hq, j⟩, hs⟩
    exact ⟨p, q, ⟨⟨hp, part j hs⟩, hg⟩, hq, j⟩
  | subEffectReg _ he ih => exact fun _ _ _ _ _ e => .subEffectReg (ih _ _ _ _ _ e) he
  | thenReg _ δ ih => exact fun _ _ _ _ _ e => .thenReg (ih _ _ _ _ _ e) δ
  | forgetReg _ ih => exact fun _ _ _ _ _ e => .forgetReg (ih _ _ _ _ _ e)
  | _ => first | exact trivial | intro _ _ _ _ _ h; cases h

variable {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
  {U : Assn (model N) (A :: sig.etrg f :: Γ)} {b : RTm (model N) (A :: Γ) l .reg}

theorem extract (hr : Owned R)
    (d : Proven (.reg m L ((receive f v U).ssubst (.lam b)) R ε)) :
    Proven (.reg m L (.slet (.lam b) (receive f v U)) R ε) ∧
      Proven (.eqReg L ((receive f v U).ssubst (.lam b)) (.slet (.lam b) (receive f v U)) R) := by
  have z := (heads d f v A U b rfl).conseq (P' := R) (fun γ w hw => ⟨hw, hr γ w hw⟩)
  exact ⟨z, .symmReg (.stoupBetaReg (toMode_reg z (Mode.Below.part _)) (toMode_reg d (Mode.Below.part _)))⟩

variable {p : Parameters.Code N Γ} {body : RTm (model N) (A :: Γ) (.arr p.A) .reg}

theorem equation (σ : Subst Γ Δ) (shape : p.c = (receive f v U).ssubst (.lam body))
    (h : ProtectedNames.Relayed true body ∨ AllocationKeys.Allocated p.P p.Q ∧ AllocationKeys.Check false body)
    (d : Proven (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) ε)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  let x := RTm.slet (.lam body) (receive f v U)
  have folded : p.c.subst σ = (receive f (v.subst σ) (U.substS σ.lift.lift)).ssubst (.lam (body.subst σ.lift)) := by
    rw [shape, ssubst_subst, receive_subst, RTm.subst]
  have openTerm : x.subst σ = .slet (.lam (body.subst σ.lift)) (receive f (v.subst σ) (U.substS σ.lift.lift)) := by
    simp only [x, RTm.subst, receive_subst]
  have hp := Owned.of_exact p.exactPre
  rw [folded] at d
  obtain ⟨t, e⟩ := extract (hp.substitute σ) d
  rw [← openTerm] at t e
  rw [← folded] at e
  refine ProducerTest.alternative σ (ε := Fx.nbOnly) trivial ?_ e
  rcases h with h | ⟨a, h⟩
  · exact ProtectedNames.nonblocking_relayed σ hp ⟨h, .inr (.direct _), trivial⟩ t
  · have k : AllocationKeys.Check false x := ⟨h, Bool.noConfusion, .inl trivial⟩
    exact AllocationKeys.retype σ hp a (k.subst σ) t

theorem fresh (shape : p.c = (receive f v U).ssubst (.lam body))
    (h : ProtectedNames.Relayed true body ∨ AllocationKeys.Allocated p.P p.Q ∧ AllocationKeys.Check false body)
    (d : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) := by
  let q := { p with ε := Fx.nbOnly, nb := trivial }
  have t : Proven (wk Addr q.typing) := ProtectedNames.trial_iff.mp d
  rw [← wk_subst] at t
  simp only [Parameters.Code.typing, subst, ctx, csubst] at t
  have e := equation (p := p) (Subst.ofRen (Ren.wk (A := Addr))) shape h t
  have e := wk_subst (ProducerTest.equation p) Addr ▸ e
  exact .conseqEq e (fun _ _ hw => hw.1)

end SSA.BasePreservation.ObservedBlock.Proofs
