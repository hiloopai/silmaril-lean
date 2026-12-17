module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Allocation
import Silmaril.Proofs.SSA.BaseStructure.Standard.Nonblocking
import Silmaril.SSA.BaseStructure.Weakening.Thms

/-!
# The same producer need not admit a stronger fresh exit

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable {l : Std.sig.LTy} {A : Std.sig.Ty}

/-- An inhale that can pass a proposed ghost using the empty heap.
Its continuation can return x, leaving any heap unchanged and allocating
away from any finite set of names. -/
private def Probe (r : RTm (Std.model 𝔸) Γ l .reg)
    (γ : (Std.model 𝔸).env Γ) (x : (Std.model 𝔸).lab l) : Prop :=
  match r with
  | .inhale A Q r => ∃ a : (Std.model 𝔸).ty A, emp ∈ Q.sat (γ, a) ∧
      ∀ (w : Heap 𝔸) (D : Finset 𝔸), ∃ B, (Std.model 𝔸).M.Exits (r.den (γ, a)) w B x w ∧ Disjoint B D
  | _ => False

private theorem probe_wk {r : RTm (Std.model 𝔸) Γ l .reg}
    {γ : (Std.model 𝔸).env Γ} {x : (Std.model 𝔸).lab l} (h : Probe r γ x) (b : (Std.model 𝔸).ty A) :
    Probe r.wk (γ, b) x := by
  cases r with
  | inhale _ Q r =>
    obtain ⟨a, hq, ha⟩ := h
    rw [wk_eq_subst, RTm.subst]
    refine ⟨a, ?_, ?_⟩
    · change emp ∈ Q.sat ((Std.model 𝔸).substEnv (Subst.ofRen Ren.wk).lift ((γ, b), a))
      rwa [Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk]
    · rw [RTm.den_subst, Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk]
      exact ha
  | _ => exact h.elim

private def Necessary : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop
  | .reg _ L r P _ => ∀ γ x, Probe r γ x → P.sat γ ⊆ L.at γ x
  | _ => True

private theorem inhale_necessary {Q : Assn (Std.model 𝔸) (A :: Γ)} {F : Assn (Std.model 𝔸) Γ}
    {r : RTm (Std.model 𝔸) (A :: Γ) l .reg} {L : LTyR (Std.model 𝔸) Γ l} {m : Mode} {ε : Fx}
    (h : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m L.wk r (Q.star F.wk) ε)) :
    ∀ γ x, Probe (.inhale A Q r) γ x → F.sat γ ⊆ L.at γ x := by
  rintro γ x ⟨a, ha, he⟩ w hw
  have hv := Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ h => h.elim) (toMode_reg h (Mode.Below.part _))
  obtain ⟨B, hx, hd⟩ := he w (supp (𝔸 := 𝔸) ((γ, a) : (Std.model 𝔸).env (A :: Γ)))
  have hpre : w ∈ (Q.star F.wk).sat (γ, a) := ⟨emp, w, ha, hw, join_comm (join_emp w)⟩
  obtain ⟨q, hj, hq⟩ := (hv (γ, a)).1.exits ((L.wk (A := A)).supports_post (γ, a))
    hpre (join_emp w) hx (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
  obtain rfl := join_func hj (join_emp q)
  rw [LTyR.post_wk] at hq
  exact hq

private theorem necessary {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}
    (h : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) j) : Necessary j := by
  induction h with
  | inhale h _ | inhaleTotal _ h _ => exact inhale_necessary h
  | forgetReg _ ih | subEffectReg _ _ ih | eqEffectReg _ _ _ ih _ _ => exact ih
  | conseq _ h ih => exact fun γ x hx _ hw => ih γ x hx (h γ hw)
  | narrowReg _ h ih => exact fun γ x hx _ hw => h.sound.1 γ x (ih γ x hx hw)
  | or _ _ ih ih' => exact fun γ x hx _ hw => hw.elim (fun h => ih γ x hx h) (fun h => ih' γ x hx h)
  | bot => exact fun _ _ _ _ hw => hw.elim
  | exReg _ ih =>
    rintro γ x hx w ⟨a, ha⟩
    have he := ih (γ, a) x (probe_wk hx a) ha
    rwa [LTyR.at_wk] at he
  | thenReg _ _ ih =>
    intro γ x hx
    rw [LTyR.at_seq]
    exact ih γ x hx
  | frameReg _ _ ih =>
    rintro γ x hx w ⟨p, q, hp, hq, hj⟩
    rw [LTyR.at_star]
    exact ⟨p, q, ih γ x hx hp, hq, hj⟩
  | roInv _ _ _ _ _ ih =>
    rintro γ x hx w ⟨p, q, ⟨hp, hf⟩, hq, hj⟩
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨p, q, ⟨ih γ x hx hp, hf⟩, hq, hj⟩
  | _ => first | exact trivial | exact fun _ _ h => False.elim h

theorem inhale_probe {l : Std.sig.LTy} {A : Std.sig.Ty} {m : Mode} {ε : Fx}
    {L : LTyR (Std.model 𝔸) Γ l} {P : Assn (Std.model 𝔸) Γ} {Q : Assn (Std.model 𝔸) (A :: Γ)}
    {r : RTm (Std.model 𝔸) (A :: Γ) l .reg} {γ : (Std.model 𝔸).env Γ}
    {a : (Std.model 𝔸).ty A} {x : (Std.model 𝔸).lab l}
    (d : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg m L (.inhale A Q r) P ε))
    (h : emp ∈ Q.sat (γ, a))
    (e : ∀ (w : Heap 𝔸) (D : Finset 𝔸), ∃ B, (Std.model 𝔸).M.Exits (r.den (γ, a)) w B x w ∧ Disjoint B D) :
    P.sat γ ⊆ L.at γ x :=
  necessary d γ x ⟨a, h, e⟩

private abbrev N : Std.sig.Ty := .base .loc
private abbrev R (c : Rule) : Prop := NoInv c ∧ NoReplace c
local macro "ok" : term => `(by unfold R NoInv NoReplace; decide)

private theorem returned (γ : (Std.model 𝔸).env Γ) (a b : 𝔸) (w : Heap 𝔸) :
    w ∈ (returnedName 𝔸 Γ).sat ((γ, a), b) ↔ b = a ∧ w = emp := by
  change b = (Std.model 𝔸).val (Γ := N :: Γ) (.var .z) (γ, a) ∧ w = emp ↔ _
  simp only [Model.val, Model.var]

private theorem temporary_type :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.reg .tot (.arr N (returnedName 𝔸 Γ) .one) (temporary 𝔸 Γ) .emp Fx.detNb) := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.detNb.both (Fx.detNb.both Fx.one)) ok ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩
  refine .conseq ok (.op (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .alloc) (F := .emp) (ε := Fx.detNb.both Fx.one) ok (.pop Std.SPOp.ptr (.var .z)) .unit ?_) ?_
  swap
  · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩
  refine .conseq ok (.op (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (f := .free) (F := .emp) (ε := Fx.one) ok (.var .z) .unit ?_) ?_
  · refine .conseq ok (.app ok (.stoup ok) (.var (.s (.s .z))) (Fx.one_le _)) ?_
    rintro ⟨⟨⟨γ, b⟩, a⟩, i⟩ w ⟨p, q, rfl, rfl, hj⟩
    change w ∈ (returnedName 𝔸 Γ).sat ((γ, b),
      (Std.model 𝔸).val (Γ := .unit :: N :: N :: Γ) (.var (.s (.s .z))) (((γ, b), a), i))
    simp only [Model.val, Model.var]
    exact (returned γ b b w).mpr ⟨rfl, join_func hj (join_emp _)⟩
  · rintro ⟨δ, a⟩ w ⟨p, q, hp, hq, hj⟩
    refine ⟨p, q, ?_, hq, hj⟩
    change ∃ v, p = Heap.single ((Std.model 𝔸).val (Γ := N :: N :: Γ) (.var .z) (δ, a)) v
    simp only [Model.val, Model.var]
    exact ⟨_, hp⟩

private theorem probe_ghost (γ : (Std.model 𝔸).env Γ) (x : 𝔸) : Probe (ghostProducer 𝔸 Γ) γ x := by
  refine ⟨x, rfl, fun w D => ?_⟩
  let δ : (Std.model 𝔸).env (N :: Γ) := (γ, x)
  let L := LTyR.arr N (returnedName 𝔸 Γ) Fx.one
  have hv := Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ h => h.elim) (toDer (temporary_type (𝔸 := 𝔸) (Γ := Γ)))
  have j := join_comm (join_emp w)
  have ht := (hv δ).1.1
  obtain ⟨hnd, hnb⟩ := (hv δ).1.2 emp rfl w w j
  have hi : (Std.model 𝔸).M.NoInvent := Machine.withGhost_noInvent Std.noInvent Heap.w1
  obtain ⟨_, _, _, hx⟩ := Machine.exists_exit hi ((temporary 𝔸 Γ).supports_den δ)
    (ht emp rfl w w j).1 hnb hnd
  obtain ⟨B, y, u, hr, _, hd⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    ((supp w ∪ supp δ) ∪ D)
  obtain ⟨q, hj, hq⟩ := ht.exits (L.supports_post δ) rfl j hr (hd.mono_right Finset.subset_union_left)
  obtain ⟨rfl, rfl⟩ := (returned γ x y q).mp hq
  obtain rfl := join_func hj j
  exact ⟨B, hr, hd.mono_right Finset.subset_union_right⟩

/-- In a context extended by a location, no proof in the full system can
certify the same producer at the fresh exit required by replacement. -/
theorem ghost_no_fresh (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (m : Mode) (ε : Fx) :
    let σ := Subst.ofRen (Ren.wk (S := Std.sig) (Γ := []) (A := .base Std.SBase.loc))
    ¬ Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
      (.reg m (.arr (.base Std.SBase.loc) (freshExit ((returnedName 𝔸 []).substS σ.lift.lift)) .one)
        ((ghostProducer 𝔸 []).wk (A := .base Std.SBase.loc)) .emp ε) := by
  intro σ h
  obtain ⟨a⟩ := Infinite.nonempty 𝔸
  let γ : (Std.model 𝔸).env [] := PUnit.unit
  let δ : (Std.model 𝔸).env [N] := (γ, a)
  have he := necessary h δ a (probe_wk (A := N) (probe_ghost γ a) a) (show emp = emp from rfl)
  obtain ⟨y, hy, hw⟩ := (freshExit_iff (A := N) δ a emp).mp he
  change emp ∈ (returnedName 𝔸 []).sat ((Std.model 𝔸).substEnv σ.lift.lift ((δ, y), a)) at hw
  rw [Model.substEnv_lift, Model.substEnv_lift] at hw
  have eq := ((returned _ y a emp).mp hw).1
  apply hy
  rw [← eq, show supp (𝔸 := 𝔸) δ = supp γ ∪ supp a from supp_cons γ (A := N) a, supp_name]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- No certificate for reapplying replacement with this very producer is possible. -/
theorem ghost_not_producer (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ Producer (returnedName 𝔸 []) (ghostProducer 𝔸 []) .emp := by
  intro h
  have hp : HeapTypicality.Exact (Assn.emp (I := Std.model 𝔸) (Γ := [])) :=
    fun _ _ h _ h' => h.trans h'.symm
  obtain ⟨ε, _, hr⟩ := producer_exit (Subst.ofRen (Ren.wk (A := N))) hp h
  apply ghost_no_fresh 𝔸 .tot ε
  rw [wk_eq_subst]
  exact hr

private noncomputable abbrev M (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  LTyR.arr N (freshExit (returnedName 𝔸 [])) Fx.one

private theorem closed_body :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.reg .tot (M 𝔸).wk (temporary 𝔸 []) .emp Fx.detNb) := by
  refine .narrowReg ok temporary_type (.arr ?_ (Fx.le_refl _))
  rintro ⟨⟨γ, a⟩, b⟩ w h
  refine (freshExit_iff (A := N) γ b w).mpr ⟨a, ?_, h⟩
  rw [Weakening.empty_support]
  exact Finset.notMem_empty _

private theorem via_new :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.reg .tot (M 𝔸) (.new (temporary 𝔸 [])) .emp (Fx.detNb.both Fx.detNb)) :=
  .new (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.detNb) ok (.conseq ok closed_body (fun _ _ h => h.1))

private theorem via_inhale :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.reg .tot (M 𝔸) (ghostProducer 𝔸 []) .emp (Fx.none.both Fx.detNb)) := by
  refine .inhaleTotal (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.detNb) ok ?_ (.conseq ok closed_body ?_)
  · obtain ⟨a⟩ := Infinite.nonempty 𝔸
    exact fun _ w => ⟨a, emp, rfl, w, join_emp w⟩
  · rintro _ w ⟨p, q, rfl, rfl, hj⟩
    exact join_func hj (join_emp _)

private theorem equivalent :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.eqReg (M 𝔸) (ghostProducer 𝔸 []) (.new (temporary 𝔸 [])) .emp) :=
  .symmReg ok (.newInhale ok (temporary 𝔸 []) (fun x => ⟨x, rfl⟩)
    (.forgetReg ok via_new) (.forgetReg ok via_inhale))

/-- The closed allocating ghost producer has a total deterministic and nonblocking
typing. No read-only invariance or replacement occurs in its certificate. -/
theorem ghost_closed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (fun c => NoInv c ∧ NoReplace c)
      (.reg .tot (.arr (.base Std.SBase.loc) (freshExit (returnedName 𝔸 [])) .one)
        (ghostProducer 𝔸 []) .emp Fx.detNb) := by
  have h := On.eqEffectReg (rules := R) ok (via_inhale (𝔸 := 𝔸)) equivalent (.forgetReg ok via_new)
  exact .subEffectReg (rules := R) ok h ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

private theorem unique_return : NoChoice (returnedName 𝔸 Γ) :=
  ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩

private theorem relay : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R
      (.lab .part (.arr N .top .one) (.lam (.app .stoup (.var .z))) (M 𝔸)) :=
    .lam (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ok
      (.conseq ok (.app ok (.stoup ok) (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial))

/-- The comparison itself can still be weakened. First replace a name generator
and transport the equation through the equivalence with the empty-heap inhale. -/
theorem ghost_equation (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    WithProducers (ghostEquation 𝔸) := by
  have h := via_new (𝔸 := 𝔸)
  have c := code_producer (c := .new (temporary 𝔸 [])) trivial (mono h (fun _ h => h.1))
  have he := forward_eq c unique_return (mono h (fun _ h => h.2))
  have l := relay (𝔸 := 𝔸)
  have hl := On.congSletReg (rules := R) ok (.reflLab ok l) equivalent
  exact step (by decide) (.transReg (of_noReplace (mono hl (fun _ h => h.2))) he)

private theorem left_subst {Δ : Ctx Std.sig}
    (σ : Subst Γ Δ) (t : RTm (Std.model 𝔸) Γ l (.lab (.arr A)))
    (r : RTm (Std.model 𝔸) Γ (.arr A) .reg) :
    (RTm.slet t r).subst σ = .slet (t.subst σ) (r.subst σ) := rfl

private theorem statement_subst {Δ : Ctx Std.sig}
    (σ : Subst Γ Δ) (P : Assn (Std.model 𝔸) Γ) (Q : Assn (Std.model 𝔸) (A :: N :: Γ))
    (r : RTm (Std.model 𝔸) (A :: Γ) l .reg) :
    (statement P Q r).subst σ = statement (P.substS σ) (Q.substS σ.lift.lift) (r.subst σ.lift) := by
  simp only [statement, RTm.subst, csubst, subst_skip, subst_ren_wk_lift]

/-- In the empty context the equation can end in the original replacement rule. -/
theorem ghost_last_noInv (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv)
      .replace (ghostEquation 𝔸) := by
  have h := ghost_closed 𝔸
  have l := relay (𝔸 := 𝔸)
  have hl := On.sletReg (rules := R) ok l (.forgetReg ok h)
  rw [← Std.star_emp (Assn.emp (I := Std.model 𝔸) (Γ := []))] at hl
  have he := Step.replace (Sg := Std.specs 𝔸) (𝓔 := HeapTypicality.effects 𝔸)
    (X := On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) R) (.app .stoup (.var .z)) h
    trivial (fun _ _ h _ h' => h.trans h'.symm) unique_return (fun x => ⟨x, rfl⟩)
    hl (statement_type (returnedName 𝔸 []))
  rw [Std.star_emp] at he
  exact step_mono (fun _ h => mono h (fun _ h => h.1)) he

/-- The closed inference with ordinary base derivations for all premises. -/
theorem ghost_last_replace (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸))
      .replace (ghostEquation 𝔸) :=
  step_mono (fun _ h => toDer h) (ghost_last_noInv 𝔸)

/-- No derivation of the weakened equation can end in replacement, even with
different hidden assertions or unrestricted derivations of its premises. -/
theorem ghost_no_last_replace (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ¬ Step (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸))
      .replace (wk (.base Std.SBase.loc) (ghostEquation 𝔸)) := by
  intro h
  generalize he : wk _ (ghostEquation 𝔸) = j at h
  cases h with
  | @replace Γ l L A P F Q c ε₀ ε ε' r hc _ _ _ _ _ _ =>
    simp only [wk, ghostEquation, wk_eq_subst, left_subst, statement_subst] at he
    injection he with hΓ hl hL ec es eP
    subst Γ
    subst l
    cases hL
    injection ec with _ _ hA _ _ hc'
    injection hA with hA
    subst A
    have hcc := eq_of_heq hc'
    subst c
    unfold statement at es
    injection es with _ _ _ hp eq
    injection eq with _ _ he
    injection he with _ _ _ hq hr'
    have ep : Assn.emp = P := Assn.ext fun γ => congrArg (fun U => U.sat (γ, PUnit.unit)) hp
    have eqQ : (returnedName 𝔸 []).substS (Subst.ofRen Ren.wk).lift.lift = Q := by
      refine Assn.ext fun ⟨⟨γ, a⟩, b⟩ => ?_
      have e := congrArg (fun U => U.sat (((γ, PUnit.unit), a), b)) hq
      simp only [Assn.ren, Assn.map] at e
      rwa [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at e
    rw [← ep, ← eqQ] at hc
    apply ghost_no_fresh 𝔸 .tot ε₀
    rw [wk_eq_subst]
    exact hc

end SSA.BaseStructure.Standard.Proofs
