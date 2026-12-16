module

public import Silmaril.SSA.BasePreservation.Invariant.Defs

/-! The inserted call restores the heap during the inner round trip (S7). -/

public section
noncomputable section

namespace SSA.BasePreservation.Invariant.Proofs

open Nom Ref SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private abbrev anyExit : LTyR (model N) Γ finish := .arr .unit .top .one
private abbrev done : RTm (model N) Γ finish .reg := .app .stoup .unit
private abbrev drop (P : Assn (model N) Γ) : RTm (model N) Γ finish .reg :=
  .exhale .unit P.wk done
private abbrev see (P : Assn (model N) Γ) : RTm (model N) Γ finish .reg :=
  .observe .unit .top (drop P.wk)

theorem cell_at (γ : (model N).env Γ) (x : N) (w : Heap N) :
    w ∈ (cell N).sat (γ, x) ↔ w = Heap.single x (.num 0) := by
  simp only [cell, pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var]

private theorem available : (cell N (Γ := Γ)).Avail := by
  intro γ w
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset w.dom
  exact ⟨a, _, (cell_at γ a _).mpr rfl, _, Heap.join_single ha _⟩

theorem unique : HeapTypicality.Exact (cell N (Γ := Γ)) := by
  rintro ⟨γ, x⟩ w h u g
  exact ((cell_at γ x w).mp h).trans ((cell_at γ x u).mp g).symm

private theorem determinate {P : Assn (model N) Γ} (h : HeapTypicality.Exact P) :
    ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate := by
  intro γ w p u q v x y hj hk hu hv
  have e : u = v := h γ hu hv
  cases e
  exact ⟨rfl, join_cancel hj hk⟩

private theorem functional (γ : (model N).env Γ) :
    ((Assn.top (I := model N) (Γ := .unit :: Γ)).fam γ).Functional :=
  fun _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem stop (Q : Assn (model N) Γ) :
    Der (specs N) (HeapTypicality.effects N) (.reg .tot anyExit done Q Fx.one) :=
  .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)

theorem drop_type {P : Assn (model N) Γ} (h : HeapTypicality.Exact P) :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr .unit .top .one) (.exhale .unit P.wk (.app .stoup .unit)) (P.star .top) (Fx.detNb.both Fx.one)) := by
  exact .exhale (𝓔 := HeapTypicality.effects N) (L := anyExit) (F := .top) (ε := Fx.one) .unit (determinate h) (stop _)

private theorem see_type {P : Assn (model N) Γ} (h : HeapTypicality.Exact P) :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot anyExit (see P) P (Fx.one.both (Fx.detNb.both Fx.one))) := by
  refine .conseq (.observe (𝓔 := HeapTypicality.effects N) (L := anyExit) (F := P) (ε := Fx.detNb.both Fx.one) .unit functional ?_)
    (fun _ w hw => ⟨emp, w, trivial, hw, join_comm (join_emp w)⟩)
  refine .conseq (drop_type (P := P.wk) (fun γ => h γ.1)) ?_
  rintro _ _ ⟨⟨p, q, _, hq, hj⟩, _⟩
  exact ⟨q, p, hq, trivial, join_comm hj⟩

private theorem see_drop {P : Assn (model N) Γ} (h : HeapTypicality.Exact P) :
    Der (specs N) (HeapTypicality.effects N) (.eqReg anyExit (see P) (drop P) P) := by
  have hd := Der.conseq (P' := P) (drop_type h) (fun _ w hw => ⟨w, emp, hw, trivial, join_emp w⟩)
  have he : (drop (P.wk (A := .unit))).subst₁ .unit = drop P := by
    simp only [drop, done, RTm.subst₁, RTm.subst, Tm.subst]
    congr 1
    refine Assn.ext fun ⟨γ, a⟩ => ?_
    simp only [Assn.substS, Assn.map]
    rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id]
    rfl
  change Der (specs N) (HeapTypicality.effects N) (.reg .tot anyExit (drop P) P _) at hd
  rw [← he] at hd ⊢
  exact .observeLaw .unit _ functional (fun _ w _ => ⟨w, emp, trivial, trivial, join_emp w⟩)
    (.forgetReg (see_type h)) (.forgetReg hd)

theorem dispose_wk {A : sig.Ty} :
    (dispose N (Γ := Γ)).wk (A := A) = dispose N := by
  simp only [dispose, RTm.wk, RTm.ren, Tm.ren]
  congr 3
  refine Assn.ext fun ⟨⟨⟨γ, a⟩, b⟩, c⟩ => ?_
  simp only [Assn.ren, Assn.map]
  ext w
  exact (cell_at _ a w).trans (cell_at γ a w).symm

private theorem see_subst :
    (see (cell N (Γ := loc :: Γ))).subst₁ (.var .z) = see (cell N) := by
  simp only [see, drop, done, RTm.subst₁, RTm.subst, Tm.subst]
  congr 2
  refine Assn.ext fun ⟨⟨⟨γ, a⟩, b⟩, c⟩ => ?_
  simp only [Assn.substS, Assn.map]
  rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_cons]
  simp only [Model.val, Model.var]
  ext w
  exact (cell_at _ a w).trans (cell_at γ a w).symm

private abbrev call : RTm (model N) (loc :: Γ) finish .reg :=
  .app (dispose N) (.var .z)

private abbrev trip : RTm (model N) Γ finish .reg :=
  .inhale loc (cell N) call

private theorem call_type :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot anyExit call (cell N (Γ := Γ)) Fx.detNb) := by
  have d := see_type (unique (N := N) (Γ := loc :: Γ))
  have t := Der.lam (𝓔 := HeapTypicality.effects N) (L := anyExit (Γ := loc :: Γ))
    (A := loc) (ε := Fx.one.both (Fx.detNb.both Fx.one)) d
  refine .conseq (.app (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb) t (.var .z)
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩) ?_
  rintro ⟨γ, a⟩ w hw
  change w ∈ (cell N (Γ := loc :: Γ)).sat ((γ, a), (model N).val (Γ := loc :: Γ) (.var .z) (γ, a))
  simp only [Model.val, Model.var]
  exact (cell_at _ a w).mpr ((cell_at γ a w).mp hw)

private theorem call_drop :
    Der (specs N) (HeapTypicality.effects N)
      (.eqReg anyExit call (drop (cell N)) (cell N (Γ := Γ))) := by
  have hd := see_type (unique (N := N) (Γ := Γ))
  rw [← see_subst] at hd
  have he := Der.arrBeta (r := see (cell N (Γ := loc :: Γ))) (v := .var .z)
    (.forgetReg call_type) (.forgetReg hd)
  rw [see_subst] at he
  exact .transReg he (see_drop unique)

/-- Cancel the inserted call against the inhale at the permissive exit. -/
private theorem cancel :
    Der (specs N) (HeapTypicality.effects N) (.reg .tot (anyExit (Γ := Γ)) trip .emp Fx.one) := by
  have enter := call_type (N := N) (Γ := Γ)
  have eq := call_drop (N := N) (Γ := Γ)
  have h : ((cell N (Γ := Γ)).star .emp).Entails (cell N) := by
    rw [Std.star_emp]
    exact fun _ _ hw => hw
  have e := Der.congInhale (L := anyExit) (F := .emp) (.conseqEq eq h)
  have d := Der.inhaleTotal (𝓔 := HeapTypicality.effects N) (L := anyExit) (F := .emp)
    (ε := Fx.detNb) available (.conseq enter h)
  have hd := Der.forgetReg (drop_type (unique (N := N) (Γ := Γ)))
  have out := Der.forgetReg (stop (Assn.emp (I := model N) (Γ := Γ)))
  have q := Der.inhale (𝓔 := HeapTypicality.effects N) (L := anyExit) (F := .emp)
    (ε := Fx.detNb.both Fx.one) (P := cell N (Γ := Γ))
    (.conseq hd (fun _ _ ⟨p, f, hp, _, hj⟩ => ⟨p, f, hp, trivial, hj⟩))
  have he := Der.inhaleExhale done available (determinate unique) q out
  exact .eqEffectReg d (.transReg e he) out

private theorem exact_trip :
    Der (specs N) (HeapTypicality.effects N) (.reg .tot (emptyExit N (Γ := Γ)) trip .emp Fx.one) := by
  have h := Der.roInv (cancel (N := N) (Γ := Γ)) trivial .emp .emp Fx.one
  refine .subEffectReg (.narrowReg (.conseq h (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩))
    (.arr ?_ (Fx.one_le _))) ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  rintro _ w ⟨p, q, ⟨_, rfl⟩, rfl, hj⟩
  exact join_func hj (join_emp _)

theorem substituted :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (emptyExit N) ((receiver N (Γ := Γ)).ssubst (dispose N)) (cell N) Fx.detNb) := by
  simp only [receiver, RTm.ssubst, dispose_wk]
  have d := Der.exhale (𝓔 := HeapTypicality.effects N) (L := emptyExit N) (F := .emp) (ε := Fx.one)
    .unit (determinate (unique (N := N) (Γ := Γ))) (.conseq exact_trip (fun _ _ hw => hw.1))
  exact .subEffectReg (.conseq d (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩))
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩

theorem substituted_label :
    Der (specs N) (HeapTypicality.effects N)
      (.lab .tot (emptyExit N) ((entry N (Γ := Γ)).ssubst (dispose N)) (.arr loc (cell N) Fx.detNb)) := by
  simp only [entry, RTm.ssubst, dispose_wk]
  exact .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb) substituted

theorem receiver_type :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr loc (cell N) .one) (receiver N (Γ := Γ)) (cell N) .none) := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both Fx.one)) ?_
    ⟨False.elim, False.elim, False.elim⟩
  refine .conseq (.exhale (𝓔 := HeapTypicality.effects N) (F := .emp) (ε := Fx.none.both Fx.one)
    .unit (determinate unique) ?_) (fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩)
  refine .inhaleTotal (𝓔 := HeapTypicality.effects N) (ε := Fx.one) available ?_
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  rintro ⟨⟨γ, b⟩, a⟩ w ⟨p, q, hp, ⟨rfl, _⟩, hj⟩
  rw [join_func hj (join_emp p)]
  change p ∈ (cell N (Γ := loc :: Γ)).sat (γ,
    (model N).val (Γ := loc :: .unit :: loc :: Γ) (.var .z) ((γ, b), a))
  simp only [Model.val, Model.var]
  exact (cell_at γ a p).mpr ((cell_at (Γ := .unit :: loc :: Γ) (γ, b) a p).mp hp)

end SSA.BasePreservation.Invariant.Proofs
