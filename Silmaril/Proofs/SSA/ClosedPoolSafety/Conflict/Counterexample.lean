module

public import Silmaril.SSA.ClosedPoolSafety.Conflict.Defs

/-!
# A typed program with a blocked run

With the required cell already present, the optional inhale can
only choose the empty resource. The source equations commute the
two inhales and cancel both inhale/exhale pairs. Effect transfer
then gives the other order the effect of return. In that order
the optional inhale can take the cell, blocking the required one.
-/

public section

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Ref SSA.Std Conflict
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem required_avail : (required (𝔸 := 𝔸)).AvailNu := by
  intro γ w l _ hl
  exact ⟨PUnit.unit, _, rfl, _, Heap.join_single (fun h => hl (Heap.dom_subset_supp w h)) _⟩

private theorem optional_avail :
    ((optional (𝔸 := 𝔸)).ren (Ren.wk (A := .unit)).lift).Avail := by
  intro γ w
  exact ⟨Sum.inl PUnit.unit, emp, rfl, w, join_emp w⟩

private theorem detWk {Γ : Ctx sig} (P : Assn (model 𝔸) Γ)
    (hP : ∀ γ, ∃ h, P.sat γ = {h}) (γ : (model 𝔸).env Γ) :
    ((P.wk (A := .unit)).fam γ).Determinate := by
  rintro w w₁ p₁ w₂ p₂ ⟨⟩ ⟨⟩ h1 h2 hp1 hp2
  obtain ⟨h, he⟩ := hP γ
  change p₁ ∈ P.sat γ at hp1
  change p₂ ∈ P.sat γ at hp2
  rw [he, Set.mem_singleton_iff] at hp1 hp2
  subst p₁ p₂
  exact ⟨rfl, join_cancel h1 h2⟩

private noncomputable abbrev retL (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (Γ : Ctx sig) :
    LTyR (thr 𝔸).parts Γ (.arr .unit) := LTyR.arr (I := (thr 𝔸).parts) (Γ := Γ) .unit Assn.top Fx.one

private abbrev der {Γ : Ctx sig} (r : CTm (thr 𝔸) Γ (.arr .unit) .reg) (F : CAssn (thr 𝔸) Γ)
    (ε : Fx) : Prop := CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (retL 𝔸 Γ) r F ε)

private theorem exitDer {Γ : Ctx sig} (F : CAssn (thr 𝔸) Γ) :
    der (.app .stoup .unit) F Fx.one :=
  CDer.conseq .part (CDer.app .part (CDer.stoup .part) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

private theorem giveBack {Γ : Ctx sig} (P : Assn (model 𝔸) Γ)
    (hP : ∀ γ, ∃ h, P.sat γ = {h}) {F : CAssn (thr 𝔸) Γ}
    {r : CTm (thr 𝔸) (.unit :: Γ) (.arr .unit) .reg} {ε : Fx} (hr : der r F.wk ε) :
    der (.exhale .unit P.wk r) ((liftA _ P).star F) (Fx.detNb.both ε) :=
  CDer.exhale (𝓔 := eff 𝔸) .part (L := retL 𝔸 Γ) (P := P.wk) (F := F) (r := r) (ε := ε)
    .unit (detWk P hP) (CDer.conseq .part hr (fun _ _ h => h.1))

private theorem inhaleDer {Γ : Ctx sig} {B : sig.Ty} (P : Assn (model 𝔸) (B :: Γ))
    {F : CAssn (thr 𝔸) Γ} {r : CTm (thr 𝔸) (B :: Γ) (.arr .unit) .reg} {ε : Fx}
    (hr : der r ((liftA _ P).star F.wk) ε) :
    der (.inhale B P r) F (Fx.none.both ε) :=
  CDer.inhale (𝓔 := eff 𝔸) (L := retL 𝔸 Γ) (P := P) (F := F) (r := r) (ε := ε) hr

private theorem giveBoth {Γ : Ctx sig} (P Q : Assn (model 𝔸) Γ)
    (hP : ∀ γ, ∃ h, P.sat γ = {h}) (hQ : ∀ γ, ∃ h, Q.sat γ = {h}) (F : CAssn (thr 𝔸) Γ) :
    der (.exhale .unit P.wk (.exhale .unit Q.wk.wk (.app .stoup .unit)))
      ((liftA _ P).star ((liftA _ Q).star F)) (Fx.detNb.both (Fx.detNb.both Fx.one)) :=
  giveBack P hP (giveBack Q.wk (fun γ => hQ γ.1) (exitDer F.wk.wk))

private abbrev twoFx := Fx.none.both (Fx.none.both (Fx.detNb.both (Fx.detNb.both Fx.one)))

private theorem requiredDer (F : CAssn (thr 𝔸) [loc]) : der requiredFirst F twoFx := by
  apply inhaleDer required
  apply inhaleDer (optional.ren Ren.wk.lift)
  exact giveBoth (optional.ren Ren.wk.lift) required.wk (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) F.wk.wk

private theorem optionalDer (F : CAssn (thr 𝔸) [loc]) : der optionalFirst F twoFx := by
  apply inhaleDer optional
  apply inhaleDer (required.ren Ren.wk.lift)
  rw [wk_star, liftA_wk, ← SSA.Std.star_assoc, star_comm (liftA _ _), SSA.Std.star_assoc]
  exact giveBoth optional.wk (required.ren Ren.wk.lift) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) F.wk.wk

private abbrev equ {Γ : Ctx sig} (r s : CTm (thr 𝔸) Γ (.arr .unit) .reg) (F : CAssn (thr 𝔸) Γ) :
    Prop := CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (retL 𝔸 Γ) r s F)

private theorem exchange (F : CAssn (thr 𝔸) [loc]) : equ optionalFirst requiredFirst F :=
  CDer.symmReg (CDer.law (Ty := fun _ => False)
    (.inhaleInhale (P := required) (Q := optional) takeBoth) (fun _ h => h.elim)
    (requiredDer F) (optionalDer F))

private theorem cancelOptional (F : CAssn (thr 𝔸) [loc]) :
    equ requiredFirst (.inhale .unit required takeCell) F := by
  let Q : Assn (model 𝔸) [bit, .unit, loc] := optional.ren Ren.wk.lift
  let G := (liftA (thr 𝔸) required).star F.wk
  have hQ : ∀ γ, ∃ h, Q.sat γ = {h} := fun _ => ⟨_, rfl⟩
  have htake : der takeCell G (Fx.detNb.both Fx.one) := giveBack required (fun _ => ⟨_, rfl⟩) (exitDer _)
  have hi : der (.inhale bit Q takeBoth) G (Fx.none.both (Fx.detNb.both (Fx.detNb.both Fx.one))) :=
    inhaleDer Q (giveBoth Q required.wk hQ (fun _ => ⟨_, rfl⟩) F.wk.wk)
  have he : equ (.inhale bit Q takeBoth) takeCell G :=
    CDer.law (Ty := fun _ => False) (.inhaleExhale takeCell optional_avail (detWk Q hQ))
      (fun _ h => h.elim) hi htake
  exact CDer.congInhale he

private theorem freshDer {F : CAssn (thr 𝔸) []} {r : CTm (thr 𝔸) [loc] (.arr .unit) .reg}
    {ε : Fx} (hr : der r (F.wk.and Assn.fresh) ε) : der (.new r) F (Fx.detNb.both ε) :=
  CDer.new (𝓔 := eff 𝔸) .part (L := retL 𝔸 []) (P := F) (r := r) (ε := ε) hr

private theorem cancelRequired (F : CAssn (thr 𝔸) []) :
    equ (.new (.inhale .unit required takeCell)) (.app .stoup .unit) F := by
  have hreq : ∀ γ, ∃ h, (required (𝔸 := 𝔸)).sat γ = {h} := fun _ => ⟨_, rfl⟩
  have hi : der (.new (.inhale .unit required takeCell)) F
      (Fx.detNb.both (Fx.none.both (Fx.detNb.both Fx.one))) :=
    freshDer (inhaleDer required (giveBack required hreq (exitDer _)))
  exact CDer.law (Ty := fun _ => False)
    (.newInhaleExhale (.app .stoup .unit) required_avail (detWk required hreq))
    (fun _ h => h.elim) hi (exitDer F)

private theorem conflict_der (F : CAssn (thr 𝔸) []) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (.arr .unit .top Fx.one) program F Fx.one) := by
  have he : equ program (.app .stoup .unit) F :=
    CDer.transReg (CDer.congNew (CDer.transReg (exchange _) (cancelOptional _))) (cancelRequired F)
  exact CDer.eqEffectReg .part (freshDer (optionalDer _)) he (exitDer F)

theorem conflict_typed :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (.arr .unit ((Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star .top) Fx.one)
        program ((Ref.obsA (thr 𝔸) [] ⊤ ∅).star .emp) Fx.one) := by
  have hd := CDer.frameReg .part (conflict_der (Assn.emp : CAssn (thr 𝔸) [])) (Ref.obsA (thr 𝔸) [] ⊤ ∅)
  rw [star_comm, star_comm (Ref.obsA (thr 𝔸) [] ⊤ ∅)]
  exact hd

open Machine
open scoped Pointwise

private noncomputable abbrev fam (l : 𝔸) : Fam 𝔸 (PUnit ⊕ PUnit) (Heap 𝔸) :=
  optional.fam (PUnit.unit, l)

private theorem boundEmpty (l : 𝔸) :
    supp (𝔸 := 𝔸) ((Sum.inr PUnit.unit : PUnit ⊕ PUnit), Heap.single l (Val.num 0)) \ supp (fam l) = ∅ := by
  have h : Supports (↑(supp (𝔸 := 𝔸) (fam l)) : Set 𝔸) (Heap.single l (Val.num 0)) := by
    intro π hπ
    have hf := (fam l).funSupports π hπ (Sum.inr PUnit.unit)
    change π • ({Heap.single l (Val.num 0)} : Set (Heap 𝔸)) = {Heap.single l (Val.num 0)} at hf
    rw [Set.smul_set_singleton] at hf
    exact Set.singleton_eq_singleton_iff.1 hf
  rw [Finset.sdiff_eq_empty_iff_subset, supp_prod, supp_choice, Finset.empty_union]
  exact supp_subset h

private theorem optionalStep (l : 𝔸) {w : Heap 𝔸} (hl : l ∉ w.dom) :
    (model 𝔸).M.ActStep ⟨.inr (.inhale bit), fam l⟩ w ∅ (Sum.inr PUnit.unit) (w.set l (Val.num 0)) := by
  have hm : Res.mk ∅ ((Sum.inr PUnit.unit : PUnit ⊕ PUnit), w.set l (Val.num 0)) ∈ inhaleSet (fam l) w :=
    ⟨Sum.inr PUnit.unit, Heap.single l (Val.num 0), _, rfl, Heap.join_single hl _,
      by rw [boundEmpty]; exact Finset.disjoint_empty_left _, by rw [boundEmpty]⟩
  exact ⟨_, rfl, hm, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

private noncomputable abbrev need (l : 𝔸) : Fam 𝔸 PUnit (Heap 𝔸) :=
  ((required (𝔸 := 𝔸)).ren (Ren.wk (A := bit)).lift).fam ((PUnit.unit, l), Sum.inr PUnit.unit)

private theorem requiredBlocked (l : 𝔸) {w : Heap 𝔸} (hl : l ∈ w.dom) :
    (model 𝔸).M.step ⟨.inr (.inhale .unit), need l⟩ w = some ∅ := by
  change some (inhaleSet (need l) w) = some ∅
  congr 1
  refine Set.eq_empty_of_subset_empty ?_
  rintro _ ⟨_, p, _, hp, hj, _⟩
  change p = Heap.single l (Val.num 0) at hp
  subst p
  exact Finset.disjoint_left.1 (Heap.join_iff.1 hj).1 hl (Finset.mem_singleton_self _)

private theorem eraseOp (a : (model 𝔸).sig.Act)
    (k : (model 𝔸).sig.R a → (thr 𝔸).Tr PUnit) :
    Tree.forget (Tree.bind (Tree.thrF (Tree.op a)) k) =
      Tree.node (⟨.inl a.kind, a.arg⟩ : (thrSig 𝔸 (model 𝔸).sig).Act) fun b => Tree.forget (k b) := by
  rw [Tree.forget_bind, Tree.forget_thrF, Tree.op, Tree.thr_node, Tree.bind_node]
  congr 1
  apply funext
  intro (b : (model 𝔸).sig.R a)
  rw [Tree.thr_ret, Tree.ret_bind]

private theorem newStep (l : 𝔸) (w : Heap 𝔸) (hl : l ∉ supp (𝔸 := 𝔸) w) :
    (model 𝔸).M.ActStep ⟨.inr .new, PUnit.unit⟩ w {l} l w := by
  have hs : {l} ⊆ supp (𝔸 := 𝔸) (l, w) := by
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  exact ⟨newSet w, rfl, ⟨l, hl, rfl⟩, hs, Finset.disjoint_singleton_left.2 hl⟩

theorem conflict_two_steps (w : Heap 𝔸) :
    ∃ (l : 𝔸) (σ₁ σ₂ : St 𝔸 (model 𝔸).sig PUnit),
      (model 𝔸).M.PoolStep (closedPool (Conflict.program (𝔸 := 𝔸))) w {l} σ₁ w ∧
      (model 𝔸).M.PoolStep σ₁ w ∅ σ₂ (w.set l (Val.num 0)) ∧
      (model 𝔸).M.PoolStuck σ₂ (w.set l (Val.num 0)) := by
  let σ := closedPool (program (𝔸 := 𝔸))
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) σ ∪ supp (𝔸 := 𝔸) w)
  obtain ⟨hσ, hw⟩ := not_or.mp (mt Finset.mem_union.2 hl)
  let γ : (model 𝔸).env [loc] := (PUnit.unit, l)
  let c := optionalFirst (𝔸 := 𝔸)
  let d : CTm (thr 𝔸) [bit, loc] (.arr .unit) .reg :=
    .inhale .unit (required.ren Ren.wk.lift) (takeBoth.ren Ren.swap)
  let t := Tree.forget (c.den γ)
  let u := Tree.forget (d.den (γ, Sum.inr PUnit.unit))
  let σ₁ := σ.setTree Thr.main t
  let σ₂ := σ₁.setTree Thr.main u
  have h₁ : (model 𝔸).M.PoolStep σ w {l} σ₁ w := by
    have ht := St.tree_init_main ⟨_, Tree.forget_supports ((program (𝔸 := 𝔸)).supports_den PUnit.unit)⟩
    have he := eraseOp (𝔸 := 𝔸) ⟨.inr .new, PUnit.unit⟩ (fun a => c.den (PUnit.unit, a))
    exact PoolStep.base (M := (model 𝔸).M) (ht.trans (congrArg some he))
      (newStep l w hw) (Finset.disjoint_singleton_left.2 hσ)
  have h₂ : (model 𝔸).M.PoolStep σ₁ w ∅ σ₂ (w.set l (Val.num 0)) := by
    have ht := St.tree_setTree_self (St.main_mem_threads σ) ⟨_, Tree.forget_supports (c.supports_den γ)⟩
    have he := eraseOp (𝔸 := 𝔸) ⟨.inr (.inhale bit), fam l⟩ (fun b => d.den (γ, b))
    exact PoolStep.base (M := (model 𝔸).M) (ht.trans (congrArg some he))
      (optionalStep l (fun h => hw (Heap.dom_subset_supp w h))) (Finset.disjoint_empty_left _)
  refine ⟨l, σ₁, σ₂, h₁, h₂, .inr ?_⟩
  have ht := St.tree_setTree_self (St.main_mem_threads σ₁)
    ⟨_, Tree.forget_supports (d.supports_den (γ, Sum.inr PUnit.unit))⟩
  have he := eraseOp (𝔸 := 𝔸) ⟨.inr (.inhale .unit), need l⟩
    (fun b => ((takeBoth (𝔸 := 𝔸)).ren Ren.swap).den ((γ, Sum.inr PUnit.unit), b))
  exact ⟨Thr.main, _, _, _, ht.trans (congrArg some he), requiredBlocked l (by simp)⟩

theorem conflict_blocked (w : Heap 𝔸) :
    (model 𝔸).M.PoolDeadlocks (closedPool (program (𝔸 := 𝔸))) w := by
  obtain ⟨_, _, σ₂, h₁, h₂, hbad⟩ := conflict_two_steps w
  exact ⟨σ₂, _, .step h₁ (.step h₂ (.refl _ _)), hbad⟩

theorem conflict_initial :
    (((emp, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      ((Ref.obsA (thr 𝔸) [] ⊤ ∅).star .emp).sat PUnit.unit :=
  ⟨_, emp, ⟨rfl, rfl⟩, rfl, join_emp _⟩

theorem no_allRuns_equality (E : EqSem (thr 𝔸)) :
    ¬ (E.Sat (allRuns equivariant noInvent Heap.w1 localAct) (eff 𝔸) (ax 𝔸) false ∧
      E.KeepsEff (allRuns equivariant noInvent Heap.w1 localAct)) := by
  rintro ⟨hs, hk⟩
  exact (typed_nonblocking_of_eq equivariant noInvent Heap.w1 w2 localAct specs_valid E hs hk
    conflict_typed trivial conflict_initial (join_emp emp)).2 (conflict_blocked emp)

end SSA.ClosedPoolSafety.Proofs
