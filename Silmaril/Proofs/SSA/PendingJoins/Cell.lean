module

public import Silmaril.Proofs.SSA.PendingJoins.Parallel

/-! Move the fork across a total free, or serialize the totally typed child.
Both proofs end in the same two standard heap axioms. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.PendingJoins.Arguments
open Cell

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

private def after (l : Arg Γ) : Segment N Γ := .fork empty empty (borrow l) (.join head ret)
private def last (l : Arg Γ) : Segment N Γ :=
  .slet (.lam (after l.wk)) (clear l)

variable {μ : Mode} {F : CAssn (thr N) Γ}
  {L : LTyR (thr N).parts Γ (.arr .unit)} {r s : Segment N Γ} {l : Arg Γ}

private theorem ret_ty (P : CAssn T Γ) : D (.reg μ (done P) ret P Fx.none) :=
  Std.CDer.exit (𝓔 := eff N) μ .unit (Fx.le_none _) (fun _ _ h => h)

theorem free_ty {k} {L : LTyR (T).parts Γ k} (l : Arg Γ) {u : CTm T (.unit :: Γ) k .reg}
    (d : D (.reg μ L.wk u F.wk Fx.none)) :
    D (.reg μ L (.op .free l u) ((owns l).star F) Fx.none) := by
  have t : D (.reg μ L.wk u ((liftA T (((specs N).sp SEOp.free).postAt l .unit)).star F.wk) Fx.none) := by
    rw [free_postAt, liftA_emp, Std.emp_star]
    exact d
  exact .subEffectReg _ (.op (𝓔 := eff N) (f := SEOp.free) (ε := Fx.none) μ l .unit t) (Fx.le_none _)

private theorem clear_ty (l : Arg Γ) (P : CAssn T Γ) :
    D (.reg μ (done P) (clear l) ((owns l).star P) Fx.none) := by
  apply free_ty
  exact ret_ty _

private theorem pt_weak (l : Arg Γ) (A : sig.Ty) :
    (ptAny (𝔸 := N) l).wk (A := A) = ptAny l.wk := by
  apply Assn.ext
  intro γ
  change {h | ∃ v, h = Heap.single ((model N).val l γ.1) v} =
    {h | ∃ v, h = Heap.single ((model N).val l.wk γ) v}
  rw [Model.val_wk']

private theorem borrow_ty (l : Arg Γ) (h : D (.reg .part L ret F Fx.none)) :
    D (.reg .part L (borrow l) F Fx.none) := by
  have t := free_ty (l.wk : Arg (.unit :: Γ)) ((h.wk' ax_substClosed .unit).wk' ax_substClosed .unit)
  unfold owns at t
  rw [← pt_weak] at t
  exact .subEffectReg _ (.inhale (𝓔 := eff N) (ε := Fx.none) t) (Fx.le_none _)

private theorem spawn_ty (l : Arg Γ) {a : Segment N (tid :: Γ)}
    (h : D (.reg .part L.wk a ((H head).star F.wk) Fx.none)) :
    D (.reg .part L (.fork empty empty (borrow l) a) F Fx.none) := by
  have t : D (.reg .part (.arr .unit ((obsAny T _).star empty.wk.assn) Fx.none) ret
      ((Ref.obsA T Γ 0 ∅).star empty.assn) Fx.none) :=
    Std.CDer.exit (𝓔 := eff N) .part .unit (Fx.le_none _)
      (fun _ _ ⟨w, y, m, n, j⟩ => ⟨w, y, ⟨m.1, by rw [m.2]; intro e; cases e⟩, n, j⟩)
  rw [← Std.emp_star F, ← show (empty (N := N) (Γ := Γ)).assn = .emp from fml_emp_assn 0]
  exact .subEffectReg _ (.fork (𝓔 := eff N) (ε := Fx.none) (φ := Fx.none) (εc := Fx.none)
    (fun _ => thr_precise _) (borrow_ty l t) h) (Fx.le_none _)

private theorem join_ty (v : Tm sig .pure Γ tid) :
    D (.reg .part (done .emp) (.join v ret) ((H v).star .emp) Fx.none) := by
  have t : D (.reg .part (done .emp) (ret (Γ := Γ)) (empty.assn.star .emp) Fx.none) := by
    rw [Std.star_emp, show empty.assn = .emp from fml_emp_assn 0]
    exact ret_ty _
  exact .subEffectReg _ (.join t) (Fx.le_none _)

private theorem after_ty (l : Arg Γ) : D (.reg .part (done .emp) (after l) .emp Fx.none) :=
  spawn_ty l (join_ty head)

private theorem clear_emp (l : Arg Γ) : D (.reg μ (done .emp) (clear l) (owns l) Fx.none) := by
  simpa only [Std.star_emp] using clear_ty (μ := μ) l (.emp : CAssn T Γ)

private theorem first_ty (l : Arg Γ) : D (.reg .part (done .emp) (handoff .parent l) (owns l) Fx.none) := by
  refine spawn_ty l ?_
  let R : CAssn T (tid :: Γ) := H head
  have c : D (.reg .part (done R) (clear l).wk (R.star (owns l).wk) Fx.none) := by
    rw [Std.star_comm]
    unfold owns
    rw [liftA_wk, pt_weak]
    exact clear_ty _ R
  have j := join_ty (N := N) (.var (.s .z) : Tm sig .pure (.unit :: tid :: Γ) tid)
  rw [Std.star_emp] at j
  have e : (R.wk (A := .unit)) = H (.var (.s .z)) := handle_wk .z empty
  rw [← e] at j
  exact .sletReg _ (.lam _ j) c

private theorem last_ty (l : Arg Γ) : D (.reg .part (done .emp) (last l) (owns l) Fx.none) :=
  .sletReg _ (.lam _ (after_ty l.wk)) (clear_emp (μ := .part) l)

private theorem borrow_wk {A : sig.Ty} (l : Arg Γ) : (borrow (N := N) l).wk (A := A) = borrow l.wk := by
  change CTm.inhale .unit ((ptAny l).wk.ren Ren.wk.lift) (clear (l.wk.ren Ren.wk.lift)) =
    CTm.inhale .unit (ptAny l.wk).wk (clear l.wk.wk)
  congr 1
  · apply Assn.ext
    intro γ
    rw [← pt_weak]
    change (ptAny l).sat ((model N).renEnv Ren.wk.lift γ).1 = (ptAny l).sat γ.1.1
    cases γ; rw [Model.renEnv_lift, Model.renEnv_wk]
  · simp only [Tm.wk, Tm.ren_ren]
    rfl

-- The parent prefix has a total typing from the cell alone.
private theorem past (l : Arg Γ) : D (.eqReg true (done .emp) (handoff .parent l) (last l) (owns l)) := by
  have i := CLaw.forkPast (𝓔 := eff N) (Ty := D) (Ax := ax N) (L := done .emp)
    empty empty (borrow l) (.join (.var (.s .z)) ret) (by trivial) (clear_emp (μ := .tot) l)
  rw [show empty.assn = .emp from fml_emp_assn 0, Std.emp_star, borrow_wk] at i
  exact CDer.law' i (first_ty l) (last_ty l)

private theorem unitId : D (.eqLab true (done (.emp : CAssn T Γ)) (.lam ret) .stoup (done .emp)) := by
  let j : Segment N (.unit :: Γ) := .app .stoup (.var .z)
  have t : D (.reg .part (done .emp) j .emp Fx.none) :=
    Std.CDer.exit (𝓔 := eff N) .part (.var .z) (Fx.le_none _) (fun _ _ h => h)
  let body : Segment N (.unit :: .unit :: Γ) := .app .stoup (.var .z)
  have val (v : Tm sig .pure (.unit :: Γ) .unit) : body.subst₁ v = .app .stoup v := by
    change CTm.app .stoup ((Tm.var .z).subst ((Subst.id _).cons v)) = _
    rw [Tm.subst, Tm.up_pure]
    rfl
  have e : D (.eqReg true (done .emp) ret j .emp) := by
    unfold ret j
    rw [← val .unit, ← val (.var .z)]
    refine CDer.rewrite (𝓔 := eff N) (ε := Fx.none) (ε' := Fx.none) body
      (fun _ _ => Subsingleton.elim (α := PUnit) _ _) ?_ ?_
    · rw [val]; exact ret_ty _
    · rw [val]; exact t
  have k : D (.lab .part (done .emp) (.lam j) (done .emp)) :=
    CDer.lam (𝓔 := eff N) (ε := Fx.none) (L := done .emp) _ t
  exact .transLab (.congLam Fx.none e) (.arrEta k (.stoup .part))

private theorem noTail (h : D (.reg .part (done .emp) r F Fx.none)) :
    D (.eqReg true (done .emp) (.slet (.lam ret) r) r F) := by
  have d := CDer.stoupBetaReg (b := true) (.sletReg _ (.stoup .part) h) ((stoupId r).symm ▸ h)
  rw [stoupId] at d
  exact .transReg (.congSletReg unitId (.reflReg h)) d

private theorem joined (l : Arg Γ) : D (.eqReg true (done .emp) (after l) (borrow l) .emp) := by
  have c := borrow_ty (N := N) l (ret_ty .emp)
  have e := CDer.law' (.forkJoin empty empty (borrow l) ret) (after_ty (N := N) l)
    (.sletReg .part (.lam .part (ret_ty .emp)) c)
  exact .transReg e (noTail c)

private theorem op_cong {k} {L : LTyR (T).parts Γ k} (l : Arg Γ) {u v : CTm T (.unit :: Γ) k .reg}
    (e : D (.eqReg true L.wk u v F.wk)) :
    D (.eqReg true L (.op .free l u) (.op .free l v) ((owns l).star F)) := by
  refine CDer.congOp (Sg := specs N) (𝓔 := eff N) (f := SEOp.free) l .unit ?_
  rw [free_postAt, liftA_emp, Std.emp_star]
  exact e

private theorem bind_ty (l : Arg Γ) {u : Segment N (.unit :: Γ)}
    (h : D (.reg .part (done .emp) u .emp Fx.none)) :
    D (.reg .part (done .emp) (.op .free l u) (owns l) Fx.none) := by
  rw [← Std.star_emp (owns l)]
  exact free_ty _ h

theorem then_clear {k} {L : LTyR (T).parts Γ k} (l : Arg Γ) (t : CTm T Γ k .reg)
    (h : D (.reg .part L t F Fx.none)) :
    D (.eqReg true L (.slet (.lam t.wk) (clear l))
      (.op .free l t.wk) ((owns l).star F)) := by
  let u : CTm T (.unit :: Γ) k (.lab (.arr .unit)) := (CTm.lam t.wk).wk
  have j : D (.reg .part L.wk (t.wk (A := .unit)) F.wk Fx.none) := h.wk' ax_substClosed .unit
  have m : D (.lab .part L (.lam t.wk) (done F)) := .lam _ j
  have g : D (.lab .part L.wk u (done F).wk) := m.wk' ax_substClosed .unit
  have a : D (.reg .part L.wk (.app u .unit) F.wk Fx.none) := by
    have a' := CDer.app (ε := Fx.none) .part g .unit (Fx.le_none _)
    exact a'
  have q : ((t.wk (A := .unit)).ren (Ren.wk (A := .unit)).lift).subst₁ .unit = t.wk := by
    simp only [CTm.subst₁, ← CTm.subst_ofRen, CTm.subst_subst]
    congr 1
    funext A x
    simp only [Subst.comp, Subst.ofRen, Tm.subst, Tm.up_pure]
    rfl
  have b : D (.eqReg true L.wk (.app u .unit) t.wk F.wk) :=
    q ▸ CDer.arrBeta (b := true) a (q.symm ▸ j)
  exact .transReg (.stoupBetaReg (.sletReg _ m (clear_ty l F)) (free_ty l a)) (op_cong l b)

private theorem bind_clear (l : Arg Γ) (t : Segment N Γ)
    (k : D (.reg .part (done .emp) t .emp Fx.none)) :
    D (.eqReg true (done .emp) (.slet (.lam t.wk) (clear l))
      (.op .free l t.wk) (owns l)) := by
  simpa only [Std.star_emp] using then_clear l t k

private theorem exhale_ty (l : Arg Γ) {u : Segment N (.unit :: Γ)}
    (t : D (.reg .part (done .emp) u .emp Fx.none)) :
    D (.reg .part (done .emp) (.exhale .unit (ptAny l).wk u) (owns l) Fx.none) := by
  have i : ∀ γ, (((ptAny (𝔸 := N) l).wk (A := .unit)).fam γ).Determinate := by
    intro γ
    rw [fam_ptAny_wk]
    exact ptAnyF_determinate _
  rw [← Std.star_emp (owns l)]
  exact .subEffectReg _ (.exhale (𝓔 := eff N) (ε := Fx.none) (F := .emp) .part .unit i
    (.conseq .part t (and_entails_left _ _))) (Fx.le_none _)

private theorem spaced (l : Arg Γ) :
    D (.eqReg true (done .emp) (last l) (.op .free l (borrow l).wk) (owns l)) := by
  have i : D (.eqLab true (done .emp) (.lam (after l.wk)) (.lam (borrow l).wk) (done .emp)) := by
    rw [borrow_wk]
    exact .congLam Fx.none (joined _)
  exact .transReg (.congSletReg i (.reflReg (clear_emp l))) (bind_clear l _ (borrow_ty l (ret_ty .emp)))

private theorem asHavoc (l : Arg Γ) :
    CTm.exhale .unit (ptAny l).wk (borrow (N := N) l).wk = CTm.havoc (ptAny l) (clear l) := by
  rw [borrow_wk]
  unfold borrow CTm.havoc
  rw [← pt_weak]
  rfl

-- Free, inhale, free is havoc followed by free.
private theorem restore (l : Arg Γ) :
    D (.eqReg true (done .emp) (.op .free l (borrow l).wk) (clear l) (owns l)) := by
  have u : D (.reg .part (done .emp) ((borrow l).wk (A := .unit)) .emp Fx.none) :=
    (borrow_ty l (ret_ty (.emp : CAssn T Γ))).wk' ax_substClosed .unit
  have h := exhale_ty l u
  have a := CDer.law' (b := true) (.ax (.freeExhale l (borrow l).wk)) (bind_ty l u) h
  rw [asHavoc] at h a
  have z := CDer.law' (b := true) (.ax (.havocFree l ret)) h (clear_emp (μ := .part) l)
  exact .transReg a z

private theorem release_join (l : Arg Γ) :
    D (.eqReg true (done .emp) (handoff .parent l) (clear l) (owns l)) :=
  .transReg (past l) (.transReg (spaced l) (restore l))

abbrev gift (l : Arg Γ) : FmlIn T Γ := (BodyIn.ptAny l).fml 0

-- Fork-first requires this precise obligation on entry and on return.
private theorem childTotal (l : Arg Γ) :
    D (.reg .tot (.arr .unit ((Ref.obsA T _ 0 ∅).star empty.wk.assn) Fx.none)
      (clear l) ((Ref.obsA T Γ 0 ∅).star (gift l).assn) Fx.none) := by
  rw [show (gift l).assn = owns l from fml_ptAny_assn _ _, Std.star_comm (Ref.obsA T Γ _ _),
    show (empty (N := N) (Γ := Γ)).wk.assn = .emp from fml_emp_assn 0, Std.star_emp]
  exact clear_ty (μ := .tot) l (Ref.obsA T Γ 0 ∅)

private theorem childPart (l : Arg Γ) :
    D (.reg .part (.arr .unit ((obsAny T _).star empty.wk.assn) Fx.none)
      (clear l) ((Ref.obsA T Γ 0 ∅).star (gift l).assn) Fx.none) := by
  rw [show (gift l).assn = owns l from fml_ptAny_assn _ _, Std.star_comm (Ref.obsA T Γ _ _),
    show (empty (N := N) (Γ := Γ)).wk.assn = .emp from fml_emp_assn 0, Std.star_emp]
  refine free_ty _ (Std.CDer.exit (𝓔 := eff N) .part .unit (Fx.le_none _) ?_)
  intro γ w m
  exact ⟨m.1, by rw [m.2]; intro e; cases e⟩

private theorem worker_ty (l : Arg Γ) : D (.reg .part (done .emp) (handoff .child l) (owns l) Fx.none) := by
  let R : CAssn T (tid :: Γ) := H head
  have j := join_ty (N := N) (.var (.s .z) : Tm sig .pure (.unit :: tid :: Γ) tid)
  rw [Std.star_emp] at j
  have e : (R.wk (A := .unit)) = H (.var (.s .z)) := handle_wk .z empty
  rw [← e] at j
  have d : D (.reg .part (done R) (borrow l).wk (R.star .emp) Fx.none) := by
    rw [Std.star_emp, borrow_wk]
    exact borrow_ty _ (ret_ty R)
  rw [← Std.star_emp (owns l), ← show (gift l).assn = owns l from fml_ptAny_assn l 0]
  exact .subEffectReg _ (.fork (𝓔 := eff N) (ε := Fx.none) (φ := Fx.none) (εc := Fx.none)
    (fun _ => thr_precise _) (childPart l) (.sletReg _ (.lam _ j) d)) (Fx.le_none _)

private theorem worker_join (l : Arg Γ) :
    D (.eqReg true (done .emp) (handoff .child l) (clear l) (owns l)) := by
  let s : Segment N Γ := .slet (.lam ret) (borrow l)
  have t : D (.reg .part (done .emp) (borrow l) .emp Fx.none) := borrow_ty l (ret_ty .emp)
  have d : D (.reg .part (done .emp) s .emp Fx.none) := .sletReg _ (.lam _ (ret_ty _)) t
  have k : D (.reg .part (done .emp) (.slet (.lam s.wk) (clear l)) (owns l) Fx.none) :=
    .sletReg _ (.lam _ (d.wk' ax_substClosed .unit)) (clear_emp l)
  have f := CDer.law' (.forkFirst (gift l) empty (borrow l) ret (by trivial) (childTotal l)) (worker_ty l) k
  have e := op_cong (F := .emp) (L := done .emp) l ((noTail t).wk' ax_substClosed .unit)
  rw [Std.star_emp] at e
  exact .transReg f (.transReg (bind_clear l _ d) (.transReg e (restore l)))

private theorem doneFrame (P : CAssn T Γ) : (done .emp).star P = done P := by
  change LTyR.arr .unit (Assn.emp.star P.wk) .none = _
  rw [Std.emp_star]
  rfl

theorem handoff_eq (side : Frees) (l : Arg Γ) (P : CAssn T Γ) :
    D (.eqReg true (done P) (handoff side l) (clear l) ((owns l).star P)) := by
  have e : D (.eqReg true (done .emp) (handoff side l) (clear l) (owns l)) := by
    cases side
    · exact release_join l
    · exact worker_join l
  rw [← doneFrame P]
  exact CDer.eqFrameReg e P

theorem handoff_type (side : Frees) (l : Arg Γ) (P : CAssn T Γ) :
    D (.reg .part (done P) (handoff side l) ((owns l).star P) Fx.none) := by
  have e : D (.reg .part (done .emp) (handoff side l) (owns l) Fx.none) := by
    cases side
    · exact first_ty l
    · exact worker_ty l
  rw [← doneFrame P]
  exact CDer.frameReg .part e P

end Silmaril.SSA.PendingJoins.Arguments
