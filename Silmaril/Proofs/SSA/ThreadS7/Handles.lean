module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.OuterSoundness.Thms
import Silmaril.SSA.ConcurrentSyntax.Thms
import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # Dependent handles in Neel Krishnaswami's standard heap

New Silmaril counterexamples for S7. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open OuterSoundness (whole roundTrip)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}
  {v w : Tm sig .pure Γ (.base .tid)} {r : CTm (thr 𝔸) Γ l .reg}

private theorem safe {s : CTm (thr 𝔸) Γ l .reg}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L s P ε)) : CValidReg L s P :=
  (OuterSoundness.standard (d.toMode_reg (.part μ))).1

/-- No derivation can start with a join on a missing handle, even through effect transfer. -/
theorem join_requires (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.join v r) P ε))
    {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (h : q ∈ P.sat γ) :
    q.1.2.1.val ((model 𝔸).val v γ) ≠ none := by
  have s := safe d γ q h (supp γ ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  rw [CTm.den_join] at s
  obtain ⟨Q, p, hj, _⟩ := (Machine.SafeD.unfold s).join _ _ rfl
  exact (hdl_sub ⟨p, hj⟩).trans_ne (Option.some_ne_none _)

/-- Detach also needs the handle at the start. -/
theorem detach_requires (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.detach v r) P ε))
    {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (h : q ∈ P.sat γ) :
    q.1.2.1.val ((model 𝔸).val v γ) ≠ none := by
  have s := safe d γ q h (supp γ ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  rw [CTm.den_detach] at s
  obtain ⟨Q, p, hj, _⟩ := (Machine.SafeD.unfold s).detach _ _ rfl
  exact (hdl_sub ⟨p, hj⟩).trans_ne (Option.some_ne_none _)

private theorem missing (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    ∃ q ∈ (input (𝔸 := 𝔸) v w).sat γ, q.1.2.1.val ((model 𝔸).val w γ) = none := by
  let p := hdl (Heap 𝔸) ((model 𝔸).val v γ) ((relay (𝔸 := 𝔸) w).at γ)
  let o := Obs.obs ⊤ ∅
  refine ⟨(p, o), ?_, FMap.val_single_of_ne ne _⟩
  exact ⟨(emp, o), (p, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_comm (join_emp p), join_emp o⟩

private theorem below (n : ℕ) : Below n ⊤ ∅ := ⟨WithTop.coe_lt_top n, by simp⟩

private theorem returns (X : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) X Fx.one) :=
  .conseq .tot (.app .tot (.stoup .tot) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

private theorem get_handle
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot L r ((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (handle w (BodyIn.emp.fml 0))) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (.join v r) (input v w) Fx.none) := by
  have h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L r
      (((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (relay w).assn).star .emp) ε) := by
    rwa [star_emp, relay, fml_hdl_assn]
  have g := CDer.joinTotal (v := v) (Q := relay w) (below 1) h
  rw [star_emp] at g
  exact .subEffectReg .tot g (Fx.le_none _)

/-- The first join returns the second handle. Exchanging the joins loses
typability at every grade, even if total mode is weakened to partial. -/
theorem join_join_fails (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.join v (.join w (CTm.retUnit (thr 𝔸) Γ))) (input v w) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.join w (.join v (CTm.retUnit (thr 𝔸) Γ))) (input v w) δ) := by
  constructor
  · have d := CDer.joinTotal (v := w) (Q := BodyIn.emp.fml 0) (F := .emp) (below 0)
      (returns (𝔸 := 𝔸) _)
    rw [star_emp] at d
    exact get_handle d
  · obtain ⟨_, h, e⟩ := missing γ ne
    exact fun _ _ d => join_requires d h e

/-- Moving a detach to the left of the join returning its handle fails.
This is right-to-left in the pinned `detachJoin` constructor. -/
theorem detach_join_back_fails (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.join v (.detach w (CTm.retUnit (thr 𝔸) Γ))) (input v w) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.detach w (.join v (CTm.retUnit (thr 𝔸) Γ))) (input v w) δ) := by
  constructor
  · have d := CDer.detach .tot (v := w) (Q := BodyIn.emp.fml 0) (fun _ _ h => h)
      (returns (Ref.obsA (thr 𝔸) Γ ⊤ ∅))
    rw [star_comm] at d
    exact get_handle d
  · obtain ⟨_, h, e⟩ := missing γ ne
    exact fun _ _ d => detach_requires d h e

private theorem whole_part (a : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr 𝔸) Γ)
    (γ : (model 𝔸).env Γ) :
    (cellAt 1 one_pos (le_refl 1) false a R γ, Obs.obs ⊤ ∅) ∈ (whole a R).sat γ := by
  rw [whole, star_emp]
  exact ⟨(emp, Obs.obs ⊤ ∅), (_, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_comm (join_emp _), join_emp _⟩

private theorem protected_detach (F : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.detach w (CTm.retUnit (thr 𝔸) Γ)) ((relay w).assn.star F) (Fx.nbOnly.both Fx.one)) := by
  rw [relay, fml_hdl_assn]
  exact .detach .tot (fun _ _ h => h) (returns F)

/-- A whole lock can protect a detachable handle. Neither acquisition
nor destruction can be moved after the detach. -/
theorem protected_handle (a : Tm sig .pure Γ (.base .lck)) (w : Tm sig .pure Γ (.base .tid))
    (γ : (model 𝔸).env Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.acquire a (.detach w (CTm.retUnit (thr 𝔸) Γ))) (whole a (relay w)) Fx.none) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.destroy a (.detach w (CTm.retUnit (thr 𝔸) Γ))) (whole a (relay w)) Fx.nbOnly) ∧
    ∀ μ δ s, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.detach w s) (whole a (relay w)) δ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine .subEffectReg .tot (.acquire1 .tot (ε := Fx.nbOnly.both Fx.one) (fun _ => below 1) ?_)
      (Fx.le_none _)
    rw [star_emp, star_comm (Ref.obsA ..), star_assoc]
    exact protected_detach _
  · rw [whole, star_emp, star_comm]
    refine .subEffectReg .tot (.destroy .tot (protected_detach _)) ?_
    exact ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial⟩⟩
  · intro _ _ _ d
    exact detach_requires d (whole_part a (relay w) γ) rfl

/-- The first acquisition supplies the second lock, at a strictly
lower level. Reversing the order even in partial mode loses ownership. -/
theorem acquire_acquire_fails (a b : Tm sig .pure Γ (.base .lck)) (γ : (model 𝔸).env Γ)
    (ne : (model 𝔸).val b γ ≠ (model 𝔸).val a γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.acquire a (.acquire b (CTm.retUnit (thr 𝔸) Γ))) (whole a (nestedLock b)) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.acquire b (.acquire a (CTm.retUnit (thr 𝔸) Γ))) (whole a (nestedLock b)) δ) := by
  constructor
  · refine .subEffectReg .tot (.acquire1 .tot (ε := Fx.none.both Fx.one) (fun _ => below 1) ?_)
      (Fx.le_none _)
    rw [star_emp, nestedLock, fml_lock_assn]
    have h : Below 0 ⊤ (insert 1 ∅) := ⟨WithTop.coe_lt_top 0, by simp⟩
    exact .acquire1 .tot (fun _ => h) (returns _)
  · intro μ δ d
    let q := (cellAt 1 one_pos (le_refl 1) false a (nestedLock b) γ, Obs.obs ⊤ ∅)
    have s := safe d γ q (whole_part a (nestedLock b) γ) (supp γ ∪ supp q.1)
      Finset.subset_union_left Finset.subset_union_right
    rw [CTm.den_acquire] at s
    obtain ⟨c, p, _, hj, _⟩ := (Machine.SafeD.unfold s).acquire _ _ rfl
    obtain ⟨_, h, _⟩ := cell_sub ⟨p, hj⟩
    exact Option.some_ne_none _ (h.symm.trans (FMap.val_single_of_ne ne _))

/-- Admit a whole-lock round trip where the level is new to the lockset.
In total mode it must also respect the caller's level bounds. -/
theorem acquire_release_expand {a : Tm sig .pure Γ (.base .lck)} {R : FmlIn (thr 𝔸) Γ}
    {m : WithTop ℕ} {O : Finset ℕ} {F : CAssn (thr 𝔸) Γ}
    (fresh : R.lv ∉ O) (level : μ = .tot → Below R.lv m O)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r
      (((Ref.obsA (thr 𝔸) Γ m O).star (lockA 1 one_pos (le_refl 1) a R)).star F) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.acquire a (.release a r))
      (((Ref.obsA (thr 𝔸) Γ m O).star (lockA 1 one_pos (le_refl 1) a R)).star F) Fx.none) := by
  refine .subEffectReg μ (.acquire1 μ level (.release μ (ε := ε) (fun _ _ => thr_noHeld _) ?_))
    (Fx.le_none _)
  rwa [Finset.erase_insert fresh]

/-- S7 grade classification for the S11 witness. In either mode the
expanded return admits exactly the grades promising no predicate. -/
theorem round_trip_iff (a : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr 𝔸) Γ) (γ : (model 𝔸).env Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ) (roundTrip a) (whole a R) ε) ↔
      Fx.none.le ε := by
  constructor
  · intro d
    obtain ⟨q, hq⟩ := OuterSoundness.whole_nonempty a R γ
    have h := (OuterSoundness.standard (d.toMode_reg (.part μ))).2
    apply Fx.le_iff.mpr
    intro π promise
    exact (OuterSoundness.roundTrip_no_effect a π γ _ q
      (h π promise γ q hq (supp γ ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right)).elim
  · intro h
    have d := acquire_release_expand (by simp) (fun _ => below _) (returns (whole a R))
    exact .subEffectReg μ (d.toMode_reg (fun _ => rfl)) h

/-- Inserting a lock allocation and destruction is possible when the
caller supplies the protected resource. The prefix promises only nb. -/
theorem newlock_destroy_expand {R : FmlIn (thr 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r (R.assn.star F) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.newlock R (.destroy (.var .z) r.wk))
      (R.assn.star F) (Fx.nbOnly.both ε)) := by
  have k := d.wk_reg (CLaw.substClosed ax_substClosed) (.base .lck)
  rw [wk_star, ← assn_wk] at k
  have g := CDer.destroy μ (v := .var .z) k
  have n := CDer.newlock (𝓔 := eff 𝔸) (L := L) μ (R := R) (ε := Fx.nbOnly.both ε)
    (fun _ => thr_precise _) (fun _ _ => thr_noHeld _) g
  exact .subEffectReg μ n (Fx.le_both (Fx.both_le_left ..) (Fx.le_refl _))

private theorem absent (w : Tm sig .pure Γ (.base .tid)) (γ : (model 𝔸).env Γ) :
    ¬ (Assn.emp : CAssn (thr 𝔸) Γ).Entails ((relay w).assn.star .top) := by
  rw [relay, fml_hdl_assn]
  intro h
  obtain ⟨p, f, hp, _, hj⟩ := h γ (show (emp : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) = emp from rfl)
  have j := hj.1
  rw [hp.1] at j
  have bad := hdl_sub ⟨f.1, join_comm j⟩
  cases bad

/-- Even a precise invariant can be absent. On empty input the return
is total, while no newlock with this invariant can type. -/
theorem newlock_destroy_fails (w : Tm sig .pure Γ (.base .tid)) (γ : (model 𝔸).env Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (CTm.retUnit (thr 𝔸) Γ) .emp Fx.one) ∧
    ∀ μ δ s, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.newlock (relay w) s) .emp δ) :=
  ⟨returns _, fun _ _ _ d => absent w γ (ConcurrentSyntax.newlock_requires d)⟩

/-- The unit return meets the local, total child requirement of fork-first
for any unchanged transfer formula. -/
theorem return_child (Q : FmlIn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (.arr .unit ((Ref.obsA (thr 𝔸) (.unit :: Γ) Q.lv ∅).star Q.wk.assn) Fx.one)
        (CTm.retUnit (thr 𝔸) Γ) ((Ref.obsA (thr 𝔸) Γ Q.lv ∅).star Q.assn) Fx.one) :=
  .app .tot (.stoup .tot) .unit (Fx.le_refl _)

private theorem prepend {s : CTm (thr 𝔸) Γ (.arr .unit) .reg}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) s .top Fx.one))
    (X : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.slet (.lam s.wk) (CTm.retUnit (thr 𝔸) Γ)) X Fx.one) :=
  .sletReg .tot (.lam .tot (d.wk_reg (CLaw.substClosed ax_substClosed) .unit)) (returns X)

/-- Both serial right sides of fork-join and fork-first are total.
Neither expansion with the specified transfer can start. -/
theorem fork_expansions_fail (w : Tm sig .pure Γ (.base .tid)) (γ : (model 𝔸).env Γ) :
    let c := CTm.retUnit (thr 𝔸) Γ
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.slet (.lam c.wk) c) .emp Fx.one) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.slet (.lam (CTm.wk (.slet (.lam c.wk) c))) c) .emp Fx.one) ∧
    ∀ μ δ s, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.fork (relay w) (relay w) c s) .emp δ) :=
  ⟨prepend (returns _) _, prepend (prepend (returns _) _) _,
    fun _ _ _ d => absent w γ (ConcurrentSyntax.fork_requires d)⟩

/-- Contracting a whole-lock trip can fail even with an inhabited
input and an inhabited, precise invariant. The invariant and the
frame demand the same cell. The post-acquire domain is impossible. -/
theorem acquire_release_contract_fails (a : Tm sig .pure Γ (.base .lck))
    (x : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) :
    let R := (BodyIn.pt (𝔸 := 𝔸) x (numT 0)).fml 0
    let P := ((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (lockA 1 one_pos (le_refl 1) a R)).star R.assn
    let L := LTyR.arr (I := (thr 𝔸).parts) (Γ := Γ) .unit .bot Fx.one
    (P.sat γ).Nonempty ∧ (R.assn.sat γ).Nonempty ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (roundTrip a) P Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (CTm.retUnit (thr 𝔸) Γ) P ε) := by
  intro R P L
  have Rcell : R.assn = liftA (thr 𝔸) (pt x (numT 0)) := fml_pt_assn x _ _
  let p := Heap.single ((model 𝔸).val x γ) ((model 𝔸).val (numT 0) γ)
  let z := cellAt 1 one_pos (le_refl 1) false a R γ
  let o := Obs.obs ⊤ ∅
  have hc : ((p, emp), .none) ∈ R.assn.sat γ := by
    rw [Rcell]
    exact ⟨rfl, rfl, rfl⟩
  have h : ((p, z.2), o) ∈ P.sat γ := by
    have hl := whole_part a R γ
    rw [whole, star_emp] at hl
    exact ⟨(z, o), ((p, emp), .none), hl, hc, ⟨join_comm (join_emp p), join_emp _⟩, join_emp _⟩
  refine ⟨⟨_, h⟩, ⟨_, hc⟩, ?_, fun _ _ d => ConcurrentSyntax.direct_jump d γ h⟩
  refine .subEffectReg .tot (.acquire1 .tot (ε := Fx.one) (fun _ => below 0) (.conseq _ (.bot _) ?_))
    (Fx.le_none _)
  rw [star_assoc (Ref.obsA ..), star_comm R.assn (heldA ..), ← star_assoc, star_assoc, Rcell]
  rintro δ _ ⟨_, _, _, ⟨q, f, ⟨hq, _⟩, ⟨hf, _⟩, j⟩, _⟩
  have g := j.1.1
  change q.1.1 = Heap.single _ _ at hq
  change f.1.1 = Heap.single _ _ at hf
  rw [hq, hf] at g
  exact Finset.disjoint_left.mp (Heap.join_iff.mp g).1 (mem_dom_single ..) (mem_dom_single ..)

private def Opens : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → CTm (thr 𝔸) Γ l p → Prop
  | _, _, _, .acquire _ _ => True
  | _, _, _, .slet _ r => Opens r
  | _, _, _, _ => False

private theorem opensRen {Δ : Ctx sig} {p : sig.CTy} (s : CTm (thr 𝔸) Γ l p) (ρ : Ren Γ Δ) :
    Opens s → Opens (s.ren ρ) := by
  induction s generalizing Δ <;> try exact id
  case slet ih => exact ih ρ

private def Token (μ : Mode) (o : Obs) :=
  ∃ m O, o = .obs m O ∧ (μ = .tot → 0 < m)

private theorem keep {p q z : Obs} (h : Token μ p) (j : Join p q z) : Token μ z := by
  rcases j with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · obtain ⟨_, _, e, _⟩ := h
    cases e
  · exact h

private def Openable : CJudg (thr 𝔸) (eff 𝔸) → Prop
  | .reg μ _ s P _ => Opens s → ∀ γ w, w ∈ P.sat γ → Token μ w.2
  | _ => True

private theorem openable {j : CJudg (thr 𝔸) (eff 𝔸)} (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    Openable j := by
  induction d <;> try exact trivial
  all_goals try assumption
  all_goals try exact False.elim
  case bot => exact fun _ _ _ h => h.elim
  case conseq hp ih => exact fun s γ w h => ih s γ w (hp γ h)
  case or h g => exact fun s γ w hw => hw.elim (h s γ w) (g s γ w)
  case frameReg ih =>
    rintro s γ _ ⟨p, _, hp, _, j⟩
    exact keep (ih s γ p hp) j.2
  case roInv ih =>
    rintro s γ _ ⟨p, _, hp, _, j⟩
    exact keep (ih s γ p hp.1) j.2
  case exReg ih =>
    rintro s γ w ⟨a, ha⟩
    exact ih (opensRen _ Ren.wk s) (γ, a) w ha
  case forgetReg ih =>
    intro s γ w h
    obtain ⟨m, O, e, _⟩ := ih s γ w h
    exact ⟨m, O, e, fun a => nomatch a⟩
  case acquire | acquire1 =>
    rename_i hb _ _
    rintro _ γ w ⟨_, _, ⟨p, _, hp, _, j⟩, _, k⟩
    exact keep (keep ⟨_, _, hp.2, fun h => lt_of_le_of_lt (bot_le) (hb h).1⟩ j.2) k.2

/-- A level-zero caller can return with a whole lock but cannot add
an acquisition in total mode, even if all guarantees are dropped. -/
theorem acquire_release_total_fails (a : Tm sig .pure Γ (.base .lck)) (γ : (model 𝔸).env Γ) :
    let R := BodyIn.emp.fml (𝔸 := 𝔸) (Γ := Γ) 0
    let P := ((Ref.obsA (thr 𝔸) Γ 0 ∅).star (lockA 1 one_pos (le_refl 1) a R)).star .emp
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) P Fx.one) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Γ) (roundTrip a) P Fx.none) ∧
    ∀ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) (roundTrip a) P ε) := by
  intro R P
  refine ⟨returns P, acquire_release_expand (by simp) (fun h => nomatch h) (.forgetReg (returns P)), ?_⟩
  intro ε d
  let z := cellAt 1 one_pos (le_refl 1) false a R γ
  have h : (z, Obs.obs 0 ∅) ∈ P.sat γ := by
    unfold P
    rw [star_emp]
    exact ⟨(emp, Obs.obs 0 ∅), (z, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_comm (join_emp _), join_emp _⟩
  obtain ⟨_, _, e, gt⟩ := openable d trivial γ _ h
  cases e
  exact (lt_irrefl _ (gt rfl))

/-- The fork supplies its child with a level token. In partial mode
the parent needs none to join, but the serial acquisition requires one. -/
theorem fork_join_contract_fails (a : Tm sig .pure Γ (.base .lck)) (γ : (model 𝔸).env Γ) :
    let Q := nestedLock (𝔸 := 𝔸) a
    let r := CTm.retUnit (thr 𝔸) Γ
    let L := unitExit (thr 𝔸) Γ
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (.fork Q Q (roundTrip a) (.join (.var .z) r.wk)) Q.assn Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.slet (.lam r.wk) (roundTrip a)) Q.assn ε) := by
  intro Q r L
  have eq : Q.assn = lockA 1 one_pos (le_refl 1) a (BodyIn.emp.fml 0) := fml_lock_assn _ _ _ _ _ _ _
  constructor
  · let M := LTyR.arr .unit ((obsAny (thr 𝔸) (.unit :: Γ)).star Q.wk.assn) Fx.one
    have c : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part M (roundTrip a)
        ((Ref.obsA (thr 𝔸) Γ Q.lv ∅).star Q.assn) Fx.none) := by
      have ret := CDer.forgetReg (return_child Q)
      have d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part M r
          ((Ref.obsA (thr 𝔸) Γ Q.lv ∅).star Q.assn) Fx.one) := by
        refine .narrowReg _ ret (.arr (star_mono ?_ (.refl _)) (Fx.le_refl _))
        exact fun _ _ h => ⟨h.1, fun e => by cases h.2.symm.trans e⟩
      rw [eq, ← star_emp ((Ref.obsA ..).star _)] at d ⊢
      exact acquire_release_expand (by simp) (fun h => nomatch h) d
    have k := CDer.join (v := .var .z) (Q := Q.wk) (F := .emp)
      (.forgetReg (returns (Γ := .base .tid :: Γ) (𝔸 := 𝔸) _))
    rw [← star_emp Q.assn]
    exact .subEffectReg _ (CDer.fork (𝓔 := eff 𝔸) (ε := Fx.none.both Fx.one) (fun _ => thr_precise _) c k) (Fx.le_none _)
  · intro μ ε d
    let z := cellAt 1 one_pos (le_refl 1) false a (BodyIn.emp.fml (𝔸 := 𝔸) 0) γ
    have h : (z, Obs.none) ∈ Q.assn.sat γ := by rw [eq]; exact ⟨rfl, rfl⟩
    obtain ⟨_, _, e, _⟩ := openable d trivial γ _ h
    cases e

end SSA.ThreadS7.Arguments
