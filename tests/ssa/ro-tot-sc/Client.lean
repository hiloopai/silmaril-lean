module

import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqPoolHolesRuns.Thms
import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.ClosedBelow.Thms
import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolHolesRuns.Thms
import Silmaril.SSA.TypedHoare.Completion.Thms

/-!
Independent SC client of **Neel Krishnaswami**'s rules and his allocate, read,
free and return program `prog3`. See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.V029ee33c.SC.Client

open Designated Designated.SC
open Designated.SC.Std hiding eff
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16 numTD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev A : sigD16.Ty := .base .val
private abbrev entry := Designated.Ref.obsA T [] ⊤ ∅
private abbrev rules (_ : Bool) := Ref.CRule.NoDetA1
private abbrev value7 : CAssn T [A] := post7.ceil
private abbrev pureExit : LTyR T.parts [] (.arr A) := .arr A value7 Fx.one

local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

/-- The total rule is enabled even though the invariant distinguishes two locksets. -/
theorem boundary : rules false .roInvTot ∧ ¬ entry.LocksetFree := by
  refine ⟨by decide, ?_⟩
  exact CAssn.not_locksetFree_obsA PUnit.unit ⊤ (O' := {0}) (by decide)

private theorem number :
    Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) rules
      (.reg .tot pureExit exit7 Assn.top Fx.one) := by
  refine Ref.CDerOn.exit (fun _ h => h.1) .tot _ (Fx.le_refl _) fun γ q _ => ?_
  refine ⟨emp, ?_, rfl, rfl⟩
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

private theorem free : Ref.LTyR.LocksetFree pureExit :=
  fun _ _ _ _ h => h

private theorem empty7 {γ : T.parts.env [A]} {q : LPart ℕ (Heap ℕ) T.Fml}
    (h : q ∈ post7.sat γ) : q = emp :=
  Prod.ext (Prod.ext h.1.2 h.2.1) h.2.2

private theorem shape :
    (((pureExit.and entry).star Assn.emp).seq Fx.one) =
      .arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star post7) (Fx.both Fx.one Fx.one) := by
  rw [LTyR.star_emp]
  change LTyR.arr A (value7.and entry.wk) _ = _
  rw [obsA_wk]
  congr 1
  apply Assn.ext
  intro γ
  ext q
  constructor
  · rintro ⟨⟨w, v⟩, h⟩
    rw [empty7 v] at v
    exact ⟨q, emp, h, v, join_emp q⟩
  · rintro ⟨u, w, h, v, j⟩
    rw [empty7 v] at j
    exact ⟨⟨w, v⟩, (join_func j (join_emp u)).symm ▸ h⟩

/-- Start with a pure numeral test and carry the token using the total rule. -/
theorem returned :
    Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) rules
      (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star post7) (Fx.both Fx.one Fx.one))
        exit7 entry (Fx.both Fx.one Fx.one)) := by
  rw [← shape]
  refine .conseq (by decide) .tot
    (.roInvTot boundary.1 number ((eff ℕ).pred_one .ro) free entry .emp Fx.one) ?_
  rw [star_emp]
  exact fun _ _ h => ⟨trivial, h⟩

/-- Transfer the total contract along an equation at either flag. -/
theorem scheduled (b : Bool) :
    (model ℕ).Mt.withSched.TripleTotal
      (run (St.init (Tree.forget ((prog3 (𝔸 := ℕ)).den PUnit.unit))))
      {emp} (Machine.plus (exitPostT post7)) := by
  refine Std.CDerOn.run_tripleTotal_below_std_noUnif (fun _ h => h.2.2 rfl)
    (Std.prog3_eq b) returned ?_
  rintro h rfl
  exact ⟨rfl, rfl⟩

private abbrev σ := St.init (Tree.forget ((prog3 (𝔸 := ℕ)).den PUnit.unit))

/-- Beside every frame there really is an exit. Each exit returns seven,
including representatives with different fresh names. -/
theorem seven (g : Heap ℕ) :
    (∃ B w, (model ℕ).Mt.withSched.Exits (run σ) g B (Val.num 7) w) ∧
    ∀ B (x : Val ℕ) w, (model ℕ).Mt.withSched.Exits (run σ) g B x w → x = Val.num 7 := by
  have j : Join (emp : Heap ℕ) g g := join_comm (join_emp g)
  obtain ⟨nf, returns⟩ := (scheduled false).1 emp rfl g g j
  obtain ⟨nd, nb⟩ := (scheduled false).2 emp rfl g g j
  have all : ∀ B (x : Val ℕ) w, (model ℕ).Mt.withSched.Exits (run σ) g B x w → x = Val.num 7 := by
    intro B x w hx
    obtain ⟨_, y, _, _, eq, _, _, _, h, _, hq, _⟩ := returns B x w hx
    have num : h ∈ (isNum (.var .z) 7).sat ((PUnit.unit, y) : (model ℕ).env [A]) := hq.1
    rw [mem_isNum, Designated.SC.Std.val_var_z] at num
    obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp eq
    have perm : π • x = Val.num 7 := (congrArg Prod.fst he).trans num.1
    cases x with
    | num n => exact perm
    | name a => cases perm
  have support : Supports (↑(supp (𝔸 := ℕ) σ) : Set ℕ) (run σ) :=
    fun π hp => (smul_run π σ).trans (congrArg run (smul_eq_of_fixes_supp hp))
  obtain ⟨B, x, w, hx⟩ := Silmaril.SSA.TypedHoare.Completion.after support nf nb nd (.refl _ _)
  exact ⟨⟨B, w, (all B x w hx) ▸ hx⟩, all⟩

/-- The revised proof of contextual equality applies to a rule set allowing roInvTot. -/
theorem contextual (b : Bool) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model ℕ).Mt T.sem (regTy lty7 entry) ∅
      (regFill (prog3 (𝔸 := ℕ))) (regFill exit7) :=
  V8d3c3398.Ref.CDerOn.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16
    specs_valid (Vff77e904.SC.Std.eff_actValid ℕ) not_blocked
    (fun b _ => V933cfb5a.SC.Std.satOrderIn_totCl_std b) (fun _ h => absurd rfl h.2.2)
    (Std.prog3_eq b)

end

end SSA.V029ee33c.SC.Client
