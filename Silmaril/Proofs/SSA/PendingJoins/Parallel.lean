module

public import Silmaril.SSA.PendingJoins.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaInv.Thms

/-! Parallel composition via two forks, two joins and the empty exit. -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.PendingJoins.Arguments

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

abbrev tid : sig.Ty := .base .tid
abbrev H (v : Tm sig .pure Γ tid) : CAssn T Γ := handle v empty
abbrev head : Tm sig .pure (tid :: Γ) tid := .var .z
abbrev second : Tm sig .pure (tid :: tid :: Γ) tid := .var (.s .z)

variable {r s : NoExit N Γ} {P : CAssn (thr N) Γ}

theorem framed (h : FromEmpty r) (Q : CAssn T Γ) : D (.reg .part .top r Q Fx.none) := by
  have t := CDer.frameReg .part h Q
  rw [Std.emp_star] at t
  exact t

theorem weakened (h : FromEmpty r) (A : sig.Ty) : FromEmpty (r.wk (A := A)) :=
  CDer.wk' ax_substClosed h A

theorem tyJoin (v : Tm sig .pure Γ tid) (h : D (.reg .part .top r P Fx.none)) :
    D (.reg .part .top (.join v r) ((H v).star P) Fx.none) := by
  have i : (empty (N := N) (Γ := Γ)).assn.star P = P := by
    rw [show empty.assn = .emp from fml_emp_assn 0, Std.emp_star]
  exact .subEffectReg _ (.join (Q := empty) (F := P) (i.symm ▸ h)) (Fx.le_none _)

theorem tySpawn {u : NoExit N (tid :: Γ)} (h : FromEmpty r)
    (k : D (.reg .part .top u ((H head).star P.wk) Fx.none)) :
    D (.reg .part .top (spawn r u) P Fx.none) := by
  rw [← Std.emp_star P, ← show (empty (N := N)).assn = .emp from fml_emp_assn 0]
  exact .subEffectReg _ (.fork (𝓔 := eff N) (φ := Fx.none) (εc := Fx.none) (ε := Fx.none)
    (fun _ => thr_precise _) (.sletReg _ (.top _) (framed h _)) k) (Fx.le_none _)

theorem eqSpawn {u v : NoExit N (tid :: Γ)} (h : FromEmpty r)
    (e : EqualAt ((H head).star P.wk) u v) : EqualAt P (spawn r u) (spawn r v) := by
  unfold EqualAt
  rw [← Std.emp_star P, ← show (empty (N := N)).assn = .emp from fml_emp_assn 0]
  exact .congFork (φ := Fx.none) (fun _ => thr_precise _) (.reflReg (.sletReg _ (.top _) (framed h _))) e

theorem stoupId {l k} (u : CTm T Γ l k) : u.ssubst .stoup = u := by
  induction u <;> dsimp only [CTm.ssubst] <;> congr 1

theorem emptyExit (h : D (.reg .part .top r P Fx.none)) :
    EqualAt P (.slet .top r) r := by
  have k := CDer.stoup (𝓔 := eff N) (Sg := specs N) (Ax := ax N) (L := .top (Γ := Γ)) .part
  have i := CDer.topEta (b := true) k (.top .part)
  have e := CDer.stoupBetaReg (b := true) (.sletReg .part k h) ((stoupId r).symm ▸ h)
  rw [stoupId] at e
  exact .transReg (.congSletReg (.symmLab i) (.reflReg h)) e

theorem absorb (h : FromEmpty r) (k : D (.reg .part .top s P Fx.none)) :
    EqualAt P (joined r s) r := by
  have t : D (.reg .part .top (.slet (.lam s.wk) (child r)) P Fx.none) :=
    .sletReg _ (.lam _ (k.wk' ax_substClosed .unit)) (.sletReg _ (.top _) (framed h _))
  have i := CDer.law' (.forkJoin empty empty (child r) s)
    (tySpawn h (tyJoin head (k.wk' ax_substClosed tid))) t
  exact .transReg i (.transReg (.stoupBetaReg t (.sletReg _ (.top _) (framed h _))) (emptyExit (framed h _)))

private def spin : NoExit N Γ := .app (.fix .top (.snd .stoup)) .unit

private theorem spin_ty : FromEmpty (spin (N := N) (Γ := Γ)) := by
  let K : LTyR (T).parts Γ (.arr .unit) := .arr .unit .emp Fx.none
  exact .app .part (.fix (M := K) (.top _) (.snd _ (.stoup _))) .unit (Fx.le_none _)

private abbrev tail : NoExit N (tid :: tid :: Γ) := .join head (.join second spin)
private abbrev back : NoExit N (tid :: tid :: Γ) := .join second (.join head spin)
private abbrev frame : CAssn T (tid :: Γ) := (H head).star .emp
private abbrev both : CAssn T (tid :: tid :: Γ) := (H head).star frame.wk

private theorem both_eq : both (N := N) (Γ := Γ) = (H head).star ((H second).star .emp) := by
  unfold both frame H head
  rw [Std.wk_star, handle_wk]
  rfl

private theorem tyTail : D (.reg .part .top (tail (Γ := Γ)) both Fx.none) := by
  rw [both_eq]
  exact tyJoin head (tyJoin second spin_ty)

private theorem tyBack : D (.reg .part .top (back (Γ := Γ)) both Fx.none) := by
  rw [both_eq]
  rw [← Std.star_assoc, Std.star_comm (H head), Std.star_assoc]
  exact tyJoin second (tyJoin head spin_ty)

private def two (r s : NoExit N Γ) := spawn r (spawn s.wk tail)

-- Join the inner child immediately. Its empty exit absorbs the remaining join.
private theorem contract (h : FromEmpty r) (k : FromEmpty s) :
    EqualAt .emp (two r s) (parallel r s) :=
  eqSpawn h (absorb (weakened k tid) (P := frame) (tyJoin head spin_ty))

-- Swapping forks reverses the two fresh handles. Exchange the joins as well.
private theorem swapped (h : FromEmpty r) (k : FromEmpty s) :
    EqualAt .emp (two r s) (two s r) := by
  have i : EqualAt .emp (two r s) (spawn s (spawn r.wk back)) :=
    CDer.law' (.forkFork empty empty empty empty (child r) (child s) tail)
      (tySpawn h (tySpawn (weakened k tid) tyTail)) (tySpawn k (tySpawn (weakened h tid) tyBack))
  have j : EqualAt (both (Γ := Γ)) (back (N := N)) tail :=
    CDer.law' (.joinJoin second head spin) tyBack tyTail
  exact .transReg i (eqSpawn k (eqSpawn (weakened h tid) j))

theorem parallel_comm (h : FromEmpty r) (k : FromEmpty s) :
    EqualAt .emp (parallel r s) (parallel s r) :=
  .transReg (.symmReg (contract h k)) (.transReg (swapped h k) (contract k h))

theorem extend (e : EqualAt .emp r s) (Q : CAssn (thr N) Γ) : EqualAt Q r s := by
  have h := CDer.eqFrameReg e Q
  rw [Std.emp_star] at h
  exact h

variable {t : NoExit N Γ}

theorem parallel_type (h : FromEmpty r) (k : FromEmpty s) : FromEmpty (parallel r s) :=
  tySpawn h (framed (weakened k tid) _)

theorem parallel_cong_right (h : FromEmpty r) (e : EqualAt .emp s t) :
    EqualAt .emp (parallel r s) (parallel r t) := by
  have f : EqualAt .emp (s.wk (A := tid)) t.wk := CDer.wk' ax_substClosed e tid
  exact eqSpawn h (extend f _)

private theorem wk₂_swap (r : NoExit N Γ) :
    ((r.wk (A := tid)).wk (A := tid)).ren Ren.swap = r.wk.wk := by
  simp only [CTm.wk, CTm.ren_ren]
  rfl

private theorem parallel_wk (r s : NoExit N Γ) :
    (parallel r s).wk (A := tid) = parallel r.wk s.wk := by
  change spawn r.wk (s.wk.ren Ren.wk.lift) = spawn r.wk s.wk.wk
  simp only [CTm.wk, CTm.ren_ren]
  rfl

private theorem shuffle (h : FromEmpty r) (k : FromEmpty s) (m : FromEmpty t) :
    EqualAt .emp (parallel r (parallel s t)) (parallel s (parallel r t)) := by
  have law := CLaw.forkFork (𝓔 := eff N) (Ax := ax N) (Ty := D) (L := .top) (P₀ := .emp)
    empty empty empty empty (child r) (child s) t.wk.wk
  rw [wk₂_swap] at law
  change EqualAt _ (spawn r (parallel s t).wk) (spawn s (parallel r t).wk)
  rw [parallel_wk, parallel_wk]
  exact CDer.law' law (tySpawn h (framed (parallel_type (weakened k tid) (weakened m tid)) _))
    (tySpawn k (framed (parallel_type (weakened h tid) (weakened m tid)) _))

theorem parallel_assoc (h : FromEmpty r) (k : FromEmpty s) (m : FromEmpty t) :
    EqualAt .emp (parallel (parallel r s) t) (parallel r (parallel s t)) :=
  .transReg (parallel_comm (parallel_type h k) m) (.transReg (shuffle m h k)
    (parallel_cong_right h (parallel_comm m k)))

universe u
variable {A : Sort u}

/-- Any observable invariant respecting full outer equations and
distinguishing these empty-transfer programs must see one of the two joins. -/
theorem detects_join (h : FromEmpty r) (k : FromEmpty s)
    (observe : NoExit N Γ → A) (sound : ∀ a b, EqualAt P a b → observe a = observe b)
    (different : observe r ≠ observe s) :
    observe (joined r s) ≠ observe (parallel r s) ∨ observe (joined s r) ≠ observe (parallel s r) := by
  by_cases e : observe (joined r s) = observe (parallel r s)
  · refine .inr fun f => different ?_
    calc
      observe r = observe (joined r s) := (sound _ _ (absorb h (framed k P))).symm
      _ = observe (parallel r s) := e
      _ = observe (parallel s r) := sound _ _ (extend (parallel_comm h k) P)
      _ = observe (joined s r) := f.symm
      _ = observe s := sound _ _ (absorb k (framed h P))
  · exact .inl e

end Silmaril.SSA.PendingJoins.Arguments
