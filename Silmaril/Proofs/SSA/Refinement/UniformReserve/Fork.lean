module

public import Silmaril.SSA.Refinement.UniformReserve.Fork.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLawLeft.Thms

/-!
# Eliminate an immediate fork and join with the released outer law

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {P : CAssn (thr A) Γ}
  {r : CTm (thr A) Γ ξ l .reg}

namespace Proofs

private theorem weak (d : Fixed A (.reg .part L r P Fx.none)) (a : sigD16.Ty) :
    Fixed A (.reg .part (L.wk (A := a)) r.wk P.wk Fx.none) :=
  d.wk (.inr rfl) (fun _ _ => .inl (by decide)) (fun _ _ => Ref.CLaw.substClosed ax_substClosed) a

private theorem wkEmpty {a : sigD16.Ty} :
    ((nothing (A := A) (Γ := Γ)).wk (A := a)).assn = Ref.Assn.emp :=
  fml_emp_assn 0

private theorem childTy :
    Fixed A (.reg .part (.arr .unit ((Ref.obsAny (thr A) (.unit :: Γ)).star nothing.wk.assn) Fx.one)
      (child (ξ := ξ)) ((Ref.obsA (thr A) Γ 0 ∅).star nothing.assn) Fx.one) := by
  rw [wkEmpty, fml_emp_assn, Ref.star_emp, Ref.star_emp]
  refine .conseq (.inr rfl) .part (.app (.inr rfl) .part (.stoup (.inr rfl) .part) .unit (Fx.le_refl _)) ?_
  intro γ q h
  exact ⟨h.1, by rw [h.2]; intro e; cases e⟩

variable {u v : CTm (thr A) (.base (thr A).tid :: Γ) ξ.c l .reg}

theorem forkThen_ty (d : Fixed A (.reg .part L.wk u P.wk Fx.none)) :
    Fixed A (.reg .part L (forkThen u) P Fx.none) := by
  have j : Fixed A (.reg .part L.wk (.join (.var .z) u)
      ((Ref.handle (.var .z) nothing.wk).star P.wk) Fx.none) := by
    have cont : Fixed A (.reg .part L.wk u (nothing.wk.assn.star P.wk) Fx.none) := by
      rw [wkEmpty, Ref.emp_star]
      exact d
    exact .subEffectReg (.inr rfl) .part (.join (.inr rfl) cont) (Fx.le_none _)
  have f := Ref.CDerOn.fork_plain (𝓔 := eff A) (ε := Fx.none) (.inr rfl) (.inr rfl)
    (fun _ _ => thr_precise _) childTy j
  rw [fml_emp_assn, Ref.emp_star] at f
  exact .subEffectReg (.inr rfl) .part f (Fx.le_none _)

theorem forkThen_cong {b : Bool} (d : Fixed A (.eqReg b L.wk u v P.wk)) :
    Fixed A (.eqReg b L (forkThen u) (forkThen v) P) := by
  have j : Fixed A (.eqReg b L.wk (.join (.var .z) u) (.join (.var .z) v)
      ((Ref.handle (.var .z) nothing.wk).star P.wk)) := by
    have cont : Fixed A (.eqReg b L.wk u v (nothing.wk.assn.star P.wk)) := by
      rw [wkEmpty, Ref.emp_star]
      exact d
    exact .congJoin (.inl (by decide)) cont
  have f := Ref.CDerOn.congFork_plain (𝓔 := eff A) (.inl (by decide)) (.inl (by decide))
    (fun _ _ => thr_precise _) (.reflReg (.inl (by decide)) childTy) j
  rw [fml_emp_assn, Ref.emp_star] at f
  exact f

theorem forkSkip_ty (d : Fixed A (.reg .part L r P Fx.none)) :
    Fixed A (.reg .part L (forkSkip r) P Fx.none) :=
  forkThen_ty (weak d _)

theorem forkSkip_eq (d : Fixed A (.reg .part L r P Fx.none)) :
    Fixed A (.eqReg true L (forkSkip r) r P) := by
  have k : Fixed A (.lab .part L (.lam r.wk) (.arr .unit P.wk Fx.none)) :=
    Ref.CDerOn.lam (𝓔 := eff A) (ε := Fx.none) (.inr rfl) .part (weak d .unit)
  have c : Fixed A (.reg .part (.arr .unit P.wk Fx.none) (child (ξ := ξ)) P Fx.none) :=
    .app (.inr rfl) .part (.stoup (.inr rfl) .part) .unit (Fx.le_refl _)
  have seq := Ref.CDerOn.sletReg (.inr rfl) .part k c
  have app : Fixed A (.reg .part L (.app (.lam r.wk) .unit) P Fx.none) :=
    .app (.inr rfl) .part k .unit (Fx.le_refl _)
  have law : Fixed A (.eqReg true L (forkSkip r) (.slet (.lam r.wk) child) P) :=
    .law (.inl (by decide)) (.forkJoin nothing nothing child r) (fun _ h => h) (forkSkip_ty d) seq
  have beta : Fixed A (.eqReg true L (.app (.lam r.wk) .unit) r P) := by
    have e := Ref.CTm.wk_subst₁ (A := .unit) r .unit
    have q : Fixed A (.reg .part L ((r.wk (A := .unit)).subst₁ .unit) P Fx.none) := by rwa [e]
    have eq := Ref.CDerOn.arrBeta (b := true) (.inl (by decide)) app q
    rwa [e] at eq
  exact .transReg (.inl (by decide)) law
    (.transReg (.inl (by decide)) (.stoupBetaReg (.inl (by decide)) seq app) beta)

end Proofs

end SSA.Designated.SC.Std.UniformReserve
