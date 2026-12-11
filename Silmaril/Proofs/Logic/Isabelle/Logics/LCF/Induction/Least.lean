module

public import Silmaril.Logic.Isabelle.Logics.LCF.Induction.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Induction

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.LCF Computational
open Silmaril.Logic.Institution.Examples

variable {g a b c : Ty} {k m : ℕ} {Γ : List (FOL.Formula k)} (ρ : FOL.Term k)

theorem subst_lowerTm (t : Tm g a) (σ : Fin k → FOL.Term m) :
    (lowerTm t ρ).subst σ = lowerTm t (ρ.subst σ) := by
  induction t generalizing ρ <;>
    simp only [lowerTm, act, constant, pack, sub_binary, sub_unary, sub_con, *]

/-- LCF term contexts respect provable FOL equality of their input. -/
private theorem cong (t : Tm g a) {x y : FOL.Term k} (e : Deduces Extra Γ (.eq x y)) :
    Deduces Extra Γ (.eq (lowerTm t x) (lowerTm t y)) :=
  Deduces.cong (lowerTm t (.var 0)) (lowerTm t)
    (by simp [subst_lowerTm, UFOL.Term.subst]) e

private theorem arg_pair (s : Tm g a) (t : Tm g b) :
    At Γ ρ (.eq (Tm.arg.sub (.pair s t)) t) := by
  have id := (Law.input_sub (.pair s t)).atEnv (Γ := Γ) ρ
  have p := Deduces.unary_cong (Symbol.act (.snd .input : Tm (.prod a b) b)) id
  exact Deduces.trans p ((Law.snd s t).atEnv ρ)

private theorem up_pair (u : Tm a c) (s : Tm g a) (t : Tm g b) :
    At Γ ρ (.eq (u.up.sub (.pair s t)) (u.sub s)) := by
  have id := (Law.input_sub (.pair s t)).atEnv (Γ := Γ) ρ
  have p := Deduces.unary_cong (Symbol.act (.fst .input : Tm (.prod a b) a)) id
  exact cong u (Deduces.trans p ((Law.fst s t).atEnv ρ))

private theorem up_inst (s : Tm g a) (t : Tm g b) :
    At Γ ρ (.eq (s.up.sub (.pair .input t)) s) :=
  Deduces.trans (up_pair ρ s .input t) ((Law.sub_input s).atEnv ρ)

private theorem addHyp {P Q : FOL.Formula k} (d : Deduces Extra Γ Q) : Deduces Extra (P :: Γ) Q :=
  Deduces.weaken (by simp) d

/-- Transport a conditional inequality along three object equalities. -/
private theorem transport {x x' y y' z z' : FOL.Term k}
    (ex : Deduces Extra Γ (.eq x x')) (ey : Deduces Extra Γ (.eq y y')) (ez : Deduces Extra Γ (.eq z z'))
    (h : Deduces Extra Γ (.imp (rel (Symbol.order a) x z) (rel (Symbol.order a) y z))) :
    Deduces Extra Γ (.imp (rel (Symbol.order a) x' z') (rel (Symbol.order a) y' z')) := by
  apply Deduces.impI
  have p : Deduces Extra (rel (Symbol.order a) x' z' :: Γ) (rel (Symbol.order a) x' z') :=
    Deduces.hyp (by simp)
  have q := Deduces.relation (Symbol.order a) (addHyp ex.symm) (addHyp ez.symm) p
  exact Deduces.relation (Symbol.order a) (addHyp ey) (addHyp ez) ((addHyp h).mp q)

variable (f : Tm g (.arr a a)) (z : Tm g a)

private theorem inst_bound (t : Tm g a) :
    At Γ ρ ((boundedBy f z).inst t) ↔ At Γ ρ (.imp (.less (.app f z) z) (.less t z)) := by
  have ex := up_inst (Γ := Γ) ρ (.app f z) t
  have ey := arg_pair (Γ := Γ) ρ .input t
  have ez := up_inst (Γ := Γ) ρ z t
  exact ⟨transport (a := a) ex ey ez,
    transport (a := a) (Deduces.symm ex) (Deduces.symm ey) (Deduces.symm ez)⟩

private theorem adm_bound : At Γ ρ (.adm (boundedBy f z)) := by
  have h := (Law.adm_imp (.less (Tm.app f z).up z.up) (.less .arg z.up)).atEnv (Γ := Γ) ρ
  exact Deduces.mp (Deduces.mp h ((Law.adm_not_less (Tm.app f z).up z).atEnv ρ))
    ((Law.adm_less .arg z.up).atEnv ρ)

private theorem refl_less (t : Tm g b) : At Γ ρ (.less t t) :=
  Deduces.left (Deduces.mp (Deduces.left ((Law.eq_def t t).atEnv ρ)) (Deduces.refl _))

private theorem step : At [] ρ (.imp (boundedBy f z) ((boundedBy f z).pull (.app f.up .arg))) := by
  let B := lower (boundedBy f z) ρ
  let H := lower (.less (.app f.up z.up : Tm (.prod g a) a) z.up) ρ
  let t := Tm.app f.up (.arg : Tm (.prod g a) a)
  have bound : At [H, B] ρ (.less (.app f.up z.up) z.up : Form (.prod g a)) := Deduces.hyp (by simp [H])
  have ih : At [H, B] ρ (boundedBy f z) := Deduces.hyp (by simp [B])
  have arg : At [H, B] ρ (.less .arg z.up : Form (.prod g a)) := Deduces.mp ih bound
  have grow : At [H, B] ρ (.less t (.app f.up z.up)) :=
    Deduces.mp (Deduces.mp ((Law.mono f.up f.up .arg z.up).atEnv ρ) (refl_less ρ f.up)) arg
  have done : At [H, B] ρ (.less t z.up) :=
    Deduces.mp (Deduces.mp ((Law.less_trans t (.app f.up z.up) z.up).atEnv ρ) grow) bound
  have ex := up_pair (Γ := [B]) ρ (.app f z) (.fst .input) t
  have ey := arg_pair (Γ := [B]) ρ (.fst .input) t
  have ez := up_pair (Γ := [B]) ρ z (.fst .input) t
  exact Deduces.impI (transport (a := a) (Deduces.symm ex) (Deduces.symm ey) (Deduces.symm ez)
    (Deduces.impI done))

theorem least_prefixed : At [] ρ (.imp (.less (.app f z) z) (.less (.fix f) z)) := by
  let p := boundedBy f z
  have base : At [] ρ (p.inst .uu) :=
    (inst_bound ρ f z .uu).mpr (Deduces.impI ((Law.minimal z).atEnv ρ))
  have next : At [] ρ (.all (.imp p (p.pull (.app f.up .arg)))) :=
    Deduces.allI (step (pack g a ρ.shift (.var 0)) f z)
  have ind := (Law.induct p f).atEnv (Γ := []) ρ
  exact (inst_bound ρ f z (.fix f)).mp (Deduces.mp (Deduces.mp (Deduces.mp ind (adm_bound ρ f z)) base) next)

theorem least_fixed : At [] ρ (.imp (.eq (.app f z) z) (.less (.fix f) z)) := by
  let E := lower (.eq (.app f z) z) ρ
  have eq : Deduces Extra [E] E := Deduces.hyp (by simp)
  have le := Deduces.left (Deduces.mp (Deduces.left ((Law.eq_def (.app f z) z).atEnv ρ)) eq)
  exact Deduces.impI (Deduces.mp (addHyp (least_prefixed ρ f z)) le)

theorem fix_identity : At [] ρ (.eq (.fix (.lam .arg : Tm g (.arr a a))) .uu) := by
  let f : Tm g (.arr a a) := .lam .arg
  have e : At [] ρ (.eq (.app f .uu) .uu) :=
    Deduces.trans ((Law.beta .arg (.uu : Tm g a)).atEnv ρ) (arg_pair ρ .input (.uu : Tm g a))
  have l : At [] ρ (.less (.fix f) .uu) := Deduces.mp (least_fixed ρ f .uu) e
  exact Deduces.mp (Deduces.right ((Law.eq_def (.fix f) .uu).atEnv ρ))
    (Deduces.conj l ((Law.minimal (.fix f)).atEnv ρ))

end Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Induction
