module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Pure
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Semantic
public import Silmaril.SSA.RestrictiveExits.Sequential.Contract

/-! Factor instruction congruence through a local label and one β-conversion. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.BaseStructure
open _root_.SSA.Conservativity.Sequential (Grades)
variable {Sg : Specs I} {B : S.Ty} {E : EffAlg I} {L : LTyR I Γ l}
  {P : Assn I Γ} {M : LTyR I Γ k}
open _root_.SSA.Conservativity.Sequential (embed_ren embed_subst embed_ssubst)

variable {f : S.EOp} {v v' : Tm S .pure Γ (S.esrc f)} {r s : Reg S (S.etrg f :: Γ) l}

theorem call_beta {A : S.Ty} (t : Reg S (A :: Γ) l) : LEqv (call t) t := by
  have eq := LEqv.arr_beta t.wk₁ (.var .z)
  rwa [LTm.wk₁_subst₁_var] at eq

theorem op_beta (v : Tm S .pure Γ (S.esrc f)) (r : Reg S (S.etrg f :: Γ) l) :
    LEqv (.op f v (call r)) (.op f v r) :=
  .op_congr f (.refl _) (call_beta r)

theorem move {u v : LTm S Γ l p} {N : Entry I Γ p} (eq : LEqv u v)
    (h : Admits Sg B L (embed I u) N) : Admits Sg B L (embed I v) N :=
  fun γ => by rw [← wp_equal eq]; exact h γ

private def emit (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) : Reg S Γ (.arr (S.etrg f)) :=
  .op f v (.app .stoup (.var .z))

private theorem routed (v : Tm S .pure Γ (S.esrc f)) (r : Reg S (S.etrg f :: Γ) l) :
    (emit f v).ssubst (.lam r) = .op f v (call r) := by
  simp only [emit, LTm.ssubst, LTm.wk, LTm.ren, call, LTm.wk₁]

private theorem emit_in {C : Assn I (S.etrg f :: Γ)}
    (h : ∀ γ, P.sat γ ⊆ action Sg B f (I.val v γ) (fun x => C.sat (γ, x))) :
    Admits Sg B (.arr _ C .none) (embed I (emit f v)) P := by
  intro γ _
  simp only [entries, emit, embed, wp, Model.val_var]
  exact h γ

variable (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
include g o a

-- For an action not using an exclusion, apply ordinary congOp to a stable β-step.
private theorem beta (ok : B = .unit ∨ FreshBeta Sg E)
    (h : Admits Sg B L (embed I (.op f v r)) P) :
    Der Sg E (.eqReg L (embed I (.op f v (call r))) (embed I (.op f v r)) P) := by
  have hr := reg_self Sg B L.wk r
  have hd := typed_reg g o a (move (.symm (call_beta r)) hr)
  have ht := typed_reg g o a hr
  have ec : Stable Sg E (.eqReg L.wk (embed I (call r)) (embed I r) (reg Sg B L.wk r)) := by
    have ee : (embed I r.wk₁).subst₁ (.var .z) = embed I r := by
      rw [RTm.subst₁, ← embed_subst, ← LTm.subst₁, LTm.wk₁_subst₁_var]
    exact ee ▸ On.arrBeta (by decide) hd (ee.symm ▸ ht)
  by_cases unguarded : B = .unit ∨ ¬ Sg.fresh f
  · refine toDer (eq_op g (fun _ => rfl) ec ?_)
    intro γ w hw
    obtain ⟨q, z, u, d, pre, post, j⟩ := op_in h γ hw
    refine ⟨q, (), u, d, pre, ?_, j⟩
    intro x hx
    rcases unguarded with rfl | nf
    · exact post x hx
    · exact post x (fun fr => (nf fr).elim)
  · push Not at unguarded
    exact (ok.resolve_left unguarded.1) unguarded.2 ⟨_, toDer (typed_reg g o a h)⟩

private theorem change_arg (eq : VEqv v v') (h : Admits Sg B L (embed I (.op f v r)) P) :
    Der Sg E (.eqReg L (embed I (.op f v r)) (embed I (.op f v' r)) P) := by
  let c : Reg S (S.esrc f :: Γ) l := .op f (.var .z) r.wk₁
  have e (x : Tm S .pure Γ (S.esrc f)) : (embed I c).subst₁ x = embed I (.op f x r) := by
    rw [RTm.subst₁, ← embed_subst]
    simp only [c, LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id, LTm.subst_id, Tm.subst, Tm.up_pure]
    rfl
  have j := move (.op_congr f eq (.refl r)) h
  rw [← e v, ← e v']
  exact .rewrite (embed I c) (fun γ _ => eq.val_eq I γ) (by rw [e]; exact toDer (typed_reg g o a h))
    (by rw [e]; exact toDer (typed_reg g o a j))

theorem op_equation (ok : B = .unit ∨ FreshBeta Sg E) (eq : VEqv v v') (rs : LEqv r s)
    (h : Admits Sg B L (embed I (.op f v r)) P)
    (body : Der Sg E (.eqReg L.wk (embed I r) (embed I s) (reg Sg B L.wk r))) :
    Der Sg E (.eqReg L (embed I (.op f v r)) (embed I (.op f v' s)) P) := by
  have j := move (.op_congr f (.refl v) rs) h
  have act := toDer (typed_reg g o a (emit_in (op_in h)))
  have expand {t : Reg S (S.etrg f :: Γ) l} (k : Admits Sg B L (embed I (.op f v t)) P) :
      Der Sg E (.eqReg L (embed I (.slet (.lam t) (emit f v))) (embed I (.op f v t)) P) := by
    have c := move (.symm (op_beta v t)) k
    have step := LEqv.slet_beta (.lam t) (emit f v)
    rw [routed] at step
    have x := toDer (typed_reg g o a (move (.symm step) c))
    have y := toDer (typed_reg g o a c)
    rw [← routed, embed_ssubst] at y
    have first := Der.stoupBetaReg x y
    rw [← embed_ssubst, routed] at first
    exact first.transReg (beta g o a ok k)
  exact (expand h).symmReg.transReg ((Der.congSletReg (.congLam body) (.reflReg act)).transReg
    ((expand j).transReg (change_arg g o a eq j)))

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
