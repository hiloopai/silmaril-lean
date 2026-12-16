module

public import Silmaril.Proofs.SSA.RecordDerivations.Unplug

/-!
If a term factors through a renaming after both contexts are extended
by the same inhabited sort, it already factors in the smaller contexts.
Ghost predicates need an equivariant preimage even when the sort has
no closed pure inhabitant.
-/

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Θ Ξ : Ctx sig}
    {ρ : Ren Γ Δ} {σ : Ren Δ Θ} {τ : Ren Ξ Θ} {A : sig.Ty}

/-- Variables pull back across the square. Pairs of environments that
agree on the small context extend to pairs agreeing on the large one. -/
private structure Pull (N : Type) [DecidableEq N] [Infinite N]
    (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (τ : Ren Ξ Θ) : Prop where
  var : ∀ {B} (x : Var Δ B) (y : Var Ξ B), σ x = τ y → ∃ a, ρ a = x
  env : ∀ d e, (model N).renEnv ρ d = (model N).renEnv ρ e →
    ∃ a b, (model N).renEnv σ a = d ∧ (model N).renEnv σ b = e ∧
      (model N).renEnv τ a = (model N).renEnv τ b

private theorem Pull.lift (h : Pull N ρ σ τ) : Pull N (ρ.lift (A := A)) σ.lift τ.lift := by
  constructor
  · intro B x y g
    cases x with
    | z => exact ⟨.z, rfl⟩
    | s x =>
      cases y with
      | z => cases g
      | s y =>
        obtain ⟨z, rfl⟩ := h.var x y (Var.s.inj g)
        exact ⟨.s z, rfl⟩
  · rintro ⟨d, x⟩ ⟨e, y⟩ g
    rw [Model.renEnv_lift, Model.renEnv_lift] at g
    obtain ⟨g₁, rfl⟩ := Prod.mk.inj g
    obtain ⟨a, b, rfl, rfl, f⟩ := h.env d e g₁
    exact ⟨(a, x), (b, x), Model.renEnv_lift .., Model.renEnv_lift ..,
      by rw [Model.renEnv_lift, Model.renEnv_lift, f]⟩

private theorem extend (x : (model N).ty A) : Pull N ρ (Ren.wk (A := A)) ρ.lift := by
  constructor
  · intro B u v e
    cases v with
    | z => cases e
    | s v => exact ⟨v, (Var.s.inj e).symm⟩
  · intro d e f
    exact ⟨(d, x), (e, x), Model.renEnv_wk .., Model.renEnv_wk ..,
      by rw [Model.renEnv_lift, Model.renEnv_lift, f]⟩

private theorem predicate (h : Pull N ρ σ τ) {P : Assn (model N) Δ} {Q : Assn (model N) Ξ}
    (e : Q.ren τ = P.ren σ) : ∃ R : Assn (model N) Γ, R.ren ρ = P := by
  let R : Assn (model N) Γ := {
    sat := fun γ => {w | ∃ d, (model N).renEnv ρ d = γ ∧ w ∈ P.sat d}
    smul_mem := fun π γ w ⟨d, g, hw⟩ =>
      ⟨π • d, by rw [Model.renEnv_smul, g], P.smul_mem π d w hw⟩ }
  refine ⟨R, Assn.ext fun d => Set.ext fun w => ⟨?_, fun hw => ⟨d, rfl, hw⟩⟩⟩
  rintro ⟨d', g, hw⟩
  obtain ⟨a, b, rfl, rfl, i⟩ := h.env d' d g
  have f z : Q.sat ((model N).renEnv τ z) = P.sat ((model N).renEnv σ z) :=
    congrArg (fun T => T.sat z) e
  rwa [← f, ← i, f]

local macro "invertRen " w:ident " with " e:ident : tactic => `(tactic|
  (cases ($w:ident) <;> simp only [Tm.ren, RTm.ren] at $e:ident <;> injection $e <;> subst_vars
   try simp only [heq_eq_eq] at *
   try subst_vars))

private theorem value {ε : Eff} (h : Pull N ρ σ τ) {v : Tm sig ε Δ A} {w : Tm sig ε Ξ A}
    (hp : ε = .pure) (e : w.ren τ = v.ren σ) : ∃ r : Tm sig ε Γ A, r.ren ρ = v := by
  induction v generalizing Γ Θ Ξ with
  | unit => exact ⟨.unit, rfl⟩
  | eop | iter => cases hp
  | var x =>
    cases hp
    invertRen w with e
    obtain ⟨z, rfl⟩ := h.var x _ (Eq.symm (by assumption))
    exact ⟨.var z, rfl⟩
  | pop _ _ ih =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    exact ⟨.pop (by assumption) a, rfl⟩
  | let_ _ _ ih ig =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    obtain ⟨b, rfl⟩ := ig h.lift (by trivial) (by assumption)
    exact ⟨.let_ a b, rfl⟩
  | pair _ _ ih ig =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    obtain ⟨b, rfl⟩ := ig h (by trivial) (by assumption)
    exact ⟨.pair a b, rfl⟩
  | letpair _ _ ih ig =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    obtain ⟨b, rfl⟩ := ig h.lift.lift (by trivial) (by assumption)
    exact ⟨.letpair a b, rfl⟩
  | inl _ ih =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    exact ⟨.inl a, rfl⟩
  | inr _ ih =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    exact ⟨.inr a, rfl⟩
  | case _ _ _ ih ig ij =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    obtain ⟨b, rfl⟩ := ig h.lift (by trivial) (by assumption)
    obtain ⟨c, rfl⟩ := ij h.lift (by trivial) (by assumption)
    exact ⟨.case a b c, rfl⟩
  | abort _ ih =>
    cases hp
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by trivial) (by assumption)
    exact ⟨.abort a, rfl⟩

variable {l : sig.LTy} {p : sig.CTy}

private theorem term (h : Pull N ρ σ τ) {v : RTm (model N) Δ l p} {w : RTm (model N) Ξ l p}
    (e : w.ren τ = v.ren σ) : Image ρ v := by
  induction v generalizing Γ Θ Ξ with
  | top => exact ⟨.top, rfl⟩
  | stoup => exact ⟨.stoup, rfl⟩
  | fst _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by assumption)
    exact ⟨.fst a, rfl⟩
  | snd _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by assumption)
    exact ⟨.snd a, rfl⟩
  | pair _ _ ih ig =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by assumption)
    obtain ⟨b, rfl⟩ := ig h (by assumption)
    exact ⟨.pair a b, rfl⟩
  | lam _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h.lift (by assumption)
    exact ⟨.lam a, rfl⟩
  | fix _ _ ih ig =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by assumption)
    obtain ⟨b, rfl⟩ := ig h (by assumption)
    exact ⟨.fix a b, rfl⟩
  | app _ _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by assumption)
    obtain ⟨b, rfl⟩ := value h rfl (by assumption)
    exact ⟨.app a b, rfl⟩
  | let_ _ _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := value h rfl (by assumption)
    obtain ⟨b, rfl⟩ := ih h.lift (by assumption)
    exact ⟨.let_ a b, rfl⟩
  | op _ _ _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := value h rfl (by assumption)
    obtain ⟨b, rfl⟩ := ih h.lift (by assumption)
    exact ⟨.op (by assumption) a b, rfl⟩
  | letpair _ _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := value h rfl (by assumption)
    obtain ⟨b, rfl⟩ := ih h.lift.lift (by assumption)
    exact ⟨.letpair a b, rfl⟩
  | case _ _ _ ih ig =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := value h rfl (by assumption)
    obtain ⟨b, rfl⟩ := ih h.lift (by assumption)
    obtain ⟨c, rfl⟩ := ig h.lift (by assumption)
    exact ⟨.case a b c, rfl⟩
  | abort _ =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := value h rfl (by assumption)
    exact ⟨.abort a, rfl⟩
  | slet _ _ ih ig =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by assumption)
    obtain ⟨b, rfl⟩ := ig h (by assumption)
    exact ⟨.slet a b, rfl⟩
  | inhale _ _ _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := predicate h.lift (by assumption)
    obtain ⟨b, rfl⟩ := ih h.lift (by assumption)
    exact ⟨.inhale (by assumption) a b, rfl⟩
  | exhale _ _ _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := predicate h.lift (by assumption)
    obtain ⟨b, rfl⟩ := ih h.lift (by assumption)
    exact ⟨.exhale (by assumption) a b, rfl⟩
  | observe _ _ _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := predicate h.lift (by assumption)
    obtain ⟨b, rfl⟩ := ih h.lift (by assumption)
    exact ⟨.observe (by assumption) a b, rfl⟩
  | new _ ih =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h.lift (by assumption)
    exact ⟨.new a, rfl⟩
  | par _ _ _ ih ig ij =>
    invertRen w with e
    obtain ⟨a, rfl⟩ := ih h (by assumption)
    obtain ⟨b, rfl⟩ := ig h (by assumption)
    obtain ⟨c, rfl⟩ := ij h.lift.lift (by assumption)
    exact ⟨.par a b c, rfl⟩

theorem unlift (x : (model N).ty A) {v : RTm (model N) Δ l p}
    (e : Image ρ.lift (v.wk (A := A))) : Image ρ v := by
  obtain ⟨w, e⟩ := e
  exact term (extend x) e

end SSA.RecordDerivations.Proofs
