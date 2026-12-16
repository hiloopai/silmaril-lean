module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.ConcurrentSyntax.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaEta.Thms

/-! # Empty entry domains, total feedback and label expansion

New proofs for Neel Krishnaswami's *ssa-v2*, extending the partial
constructions in `ConcurrentSyntax`. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

open ConcurrentSyntax (dead)

private theorem toDead (K : LTyR T.parts Γ k) : SubD K (dead T Γ k) := by
  induction K with
  | arr => exact .arr (fun _ _ h => h.elim) (Fx.le_none _)
  | prod _ _ h g => exact .prod h g
  | top => exact .top

-- Quantify over renamings so the body of a measured loop is available
-- under the extra measure variable without any closure condition on Ax.
private def Inert (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    {p : S.CTy} → CTm T Γ l p → Prop
  | .reg, _ => True
  | .lab k, t => ∀ {Δ} (ρ : Ren Γ Δ) L, CDer Sg E Ax (.lab .tot L (t.ren ρ) (dead T Δ k))

private theorem inert_aux {p : S.CTy} (t : CTm T Γ l p) : Inert Sg E Ax t := by
  induction t with
  | stoup => exact fun _ L => .subLab _ (.stoup _) (toDead L)
  | fst _ ih => exact fun ρ L => .fst _ (ih ρ L)
  | snd _ ih => exact fun ρ L => .snd _ (ih ρ L)
  | pair _ _ h g => exact fun ρ L => .pair _ (h ρ L) (g ρ L)
  | top => exact fun _ _ => .top _
  | lam => exact fun _ _ => .subLab _ (.lam _ (.bot _)) (toDead _)
  | @fix Γ l k k' s t h g =>
    intro Δ ρ L
    let rel : T.parts.ty .unit → T.parts.ty .unit → Prop := fun _ _ => False
    have perm : ∀ (π : FinPerm 𝔸) m n, rel m n → rel (π • m) (π • n) := fun _ _ _ e => e
    have wf : WellFounded rel := ⟨fun x => .intro x (fun _ e => e.elim)⟩
    let M := dead T (.unit :: Δ) k'
    have body := g (ρ.comp (Ren.wk (A := .unit))) (.prod (dead T Δ k).wk (M.lower rel perm))
    rw [← CTm.ren_ren] at body
    exact .subLab _ (.fixTotal rel perm wf (h ρ L) body) (toDead _)
  | @slet Γ l k p _ _ h g =>
    cases p with
    | reg => exact trivial
    | lab => exact fun ρ L => .sletLab _ (h ρ L) (g ρ _)
  | _ => exact trivial

/-- Every threaded label admits a total typing with empty entry domains,
even when it contains feedback. No uniform bound on live inputs follows. -/
theorem dead_total (t : CTm T Γ l (.lab k)) : CDer Sg E Ax (.lab .tot L t (dead T Γ k)) := by
  have h := inert_aux (Sg := Sg) (E := E) (Ax := Ax) t (Ren.id Γ) L
  rw [← CTm.subst_ofRen] at h
  change CDer Sg E Ax (.lab .tot L (t.subst (Subst.id Γ)) _) at h
  rwa [ConcurrentSyntax.subst_id] at h

/-- The discarded branch needs no typing premise, in either mode. -/
theorem and_beta1_expand {m : S.LTy} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (s : CTm T Γ l (.lab m)) (d : CDer Sg E Ax (.lab μ L t M)) :
    CDer Sg E Ax (.lab μ L (.fst (.pair t s)) M) :=
  .fst _ (.pair _ d ((dead_total s).toMode_lab (fun _ => rfl)))

/-- Introduce an arbitrary first branch while projecting the second. -/
theorem and_beta2_expand {m : S.LTy} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (s : CTm T Γ l (.lab m)) (d : CDer Sg E Ax (.lab μ L t M)) :
    CDer Sg E Ax (.lab μ L (.snd (.pair s t)) M) :=
  .snd _ (.pair _ ((dead_total s).toMode_lab (fun _ => rfl)) d)

/-- Either endpoint of top η is typable at every refinement of top. -/
theorem top_any (t : CTm T Γ l (.lab .top)) (M : LTyR T.parts Γ .top) :
    CDer Sg E Ax (.lab μ L t M) := by
  cases M
  exact (dead_total t).toMode_lab (fun _ => rfl)

/-- Arrow contraction at an arbitrary domain, including bottom, in either mode. -/
theorem arrow_contract {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A Q φ))) :
    CDer Sg E Ax (.lab μ L t (.arr A Q φ)) := by
  rcases d.arr_eta CRule.noRoInv_of_isGen CRule.not_noRoInv
    (fun a => a.2.1 rfl) (fun a => a.2.2 rfl) with hb | h
  · refine ConcurrentSyntax.live_label ((dead_total t).toMode_lab (fun _ => rfl)) ?_
    exact ⟨fun γ a _ h => (hb (γ, a) h).elim,
      fun γ a ⟨_, h⟩ => (hb (γ, a) h).elim⟩
  · exact h.toCDer

/-- Expansion without a representing effect for the requested predicates.
The input may use read-only invariance. -/
theorem arrow_expand {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (d : CDerOn Sg E Ax CRule.NoEqEffect (.lab μ L t (.arr A Q φ))) :
    CDer Sg E Ax (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A Q φ)) := by
  have gen : ∀ c, c.isGen = true → CRule.NoEqEffect c :=
    fun c e => (CRule.noRoInv_of_isGen c e).2
  have h := CDerOn.subLab (gen _ rfl) μ d (SubD.set_none _)
  let δ := E.inhale (Γ := A :: Γ)
  have empty : Fx.none.le (E.fx δ) :=
    ⟨fun b => E.not_inhale .ro b, fun b => E.not_inhale .det b, fun b => E.not_inhale .nb b⟩
  have g := (h.arr_eta_inv gen (fun e => e.1 rfl) (fun e => e.2 rfl)
    (by simp [CRule.NoEqEffect]) (by simp [CRule.NoEqEffect]) δ empty (Fx.le_none _)).toCDer
  have eq := CDer.arrEta (b := false) (g.toMode_lab (.part μ)) (h.toCDer.toMode_lab (.part μ))
  exact .eqEffectLab μ g rfl (.effLab eq rfl rfl) (d.toCDer.toMode_lab (.part μ))

end SSA.ThreadS7.Arguments
