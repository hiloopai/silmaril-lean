module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ChildStops.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ChildStops.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

namespace CTm

/-- A thread node that is not a `fork`, then its continuation. -/
private theorem stops_thr {X : Type} (k : ThrKind.{0}) (hk : k ≠ .fork)
    (v : ThrKind.ArgF 𝔸 T.Fml k) {κ : ThrKind.Ret 𝔸 k → T.Tr X}
    (hκ : ∀ b, Tree.ChildStops (κ b)) :
    Tree.ChildStops (Tree.bind (Tree.thrOp (S := I.sig) k v) κ) := by
  rw [Tree.thrOp_bind]
  exact Tree.childStops_node (fun e => hk (Sum.inr.inj e)) hκ

theorem proof_den_stops : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ ξ l P) →
    (γ : I.env Γ) → CSemStops T l P (t.den γ)
  | _, _, _, _, .stoup, _ => fun e => Tree.childStops_ret e
  | _, _, _, _, .fst t, γ => fun e => proof_den_stops t γ (.inl e)
  | _, _, _, _, .snd t, γ => fun e => proof_den_stops t γ (.inr e)
  | _, _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => proof_den_stops t γ e
      | .inr e => proof_den_stops s γ e
  | _, _, _, _, .top, _ => fun e => e.elim
  | _, _, _, _, .lam r, γ => fun a => proof_den_stops r (γ, a)
  | _, _, _, _, .fix s t, γ => fun e => by
      simp only [den]
      exact (Tree.childStops_dagger (fun x => proof_den_stops t γ x) e).bind (proof_den_stops s γ)
  | _, _, _, _, .app t v, γ => by
      simp only [den]
      exact proof_den_stops t γ _
  | _, _, _, _, .let_ v r, γ => by
      simp only [den]
      exact proof_den_stops r (γ, I.val v.lg γ)
  | _, _, _, _, .op f v r, γ => by
      simp only [den]
      exact (Tree.childStops_thrF _).bind fun a => proof_den_stops r (γ, a)
  | _, _, _, _, .letpair v r, γ => by
      simp only [den]
      exact proof_den_stops r ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2)
  | _, _, _, _, .case v r₁ r₂, γ => by
      simp only [den]
      cases h : I.val v.lg γ with
      | inl a => exact proof_den_stops r₁ (γ, a)
      | inr b => exact proof_den_stops r₂ (γ, b)
  | _, _, _, _, .abort v, γ => (I.val v.lg γ).elim
  | _, _, _, .lab _, .slet t u, γ => fun e => by
      simp only [den]
      exact (proof_den_stops u γ e).bind (proof_den_stops t γ)
  | _, _, _, .reg, .slet t u, γ => by
      simp only [den]
      have h : Tree.ChildStops (den u γ) := proof_den_stops u γ
      exact h.bind (proof_den_stops t γ)
  | _, _, _, _, .observe A P r, γ => by
      simp only [den]
      exact (Tree.childStops_thrF _).bind fun a => proof_den_stops r (γ, a)
  | _, _, _, _, .fork P Q c r, γ => by
      simp only [den]
      exact (congrArg Tree.ChildStops (Tree.thrOp_bind (S := I.sig) .fork (P.at γ, Q.at γ) _)).mpr
        (Tree.childStops_fork (fun a => proof_den_stops r (γ, T.tidN.of a))
          (Tree.noRet_bind _ fun _ => Tree.noRet_stopTD16))
  | _, _, _, _, .join v r, γ => by
      simp only [den]
      exact stops_thr .join (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, _, .detach v r, γ => by
      simp only [den]
      exact stops_thr .detach (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, _, .newlock R r, γ => by
      simp only [den]
      exact stops_thr .newlock (by simp) _ fun ℓ => proof_den_stops r (γ, T.lckN.of ℓ)
  | _, _, _, _, .acquire v r, γ => by
      simp only [den]
      exact stops_thr .acquire (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, _, .release v r, γ => by
      simp only [den]
      exact stops_thr .release (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, _, .destroy v r, γ => by
      simp only [den]
      exact stops_thr .destroy (by simp) _ fun _ => proof_den_stops r γ

end CTm

end Ref

end SSA.Designated
