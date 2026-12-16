module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.ChildStops.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ChildStops.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTmD16

/-- A thread node that is not a `fork`, then its continuation. -/
private theorem stops_thr {X : Type} (k : ThrKind.{0}) (hk : k ≠ .fork)
    (v : ThrKind.ArgF 𝔸 T.Fml k) {κ : ThrKind.Ret 𝔸 k → T.Tr X}
    (hκ : ∀ b, Tree.ChildStops (κ b)) :
    Tree.ChildStops (Tree.bind (Tree.thrOp (S := I.sig) k v) κ) := by
  rw [Tree.thrOp_bind]
  exact Tree.childStops_node (fun e => hk (Sum.inr.inj e)) hκ

theorem proof_den_stops : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTmD16 T Γ l P) →
    (γ : I.env Γ) → CSemStopsD16 T l P (t.den γ)
  | _, _, _, .stoup, _ => fun e => Tree.childStops_ret e
  | _, _, _, .fst t, γ => fun e => proof_den_stops t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => proof_den_stops t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => proof_den_stops t γ e
      | .inr e => proof_den_stops s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => proof_den_stops r (γ, a)
  | _, _, _, .fix s t, γ => fun e => by
      simp only [den]
      exact (Tree.childStops_dagger (fun x => proof_den_stops t γ x) e).bind (proof_den_stops s γ)
  | _, _, _, .app t v, γ => by
      simp only [den]
      exact proof_den_stops t γ _
  | _, _, _, .let_ v r, γ => by
      simp only [den]
      exact proof_den_stops r (γ, I.val v γ)
  | _, _, _, .op f v r, γ => by
      simp only [den]
      exact (Tree.childStops_thrF _).bind fun a => proof_den_stops r (γ, a)
  | _, _, _, .letpair v r, γ => by
      simp only [den]
      exact proof_den_stops r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ => by
      simp only [den]
      cases h : I.val v γ with
      | inl a => exact proof_den_stops r₁ (γ, a)
      | inr b => exact proof_den_stops r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => by
      simp only [den]
      exact (proof_den_stops u γ e).bind (proof_den_stops t γ)
  | _, _, .reg, .slet t u, γ => by
      simp only [den]
      have h : Tree.ChildStops (den u γ) := proof_den_stops u γ
      exact h.bind (proof_den_stops t γ)
  | _, _, _, .observe A P r, γ => by
      simp only [den]
      exact (Tree.childStops_thrF _).bind fun a => proof_den_stops r (γ, a)
  | _, _, _, .fork P Q c r, γ => by
      simp only [den]
      exact (congrArg Tree.ChildStops (Tree.thrOp_bind (S := I.sig) .fork (P.at γ, Q.at γ) _)).mpr
        (Tree.childStops_fork (fun a => proof_den_stops r (γ, T.tidN.of a))
          (Tree.noRet_bind _ fun _ => Tree.noRet_stopTD16))
  | _, _, _, .join v r, γ => by
      simp only [den]
      exact stops_thr .join (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, .detach v r, γ => by
      simp only [den]
      exact stops_thr .detach (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, .newlock R r, γ => by
      simp only [den]
      exact stops_thr .newlock (by simp) _ fun ℓ => proof_den_stops r (γ, T.lckN.of ℓ)
  | _, _, _, .acquire v r, γ => by
      simp only [den]
      exact stops_thr .acquire (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, .release v r, γ => by
      simp only [den]
      exact stops_thr .release (by simp) _ fun _ => proof_den_stops r γ
  | _, _, _, .destroy v r, γ => by
      simp only [den]
      exact stops_thr .destroy (by simp) _ fun _ => proof_den_stops r γ

end CTmD16

end Ref

end SSA
