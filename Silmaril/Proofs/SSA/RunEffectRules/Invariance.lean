module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunEffects.Frame.Thms

/-! The total safety argument adapts Neel Krishnaswami's scTot_roInv.
Run effects propagate by the frame rule and the unchanged exit tags. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- A first-segment test suffices for total invariance. The invariant
may inspect locksets. The effect clause needs no read-only promise. -/
theorem total_invariant (hw : NomSepAlg.W1 A W)
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F' F : CAssn T Γ} {δ : Fx}
    (ends : Restores r ((P.and F').star F)) (h : Reserved.Reg .tot L r P δ) (φ : Fx) :
    Reserved.Reg .tot (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) := by
  constructor
  · intro γ q hq D env known m O allows
    have endAt := ends γ q hq
    obtain ⟨p, f, ⟨a, inv⟩, frame, j⟩ := hq
    have ha := allows.left j.2
    have hs : SafePT (L.at γ) D (r.den γ) p m O :=
      h.1 γ p a D env ((supp_left_of_join hw j).trans known) m O ha
    have kept : SafePT ((L.and F').at γ) D (r.den γ) p m O := by
      refine Machine.SafeDTotRev.conseq (Machine.SafeDTotRev.of_ends hs (endAt p f j D env known))
        (fun O' _ y hy => ?_) (fun _ _ => subset_rfl)
      obtain ⟨rfl, ⟨post, hk⟩, world, handles⟩ := hy
      have part : y.2 = p.1 := Prod.ext world handles
      refine ⟨?_, hk⟩
      rw [LTyR.at_and]
      refine ⟨post, ?_⟩
      rw [part, ha.set_self]
      exact inv
    exact Machine.SafeDTotRev.conseq (kept.frame frame j allows)
      (fun _ _ _ hy => ⟨by rw [LTyR.at_seq, LTyR.at_star]; exact hy.1, hy.2⟩) (fun _ _ => subset_rfl)
  · intro π tag γ q hq D env known
    obtain ⟨hd, hφ⟩ := Fx.has_both.mp tag
    obtain ⟨p, f, ⟨a, _⟩, _, j⟩ := hq
    have e := (h.2 π hd γ p a D env ((supp_left_of_join hw j).trans known)).frame hw F j
    refine ⟨e.1.conseq (fun _ y hy => ?_) (fun _ => subset_rfl), e.2⟩
    change ((((L.and F').star F).seq φ).fx y.1).has π
    rw [LTyR.fx_seq_apply, LTyR.fx_star, LTyR.fx_and]
    exact Fx.has_both.mpr ⟨by simpa only [Set.mem_ofPred_eq, LTyR.fx_star] using hy, hφ⟩

end SSA.RunEffects.Judgment.Proofs
