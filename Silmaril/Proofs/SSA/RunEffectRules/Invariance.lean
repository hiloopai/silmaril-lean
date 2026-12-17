module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunEffects.Structural.Thms

/-! A sufficient test on the input of the partial read-only invariant rule.
Uses Neel Krishnaswami’s lockset condition on a restricted invariant. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- The combined input has no token. The invariant and exit type may
both inspect locksets away from these inputs. -/
theorem tokenFree_inv (hw : NomSepAlg.W1 A W)
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F' F : CAssn T Γ} {δ : Fx}
    (free : TokenFree ((P.and F').star F)) (h : Reserved.Reg .part L r P δ)
    (ro : δ.ro) (φ : Fx) :
    Reserved.Reg .part (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) := by
  let H : CAssn T Γ := ⟨fun _ => {q | q.2 = Obs.none}, fun _ _ _ hn => hn⟩
  have lk : ∀ γ, NoLockset ((F'.and H).sat γ) := by
    intro γ q O hq
    have eq : q.2 = Obs.none := hq.2
    have hset : q.2.set O = q.2 := by rw [eq, Obs.set_none]
    rw [hset]
    exact hq
  have a : ((P.and F').star F).Entails ((P.and (F'.and H)).star F) := by
    intro γ q hq
    have hn := free γ q hq
    obtain ⟨u,f,⟨hu,hf⟩,hF,hj⟩ := hq
    have eq : u.2 = Obs.none := (Obs.join_iff.mp hj.2).elim And.left (fun h' => h'.2.symm.trans hn)
    exact ⟨u,f,⟨hu,hf,eq⟩,hF,hj⟩
  refine ((Reserved.Reg.roInv hw (.inl lk) h ro φ).conseq a).narrow ?_ ?_
  · intro γ x
    simp only [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    rintro q ⟨u,f,⟨hu,hf,_⟩,hF,hj⟩
    exact ⟨u,f,⟨hu,hf⟩,hF,hj⟩
  · intro γ x _
    simp only [LTyR.fx_seq_apply, LTyR.fx_star, LTyR.fx_and]
    exact Fx.le_refl _

end SSA.RunEffects.Judgment.Proofs
