module

public import Silmaril.SSA.RunEffects.ExitTags.Thms
public import Silmaril.SSA.RunEffects.Invariant.Thms
public import Silmaril.SSA.RunEffects.Acquire.Thms
public import Silmaril.SSA.RunEffects.Stoup.Thms

/-! Fold the exit predicate into the read-only bound and prove typed
rules with Neel Krishnaswami’s §7.1 exit and tree clauses. -/

public section

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

namespace Proofs

theorem fixed (h : Reg .part L r P δ) (hd : ¬ δ.det) : RunEffects.Reg .part L r P δ := by
  refine ⟨h.1, fun π hp γ q hq D hn hk => ?_⟩
  have e := h.2 π hp γ q hq D hn hk
  have v := h.1 γ q hq D hn hk
  cases π with
  | ro => exact e.to_fixed v e.2
  | det => exact (hd hp).elim
  | nb => exact e.fixed_nb v

theorem ro_iff (hw : NomSepAlg.W1 A W) (he : I.mach.Equivariant) :
    EffAtR .ro L D c q ↔
    (∃ e, (L.fx e).ro ∧ Pool.LeRet I.Mt T.sem D c (Tree.ret e) q.1) ∨
      Pool.LeRet I.Mt T.sem D c ⊥ q.1 := by
  constructor
  · intro h
    exact Ro.matchPost hw (Model.mt_equivariant he) T.sem_smul h.2 h.1
  · rintro (⟨x, hx, le⟩ | le)
    · exact ⟨le.validRuns hw (fun _ _ _ _ _ _ h => h) (.ret le.valid'.sup fun _ _ => hx),
        .inl ⟨x, le⟩⟩
    · exact ⟨le.validRuns hw (fun _ _ _ _ _ _ h => h) (.bot _ _ _ _), .inr le⟩

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

theorem bind_label {a : T.Tr (I.lab k)} (hd : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (v : Pool.ValidRuns I.Mt T.sem (fun _ => postD N γ q.2) (fun _ => ∅) D a q.1)
    (ro : EffAtR .ro N D a q) (eff : EffAtR π N D a q) (cont : CEffLab L t N) :
    EffAtR π L D (a.bind (t.den γ)) q := by
  -- Both tags travel through the same actual exit. Use ro there to
  -- supply a fixed-reservation bound for every requested tag.
  have mid := v.inter (ro.1.inter eff.1)
  have result : Holds I.Mt T.sem (fun _ => ∅) D (a.bind (t.den γ)) q.1 π ∧
      Exits π L D (a.bind (t.den γ)) q.1 := by
    apply Holds.bind_ro hw (Model.mt_equivariant he) T.sem_smul (Model.mt_persAct hl hw)
      (Model.mt_noInvent hi hw) ((t.funSupports_den γ).mono (Finset.coe_subset.mpr hd)) ro.2 mid
    rintro x hx ⟨⟨O, hO⟩, read, tag⟩
    have known := Finset.union_subset hd (supp_subset (Tree.supports_of_ret hx))
    have hr := cont .ro γ x read (q.1,q.2.set O) hO D known hq
    have hπ := cont π γ x tag (q.1,q.2.set O) hO D known hq
    exact ⟨Ro.holds hr.2 π, hπ.1⟩
  exact ⟨result.2, UnitR.of_fixed result.1⟩

end Proofs
end SSA.RunEffects.Reserved
