module

public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrder.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrder.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

section Laws

variable {l k : S.LTy} {L : LTyR T.parts Γ l} {π : Pred} {D D' : Finset 𝔸}
  {c c' : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

theorem _root_.SSA.Designated.SC.EffAtR.proof_ret {e : I.lab l} (he : supp e ⊆ D) (hπ : (L.fx e).has π) :
    EffAtR π L D (Tree.ret e) q := by
  have hs : Supports (↑D : Set 𝔸) (Tree.ret e : T.Tr (I.lab l)) :=
    Machine.ret_supported he
  have hx : ExitsAt π L D (Tree.ret e) q := _root_.SSA.Pool.ValidRuns.ret hs fun _ _ => hπ
  exact EffAtR.of_ro hx (Or.inl ⟨e, _root_.SSA.Pool.LeR.refl hx.univ⟩)

theorem _root_.SSA.Designated.SC.EffAtR.proof_bot : EffAtR π L D (⊥ : T.Tr (I.lab l)) q :=
  EffAtR.of_ro (_root_.SSA.Pool.ValidRuns.bot _ _ D q.1)
    (Or.inr (_root_.SSA.Pool.LeR.refl (_root_.SSA.Pool.ValidRuns.bot _ _ D q.1)))

theorem _root_.SSA.Designated.SC.EffAtR.proof_ro_of (hW1 : NomSepAlg.W1 𝔸 W)
    (h : (∃ e : I.lab l, (L.fx e).has .ro ∧ _root_.SSA.Pool.LeRet I.Mt T.sem D c (Tree.ret e) q.1) ∨
      _root_.SSA.Pool.LeRet I.Mt T.sem D c ⊥ q.1) : EffAtR .ro L D c q := by
  rcases h with ⟨e, hπ, hle⟩ | hle
  · exact EffAtR.of_le hW1 hle
      (EffAtR.proof_ret (Machine.supported_ret_subset hle.valid'.sup) hπ)
  · exact EffAtR.of_le hW1 hle EffAtR.proof_bot

theorem _root_.SSA.Designated.SC.EffAtR.proof_ro_cases
    (hs : _root_.SSA.Pool.HasStart I.sig (I.lab l) T.sem D q.1) (h : EffAtR .ro L D c q) :
    (∃ e : I.lab l, (L.fx e).has .ro ∧ _root_.SSA.Pool.LeRet I.Mt T.sem D c (Tree.ret e) q.1) ∨
      _root_.SSA.Pool.LeRet I.Mt T.sem D c ⊥ q.1 := by
  rcases h.2 with ⟨e, hle⟩ | hle
  · obtain ⟨D', -, hm⟩ := _root_.SSA.Pool.LeRet.mem_post hs hle h.1
    exact Or.inl ⟨e, hm, hle⟩
  · exact Or.inr hle

end Laws

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {l k : S.LTy} {L : LTyR T.parts Γ l} {γ : I.env Γ}
  {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}

theorem _root_.SSA.Designated.SC.EffAt.proof_toRuns (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {π : Pred}
    (h : EffAt (EffSem.std hE hI hW1 hL) π L γ D c q) (hs : SafeAt L γ D c q)
    (hqD : supp q.1 ⊆ D) : EffAtR π L D c q := by
  have hx : ExitsAt π L D c q :=
    _root_.SSA.Pool.ValidRuns.conseq
      (Machine.SafeDRev.validRuns (Q := fun _ => postE L γ q.2 π) (fun _ _ _ => Set.Subset.rfl)
        (fun _ _ _ => Set.Subset.rfl)
        (Machine.PiSafeRev.safeD ((EffSem.std hE hI hW1 hL).laws π) hW1 (Model.mt_persAct hL hW1) h))
      (fun _ _ hy => hy.2) fun _ => subset_rfl
  refine ⟨hx, ?_⟩
  cases π with
  | ro =>
    exact _root_.SSA.Pool.RoR.of_piSafe hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (supp_state_sub hqD)
      (safeD_univ hs) h
  | det =>
    exact _root_.SSA.Pool.DetR.of_piSafe hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      (Model.mt_persAct hL hW1) T.sem_smul (Model.mt_not_blocked hnb) (supp_state_sub hqD)
      (safeD_univ hs) h
  | nb =>
    exact _root_.SSA.Pool.NbR.of_piSafe (Model.mt_not_blocked hnb) (fun _ _ _ => Set.Subset.rfl)
      (safeD_univ hs) h

end FromEff

end Ref

end SSA.Designated
