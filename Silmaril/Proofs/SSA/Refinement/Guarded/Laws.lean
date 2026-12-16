module

public import Silmaril.SSA.Refinement.Guarded.Laws.Defs
import Silmaril.SSA.Refinement.TypedEndpoints.Thms

/-!
# The inherited and thread cases of the repaired SC law rule

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

variable (H : Conditions I)

include H in
theorem of_teq {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c d : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMono T Q Sp D c d p) : Rel T Q Sp D c d p :=
  ⟨h.safe, h.symm.safe, TypedEndpoints.equiv_of_teq H.support
    (Model.mt_persAct H.localAct H.support) (Model.mt_equivariant H.equivariant)
    (Model.mt_noInvent H.noInvent H.support) T.sem_smul H.progress h.1 h.2.1 h.2.2⟩

theorem of_inner {j : CEqJ T} (h : j.Holds (H.inner T)) : j.Holds (H.outer T) := by
  cases j with
  | reg => exact fun γ q hq D hD hp => of_teq H (h γ q hq D hD hp)
  | lab => exact fun γ x q hq D hD hp => of_teq H (h γ x q hq D hD hp)

variable {Ax : CAx T} {𝓔 : CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {x y : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem inherited (input : TypedInput Ax) : (H.outer T).Sat H.eff 𝓔 Ax false :=
  fun hl hx hy => of_inner H (j := .reg _ _ _ _)
    (sat_ofTEq_inner H.equivariant H.noInvent H.support H.localAct input hl hx hy)

theorem onDomain_iff : CEqReg (H.outer T) L x y P ↔
    CValidReg L x P ∧ CValidReg L y P ∧ ThreadAxioms.OnDomain x y P := by
  constructor
  · exact fun h => ⟨h.left, h.right, fun γ q hq D hD hp _ _ => (h γ q hq D hD hp).2.2⟩
  · rintro ⟨hx, hy, h⟩ γ q hq D hD hp
    have a := hx γ q hq D hD hp
    have b := hy γ q hq D hD hp
    exact ⟨a.names H.equivariant H.support hD hp, b.names H.equivariant H.support hD hp,
      h γ q hq D hD hp (NoFault.Domain.of_safe (safeD_univ a))
      (NoFault.Domain.of_safe (safeD_univ b))⟩

theorem law (input : TypedInput Ax)
    (hl : CLaw 𝓔 Ax (fun j => j.Valid H.eff) true L x y P)
    (ok : ¬ ThreadAxioms.Unguarded x y P) (hx : CValidReg L x P) (hy : CValidReg L y P) :
    CEqReg (H.outer T) L x y P := by
  rcases ThreadAxioms.classify H.equivariant H.support H.noInvent H.localAct hl with h | h | h
  · exact (onDomain_iff H).2 ⟨hx, hy, h⟩
  · exact (ok h).elim
  · exact inherited H input h hx hy

theorem swap_iff (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg) :
    ¬ ThreadAxioms.Unguarded (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P ↔
      ThreadAxioms.SwapGuard (ξ := ξ) v w P := by
  constructor
  · intro h
    by_contra bad
    exact h ⟨v, w, r, rfl, rfl, bad⟩
  · rintro h ⟨a, b, s, e, _, bad⟩
    cases e
    exact bad h

end Proofs

end Ref.Guarded

end SSA.Interpreted
