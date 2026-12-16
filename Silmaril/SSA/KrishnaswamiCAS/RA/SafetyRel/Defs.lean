module

public import Silmaril.SSA.Krishnaswami9BA.RA.Typed.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetyNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyRel.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# RA-safety as a safety relation: the relation (notes/concurrent/safety.md 4.4, ra/cas.md 5.2)

RA-safety of step 1 in the partial mode, as a relation of the type that the typing rules are sound
for (`Ref.SafeRel`, `Conc/Safety.lean`), for an RA machine over the machine of threads of a model
(`R : RAV.Over I.Mt Mem`).

* `raPart R T`: the relation.  A holding is a view and an RA part of the calculus.  It is read as
  the erasure of the part.  It is known if the view is current for the memory of the part and the
  names of the view and of the part are known.  The tree is safe if it is RA-safe at the view with
  the part, for the lift of the postcondition.
* `raPart_validReg`, `raPart_validLab`: validity in the relation is RA validity (`RValidReg`,
  `RValidLab`, `RA/Typed.lean`).
* The laws that RA-safety has with no more work: `raPart_knMono`, `raPart_ret`, `raPart_cons`,
  `raPart_frame`.  The frame law is `RSafeD.frame_sem`: the frame is an assertion that grows with
  the view, "its erasure is the SC frame and the view is current for it".  None uses SC safety.

The other laws are in `RA/SafetyLaws.lean`, the clauses in `RA/SafetyStep.lean` and
`RA/SafetyThread.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem]

/-- RA-safety in the partial mode, for any postcondition of the calculus: `RSafeAt R L γ D V c q`
is `RSafeP R (L.at γ) D V c q`. -/
def RSafeP (R : RAV.Over I.Mt Mem) {T : ThrModelD16 I} {l : S.LTy} (Post : PostL T l) (D : Finset 𝔸) (V : RA.View 𝔸) (c : T.Tr (I.lab l))
    (q : LPart 𝔸 Mem T.Fml) : Prop :=
  RAV.RSafeD R.MR (R.semUp T.sem) (R.upQ fun _ => postP Post q.2)
    (R.upS fun _ => (∅ : Set (Part 𝔸 W T.Fml))) D V c q.1

/-- **The safety relation of RA in the partial mode**: a holding is a view and an RA part of the
calculus. -/
noncomputable def raPart (R : RAV.Over I.Mt Mem) (T : ThrModelD16 I) : SafeRel T where
  Rs := RA.View 𝔸 × LPart 𝔸 Mem T.Fml
  er ρ := eraseL R ρ.2
  Kn D ρ := R.Cur ρ.1 ρ.2.1.1 ∧ supp (𝔸 := 𝔸) ρ.1 ⊆ D ∧ supp (𝔸 := 𝔸) ρ.2.1 ⊆ D
  safe Post D c ρ := RSafeP R Post D ρ.1 c ρ.2

variable {R : RAV.Over I.Mt Mem} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- Validity of a region in the relation is its RA validity. -/
theorem raPart_validReg {r : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    (raPart R T).ValidReg L r P ↔ RValidReg R L (fun γ => r.den γ) (fun γ => P.sat γ) :=
  ⟨fun h γ D hD V q hq hc hV hqD => h γ (V, q) hq D hD ⟨hc, hV, hqD⟩,
    fun h γ ρ hρ D hD hK => h γ D hD ρ.1 ρ.2 hρ hK.1 hK.2.1 hK.2.2⟩

/-- Validity of a term with an exit in the relation is its RA validity. -/
theorem raPart_validLab {t : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k} :
    (raPart R T).ValidLab L t M ↔
      RValidLab R L (fun γ e => t.den γ e) (fun γ e => M.at γ e) :=
  ⟨fun h γ e D hD V q hq hc hV hqD => h γ e (V, q) hq D hD ⟨hc, hV, hqD⟩,
    fun h γ e ρ hρ D hD hK => h γ e D hD ρ.1 ρ.2 hρ hK.1 hK.2.1 hK.2.2⟩

/-! ## The laws that need no more than RA-safety has -/

theorem raPart_knMono : (raPart R T).KnMono := fun h hK => ⟨hK.1, hK.2.1.trans h, hK.2.2.trans h⟩

end Ref

end SSA
