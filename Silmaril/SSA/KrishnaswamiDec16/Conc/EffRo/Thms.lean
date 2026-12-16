module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EffRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffRo.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Es : EffSemD16 I} {l k : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-! ### then -/

theorem CValidRegD16.then_ {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} (h : CValidRegD16 L r P) (φ : Fx) :
    CValidRegD16 (L.seq φ) r P :=
  h.narrow fun γ e => by rw [LTyRD16.at_seq]

theorem CValidLabD16.then_ {M : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)} (h : CValidLabD16 L t M)
    (φ : Fx) : CValidLabD16 (L.seq φ) t (M.seq φ) :=
  (h.sub fun γ e => by rw [LTyRD16.at_seq]).narrow fun γ e => by rw [LTyRD16.at_seq]

theorem CValidRegTD16.then_ {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} (h : CValidRegTD16 L r P) (φ : Fx) :
    CValidRegTD16 (L.seq φ) r P :=
  h.narrow fun γ e => by rw [LTyRD16.at_seq]

theorem CValidLabTD16.then_ {M : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)} (h : CValidLabTD16 L t M)
    (φ : Fx) : CValidLabTD16 (L.seq φ) t (M.seq φ) :=
  (h.sub fun γ e => by rw [LTyRD16.at_seq]).narrow fun γ e => by rw [LTyRD16.at_seq]

theorem EffAtD16.then_ {π : Pred} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAtD16 Es π L γ D c q) {φ : Fx} (hφ : φ.has π) :
    EffAtD16 Es π (L.seq φ) γ D c q :=
  EffAtD16.proof_then_ h hφ

theorem CEffRegD16.then_ {P : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} {δ : Fx} (h : CEffRegD16 Es L r P δ)
    (φ : Fx) : CEffRegD16 Es (L.seq φ) r P (δ.both φ) := fun π hπ γ q hq D hD hqD =>
  (h π (Fx.has_both.1 hπ).1 γ q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

theorem CEffLabD16.then_ {M : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)} (h : CEffLabD16 Es L t M)
    (φ : Fx) : CEffLabD16 Es (L.seq φ) t (M.seq φ) :=
  CEffLabD16.proof_then_ h φ

/-! ### ro-inv -/

/-- The ends of a read-only region: each is an exit of the stoup, at a label whose effect has
`ro`, with the part of the entry. -/
theorem EffAtD16.ro_ends {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAtD16 Es .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.EndsIn (fun _ => {y : I.lab l × W |
      (y.1, ((y.2, q.1.2) : Part 𝔸 W T.Fml)) ∈ postED16 L γ q.2 .ro ∧ y.2 = q.1.1}) D c q.1.1 :=
  EffAtD16.proof_ro_ends h hqD

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- ro-inv, the safety clause in the partial mode. -/
theorem CValidRegD16.roInv {P F' F : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} {δ : Fx}
    (hs : CValidRegD16 L r P) (he : CEffRegD16 Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidRegD16 (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  CValidRegD16.proof_roInv hW1 hs he hro φ

/-- ro-inv, the safety clause in the total mode. -/
theorem CValidRegTD16.roInv {P F' F : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} {δ : Fx}
    (hs : CValidRegTD16 L r P) (he : CEffRegD16 Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidRegTD16 (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  CValidRegTD16.proof_roInv hW1 hs he hro φ

/-- ro-inv, the effect clause. -/
theorem CEffRegD16.roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssnD16 T Γ}
    {r : CTmD16 T Γ l .reg} {δ : Fx} (he : CEffRegD16 Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffRegD16 Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  CEffRegD16.proof_roInv hW1 hLoc he hro φ

end Ref

end SSA
