module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.ValidTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffRo.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Es : EffSemD16 I} {l k : S.LTy}
  {L : LTyRD16 T.parts Γ l}

theorem EffAtD16.proof_then_ {π : Pred} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAtD16 Es π L γ D c q) {φ : Fx} (hφ : φ.has π) :
    EffAtD16 Es π (L.seq φ) γ D c q :=
  h.narrow (fun e => by rw [LTyRD16.at_seq]) fun e _ he => by
    rw [LTyRD16.fx_seq_apply]
    exact Fx.has_both.2 ⟨he, hφ⟩

theorem CEffLabD16.proof_then_ {M : LTyRD16 T.parts Γ k} {t : CTmD16 T Γ l (.lab k)} (h : CEffLabD16 Es L t M)
    (φ : Fx) : CEffLabD16 Es (L.seq φ) t (M.seq φ) := fun π γ e hπ q hq D hD hqD => by
  rw [LTyRD16.fx_seq_apply] at hπ
  rw [LTyRD16.at_seq] at hq
  exact (h π γ e (Fx.has_both.1 hπ).1 q hq D hD hqD).proof_then_ (Fx.has_both.1 hπ).2

theorem EffAtD16.proof_ro_ends {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (h : EffAtD16 Es .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.EndsIn (fun _ => {y : I.lab l × W |
      (y.1, ((y.2, q.1.2) : Part 𝔸 W T.Fml)) ∈ postED16 L γ q.2 .ro ∧ y.2 = q.1.1}) D c q.1.1 :=
  Machine.PiSafeRev.endsIn h (fun _ _ _ hg => thrGen_ro hg) fun D' e h' hx =>
    Es.ro_end h.unfold.seg (Tree.supports_cut h.unfold.sup)
      (by
        have : supp (𝔸 := 𝔸) q.1 = supp q.1.1 ∪ supp q.1.2 := supp_prod _ _
        rw [this] at hqD
        exact Finset.union_subset_left hqD) hx

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

theorem CValidRegD16.proof_roInv {P F' F : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} {δ : Fx}
    (hs : CValidRegD16 L r P) (he : CEffRegD16 Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidRegD16 (((L.and F').star F).seq φ) r ((P.and F').star F) := fun γ q hq D hD hqD => by
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_joinD16 hW1 hj).trans hqD
  have h1 := hs γ q₁ hP D hD hq₁D
  have h2 := he .ro hro γ q₁ hP D hD hq₁D
  have h4 : SafeAtD16 (L.and F') γ D (r.den γ) q₁ := by
    refine Machine.SafeDRev.conseq (Machine.SafeDRev.of_ends h1 (h2.proof_ro_ends hq₁D)) (fun _ y hy => ?_)
      fun _ => subset_rfl
    obtain ⟨-, ⟨⟨⟨O, hO, hro'⟩, -⟩, h1'⟩, h2'⟩ := hy
    have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
    have hO' : ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 := by
      have e : y.2 = (y.2.1, q₁.1.2) := Prod.ext rfl h2'
      rw [e]
      exact hO
    refine ⟨O, ?_⟩
    rw [LTyRD16.at_and]
    refine ⟨hO', ?_⟩
    show ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ F'.sat γ
    rw [hy2, hro' rfl]
    exact hF'
  exact (h4.frame hf hj).narrow fun e => by rw [LTyRD16.at_seq]

theorem CValidRegTD16.proof_roInv {P F' F : CAssnD16 T Γ} {r : CTmD16 T Γ l .reg} {δ : Fx}
    (hs : CValidRegTD16 L r P) (he : CEffRegD16 Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CValidRegTD16 (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  fun γ q hq D hD hqD m O ha => by
    obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
    have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_joinD16 hW1 hj).trans hqD
    have ha₁ : q₁.2.Allows m O := ha.left hj.2
    have h1 := hs γ q₁ hP D hD hq₁D m O ha₁
    have h2 := he .ro hro γ q₁ hP D hD hq₁D
    have h4 : SafeAtTD16 (L.and F') γ D (r.den γ) q₁ m O := by
      refine Machine.SafeDTotRev.conseq (Machine.SafeDTotRev.of_ends h1 (h2.proof_ro_ends hq₁D))
        (fun O' _ y hy => ?_) fun _ _ => subset_rfl
      obtain ⟨rfl, ⟨hO, hn⟩, ⟨-, h1'⟩, h2'⟩ := hy
      have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
      refine ⟨?_, hn⟩
      rw [LTyRD16.at_and]
      refine ⟨hO, ?_⟩
      show ((y.2, q₁.2.set O') : LPart 𝔸 W T.Fml) ∈ F'.sat γ
      rw [hy2, ha₁.set_self]
      exact hF'
    exact (h4.frame hf hj ha).narrow fun e => by rw [LTyRD16.at_seq]

theorem CEffRegD16.proof_roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssnD16 T Γ}
    {r : CTmD16 T Γ l .reg} {δ : Fx} (he : CEffRegD16 Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffRegD16 Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπδ, hπφ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
    have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_joinD16 hW1 hj).trans hqD
    have h1 := he π hπδ γ q₁ hP D hD hq₁D
    have h2 := he .ro hro γ q₁ hP D hD hq₁D
    have h4 : EffAtD16 Es π (L.and F') γ D (r.den γ) q₁ := by
      refine Machine.PiSafeRev.conseq (Machine.PiSafeRev.of_ends h1 (h2.proof_ro_ends hq₁D))
        (fun _ y hy => ?_) fun _ => subset_rfl
      obtain ⟨⟨-, hfx⟩, ⟨⟨⟨O, hO, hro'⟩, -⟩, h1'⟩, h2'⟩ := hy
      have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
      have hO' : ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 := by
        have e : y.2 = (y.2.1, q₁.1.2) := Prod.ext rfl h2'
        rw [e]
        exact hO
      refine ⟨⟨O, ?_, fun _ => hro' rfl⟩, by rw [LTyRD16.fx_and]; exact hfx⟩
      rw [LTyRD16.at_and]
      refine ⟨hO', ?_⟩
      show ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ F'.sat γ
      rw [hy2, hro' rfl]
      exact hF'
    exact (h4.frame hW1 hLoc hf hj).proof_then_ hπφ

end Ref

end SSA
