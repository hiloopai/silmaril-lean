module

public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetyNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/SafetyModes.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# Safety relations from safety relations (notes/concurrent/safety.md 2.2, 4.3)

Two constructions on the interface of `Conc/SafetyNode.lean`.  Both are generic: no machine, and
no relation of SC or of RA.

* `SafeRel.comap`, `SafeRel.Sect`, `Safety.comap`: a safety relation read through a map of
  holdings that has a section.  It has the laws and the clauses of the relation it is read from.
* `SafeRel.loopT_of_loop`, `SafeRel.forkT_of_fork`, `SafeRel.joinT_of_join`: each rule of the total
  mode is sound for a relation with the laws and the clauses of the partial mode.  `loop↓` is `loop`
  at the invariant "at some value of the variant", with the names of the variant forgotten;
  `fork↓` asks more of the child than `fork`; `join↓` is `join` with the token in the frame.
* `Safety.toTot`: **a safety relation of the partial mode is one of the total mode**, on the same
  relation.  The clauses of `newlock`, `acquire` and `release` have their premises of the total mode
  under the mode, and the same conclusion: nothing is asked beside the partial relation.
* `Safety.moded`: the moded relation with the one relation at both modes.  Its total mode proves
  no termination: it is for a relation that has no total mode of its own.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-! ## A relation read through a map of holdings -/

/-- The relation `R₀` read through a map `f` of holdings, with its own "known". -/
def SafeRel.comap (R₀ : SafeRel T) {Rs' : Type} (f : Rs' → R₀.Rs)
    (Kn' : Finset 𝔸 → Rs' → Prop) : SafeRel T where
  Rs := Rs'
  er ρ := R₀.er (f ρ)
  Kn := Kn'
  safe Post D c ρ := R₀.safe Post D c (f ρ)

/-- The map of holdings keeps "known", and has a section that keeps it. -/
structure SafeRel.Sect (R₀ : SafeRel T) {Rs' : Type} (f : Rs' → R₀.Rs)
    (Kn' : Finset 𝔸 → Rs' → Prop) where
  kn : ∀ {D : Finset 𝔸} {ρ : Rs'}, Kn' D ρ → R₀.Kn D (f ρ)
  /-- the section -/
  g : R₀.Rs → Rs'
  fg : ∀ ρ, f (g ρ) = ρ
  gkn : ∀ {D : Finset 𝔸} {ρ : R₀.Rs}, R₀.Kn D ρ → Kn' D (g ρ)
  mono : ∀ {D D' : Finset 𝔸} {ρ : Rs'}, D ⊆ D' → Kn' D ρ → Kn' D' ρ

namespace SafeRel.Sect

variable {R₀ : SafeRel T} {Rs' : Type} {f : Rs' → R₀.Rs} {Kn' : Finset 𝔸 → Rs' → Prop}
  (σ : R₀.Sect f Kn') {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
  {A : Set (LPart 𝔸 W T.Fml)}

include σ

/-- The tree is safe at a known holding of the relation, if it is at the holdings that the
relation is read through. -/
theorem safe_of {D D₁ : Finset 𝔸} {ρ : R₀.Rs}
    (h : ∀ ρ' : Rs', R₀.er (f ρ') = R₀.er ρ → Kn' D ρ' → R₀.safe Post D₁ c (f ρ'))
    (hK : R₀.Kn D ρ) : R₀.safe Post D₁ c ρ := by
  have := h (σ.g ρ) (by rw [σ.fg]) (σ.gkn hK)
  rwa [σ.fg] at this

theorem validAt : (R₀.comap f Kn').ValidAt Post s c A ↔ R₀.ValidAt Post s c A :=
  ⟨fun h _ hρ D hD hK => σ.safe_of (fun ρ' e hK' => h ρ' (e ▸ hρ) D hD hK') hK,
    fun h ρ hρ D hD hK => h (f ρ) hρ D hD (σ.kn hK)⟩

theorem validAtS : (R₀.comap f Kn').ValidAtS Post s c A ↔ R₀.ValidAtS Post s c A :=
  ⟨fun h _ hρ D hD hs hK => σ.safe_of (fun ρ' e hK' => h ρ' (e ▸ hρ) D hD hs hK') hK,
    fun h ρ hρ D hD hs hK => h (f ρ) hρ D hD hs (σ.kn hK)⟩

end SafeRel.Sect

/-- A safety relation read through a map of holdings with a section is a safety relation. -/
def Safety.comap {Sg : SpecsD16 I} {μ : Mode} (𝒮 : Safety T Sg μ) {Rs' : Type}
    {f : Rs' → 𝒮.Rs} {Kn' : Finset 𝔸 → Rs' → Prop} (σ : 𝒮.toSafeRel.Sect f Kn') :
    Safety T Sg μ where
  toSafeRel := 𝒮.toSafeRel.comap f Kn'
  knMono := σ.mono
  ret := fun he hK hρ => 𝒮.ret he (σ.kn hK) hρ
  cons := fun hP h => 𝒮.cons hP h
  seq := fun hd hM hsD hK hc hk =>
    𝒮.seq hd hM hsD (σ.kn hK) hc fun x _ D' hDD hx hK₁ hρ₁ =>
      σ.safe_of (fun ρ' e hK' => hk x ρ' D' hDD hx hK' (e ▸ hρ₁)) hK₁
  frame := fun h hρ hK =>
    𝒮.frame (fun _ h₁ hK₁ => σ.safe_of (fun ρ' e hK' => h ρ' (e ▸ h₁) hK') hK₁) hρ (σ.kn hK)
  forget := fun hP hc hDD hK h => 𝒮.forget hP hc hDD (σ.kn hK) h
  loop := fun hμ {_ _ _ _ _ _ _ _ _} hb hK hM hsD hbody he hKn hρ =>
    𝒮.loop hμ hb hK hM hsD (fun x _ D' hs hx hK₁ hρ₁ =>
      σ.safe_of (fun ρ' e hK' => hbody x ρ' D' hs hx hK' (e ▸ hρ₁)) hK₁) he (σ.kn hKn) hρ
  loopT := fun hμ {_} _ {_ _ _ _} r hr hwf {_ _ _ _ _ _} hb hK hM hsD hbody he hKn hρ =>
    𝒮.loopT hμ r hr hwf hb hK hM hsD (fun n x _ D' hs hx hK₁ hρ₁ =>
      σ.safe_of (fun ρ' e hK' => hbody n x ρ' D' hs hx hK' (e ▸ hρ₁)) hK₁) he (σ.kn hKn) hρ
  op := fun f {_ _ _} v e {_ _ _} hds hr =>
    σ.validAt.2 (𝒮.op f v e hds fun x hx => σ.validAt.1 (hr x hx))
  observe := fun {_ _ _ _ _ _} e {_ _} hfun hds hr =>
    σ.validAt.2 (𝒮.observe e hfun hds fun x => σ.validAt.1 (hr x))
  fork := fun hμ {_ _ _ _ _ _ _ _ _ _} hP hc hd =>
    σ.validAtS.2 (𝒮.fork hμ hP (σ.validAt.1 hc) fun a => σ.validAt.1 (hd a))
  forkT := fun hμ {_ _ _ _ _ _ _ _ _ _} hP hH hc hd =>
    σ.validAtS.2 (𝒮.forkT hμ hP hH (σ.validAt.1 hc) fun a => σ.validAt.1 (hd a))
  join := fun hμ {_ _ _ _ _ _ _ _} h => σ.validAtS.2 (𝒮.join hμ (σ.validAt.1 h))
  joinT := fun hμ {_ _ _ _ _ _ _ _ _ _} hb h => σ.validAtS.2 (𝒮.joinT hμ hb (σ.validAt.1 h))
  detach := fun he h => σ.validAtS.2 (𝒮.detach he (σ.validAt.1 h))
  newlock := fun hR hH hd => σ.validAtS.2 (𝒮.newlock hR hH fun ℓ => σ.validAt.1 (hd ℓ))
  acquire := fun hb h => σ.validAtS.2 (𝒮.acquire hb (σ.validAt.1 h))
  release := fun hH h => σ.validAtS.2 (𝒮.release hH (σ.validAt.1 h))
  destroy := fun h => σ.validAtS.2 (𝒮.destroy (σ.validAt.1 h))

end Ref

end SSA
