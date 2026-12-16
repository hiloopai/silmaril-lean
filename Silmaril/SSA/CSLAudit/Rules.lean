module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Rules
public import Silmaril.SSA.Krishnaswami.Conc.Ex.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffRo.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Thms

/-!
# Structural and ghost rules for concurrent λ_lab contracts

Statements adapted from Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Conc/`
(`Valid`, `ValidTot`, `Ex`, `Step`, `StepTot`, `EffRo`, `EqSem`).
See `NOTICES/KrishnaswamiSSA` for the revision and attribution.
The modes share a rule where the premises coincide. The fix and inhale
rules have distinct total premises. The ownership rules are re-exported.
-/

public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k k' : S.LTy}
  {L : LTyR T.parts Γ l} {μ : Mode} {Es : EffSem I}

theorem Region.forget {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : Region .tot L r P) :
    Region .part L r P :=
  region_part.mpr (CValidRegT.forget (region_tot.mp h))

theorem Label.forget {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : Label .tot L t M) : Label .part L t M :=
  label_part.mpr (CValidLabT.forget (label_tot.mp h))

theorem Label.stoup (L : LTyR T.parts Γ l) : Label μ L .stoup L := by
  cases μ
  · exact label_part.mpr (CValidLab.stoup L)
  · exact label_tot.mpr (CValidLabT.stoup L)

theorem Label.fst {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : Label μ L t (.prod M₁ M₂)) :
    Label μ L (.fst t) M₁ := by
  cases μ
  · exact label_part.mpr (CValidLab.fst (label_part.mp h))
  · exact label_tot.mpr (CValidLabT.fst (label_tot.mp h))

theorem Label.snd {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab (.prod k k'))} (h : Label μ L t (.prod M₁ M₂)) :
    Label μ L (.snd t) M₂ := by
  cases μ
  · exact label_part.mpr (CValidLab.snd (label_part.mp h))
  · exact label_tot.mpr (CValidLabT.snd (label_tot.mp h))

theorem Label.pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : Label μ L t M₁)
    (hs : Label μ L s M₂) : Label μ L (.pair t s) (.prod M₁ M₂) := by
  cases μ
  · exact label_part.mpr (CValidLab.pair (label_part.mp ht) (label_part.mp hs))
  · exact label_tot.mpr (CValidLabT.pair (label_tot.mp ht) (label_tot.mp hs))

theorem Label.top : Label μ L .top .top := by
  cases μ
  · exact label_part.mpr CValidLab.top
  · exact label_tot.mpr CValidLabT.top

theorem Label.lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : Region μ L.wk r P) : Label μ L (.lam r) (.arr A P φ) := by
  cases μ
  · exact label_part.mpr (CValidLab.lam φ (region_part.mp h))
  · exact label_tot.mpr (CValidLabT.lam φ (region_tot.mp h))

theorem Label.sub {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : Label μ L t M) (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e) : Label μ L t M' := by
  cases μ
  · exact label_part.mpr (CValidLab.sub (label_part.mp h) hM)
  · exact label_tot.mpr (CValidLabT.sub (label_tot.mp h) hM)

theorem Label.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : Label μ L t M) (h' : Label μ L t M') : Label μ L t (M.meet M') := by
  cases μ
  · exact label_part.mpr (CValidLab.meet (label_part.mp h) (label_part.mp h'))
  · exact label_tot.mpr (CValidLabT.meet (label_tot.mp h) (label_tot.mp h'))

theorem Label.narrow {L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : Label μ L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) :
    Label μ L' t M := by
  cases μ
  · exact label_part.mpr (CValidLab.narrow (label_part.mp h) hL)
  · exact label_tot.mpr (CValidLabT.narrow (label_tot.mp h) hL)

theorem Label.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ k (.lab k')} (ht : Label μ L t M) (hs : Label μ M s K) :
    Label μ L (.slet t s) K := by
  cases μ
  · exact label_part.mpr (CValidLab.slet hE hW1 (label_part.mp ht) (label_part.mp hs))
  · exact label_tot.mpr (CValidLabT.slet hE hW1 (label_tot.mp ht) (label_tot.mp hs))

theorem Label.fix_tot (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : Label .tot L s K) (ht : Label .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    Label .tot L (.fix s t) M.ex :=
  label_tot.mpr (CValidLabT.fix hE hW1 ρ hρ hwf (label_tot.mp hs) (label_tot.mp ht))

theorem Label.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : Label μ L.wk t.wk M) : Label μ L t M.ex := by
  cases μ
  · exact label_part.mpr (CValidLab.ex hE hW1 (label_part.mp h))
  · exact label_tot.mpr (CValidLabT.ex hE hW1 (label_tot.mp h))

theorem Region.app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : Label μ L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    Region μ L (.app t v) (P.subst v) := by
  cases μ
  · exact region_part.mpr (CValidReg.app (label_part.mp h) v)
  · exact region_tot.mpr (CValidRegT.app (label_tot.mp h) v)

theorem Region.let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : Region μ L.wk r (P.wk.and (Assn.eqTop v))) :
    Region μ L (.let_ v r) P := by
  cases μ
  · exact region_part.mpr (CValidReg.let_ (region_part.mp h))
  · exact region_tot.mpr (CValidRegT.let_ (region_tot.mp h))

theorem Region.letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : Region μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v))) :
    Region μ L (.letpair v r) P := by
  cases μ
  · exact region_part.mpr (CValidReg.letpair (region_part.mp h))
  · exact region_tot.mpr (CValidRegT.letpair (region_tot.mp h))

theorem Region.case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : Region μ L.wk r₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : Region μ L.wk r₂ (P.wk.and (Assn.inrTop v))) :
    Region μ L (.case v r₁ r₂) P := by
  cases μ
  · exact region_part.mpr (CValidReg.case (region_part.mp h₁) (region_part.mp h₂))
  · exact region_tot.mpr (CValidRegT.case (region_tot.mp h₁) (region_tot.mp h₂))

theorem Region.abort {P : CAssn T Γ} (v : Tm S .pure Γ .zero) :
    Region μ L (.abort v) P := by
  cases μ
  · exact region_part.mpr (CValidReg.abort v)
  · exact region_tot.mpr (CValidRegT.abort v)

theorem Region.conseq {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : Region μ L r P)
    (hP : P'.Entails P) : Region μ L r P' := by
  cases μ
  · exact region_part.mpr (CValidReg.conseq (region_part.mp h) hP)
  · exact region_tot.mpr (CValidRegT.conseq (region_tot.mp h) hP)

theorem Region.narrow {L' : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : Region μ L r P) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e) : Region μ L' r P := by
  cases μ
  · exact region_part.mpr (CValidReg.narrow (region_part.mp h) hL)
  · exact region_tot.mpr (CValidRegT.narrow (region_tot.mp h) hL)

theorem Region.or {P P' : CAssn T Γ} {r : CTm T Γ l .reg} (h : Region μ L r P)
    (h' : Region μ L r P') : Region μ L r (P.or P') := by
  cases μ
  · exact region_part.mpr (CValidReg.or (region_part.mp h) (region_part.mp h'))
  · exact region_tot.mpr (CValidRegT.or (region_tot.mp h) (region_tot.mp h'))

theorem Region.bot {r : CTm T Γ l .reg} : Region μ L r .bot := by
  cases μ
  · exact region_part.mpr CValidReg.bot
  · exact region_tot.mpr CValidRegT.bot

theorem Region.slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {P : CAssn T Γ} {t : CTm T Γ l (.lab k)} {r : CTm T Γ k .reg}
    (ht : Label μ L t M) (hr : Region μ M r P) : Region μ L (.slet t r) P := by
  cases μ
  · exact region_part.mpr (CValidReg.slet hE hW1 (label_part.mp ht) (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.slet hE hW1 (label_tot.mp ht) (region_tot.mp hr))

theorem Region.ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)} (h : Region μ L.wk r.wk P) :
    Region μ L r P.ex := by
  cases μ
  · exact region_part.mpr (CValidReg.ex hE hW1 (region_part.mp h))
  · exact region_tot.mpr (CValidRegT.ex hE hW1 (region_tot.mp h))

theorem Label.fix_part (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (hs : Label .part L s K)
    (ht : Label .part (.prod K M) t M) : Label .part L (.fix s t) M :=
  label_part.mpr (CValidLab.fix hE hW1 (label_part.mp hs) (label_part.mp ht))

theorem Region.inhale_tot (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty} {P : Assn I (A :: Γ)}
    {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} (hav : P.Avail)
    (hr : Region .tot L.wk r ((liftA T P).star F.wk)) :
    Region .tot L (.inhale A P r) F :=
  region_tot.mpr (CValidRegT.inhale hE hW1 hW2 hav (region_tot.mp hr))

theorem Region.exhale (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : Region μ L.wk r (F.wk.and (Assn.eqTop e))) :
    Region μ L (.exhale A P r) ((liftA T (P.subst e)).star F) := by
  cases μ
  · exact region_part.mpr (CValidReg.exhale hE hW1 e hdet (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.exhale hE hW1 e hdet (region_tot.mp hr))

theorem Region.observe (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : Region μ L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) :
    Region μ L (.observe A P r) ((liftA T (P.subst e)).star F) := by
  cases μ
  · exact region_part.mpr (CValidReg.observe hE hW1 e hfun (region_part.mp hr))
  · exact region_tot.mpr (CValidRegT.observe hE hW1 e hfun (region_tot.mp hr))

theorem Region.inhale_part (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) l .reg} (hr : Region .part L.wk r ((liftA T P).star F.wk)) :
    Region .part L (.inhale A P r) F :=
  region_part.mpr (CValidReg.inhale hE hW1 (region_part.mp hr))

theorem Region.then_ {P : CAssn T Γ} {r : CTm T Γ l .reg} (h : Region μ L r P) (φ : Fx) :
    Region μ (L.seq φ) r P := by
  cases μ
  · exact region_part.mpr (CValidReg.then_ (region_part.mp h) φ)
  · exact region_tot.mpr (CValidRegT.then_ (region_tot.mp h) φ)

theorem Label.then_ {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : Label μ L t M)
    (φ : Fx) : Label μ (L.seq φ) t (M.seq φ) := by
  cases μ
  · exact label_part.mpr (CValidLab.then_ (label_part.mp h) φ)
  · exact label_tot.mpr (CValidLabT.then_ (label_tot.mp h) φ)

theorem Region.roInv (hW1 : NomSepAlg.W1 𝔸 W) {P F' F : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx}
    (hs : Region μ L r P) (he : RegionEffects Es L r P δ) (hro : δ.ro) (φ : Fx) :
    Region μ (((L.and F').star F).seq φ) r ((P.and F').star F) := by
  cases μ
  · exact region_part.mpr (CValidReg.roInv hW1 (region_part.mp hs) (region_effects.mp he) hro φ)
  · exact region_tot.mpr (CValidRegT.roInv hW1 (region_tot.mp hs) (region_effects.mp he) hro φ)

/-- Framing the whole typing preserves safety and all three effect predicates. -/
theorem Valid.frame_reg {E : CEffAlg T} {ε : E.E Γ} {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : Valid (E := E) Es (.reg μ L r P ε)) (hw : NomSepAlg.W1 𝔸 W)
    (hl : ∀ a, I.mach.LocalAct a) (F : CAssn T Γ) :
    Valid (E := E) Es (.reg μ (L.star F) r (P.star F) ε) :=
  ⟨h.1.frame hw F, region_effects.mpr (CEffReg.frame hw hl (region_effects.mp h.2) F)⟩

theorem Valid.frame_lab {E : CEffAlg T} {K : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : Valid (E := E) Es (.lab μ L t K)) (hw : NomSepAlg.W1 𝔸 W)
    (hl : ∀ a, I.mach.LocalAct a) (F : CAssn T Γ) :
    Valid (E := E) Es (.lab μ (L.star F) t (K.star F)) :=
  ⟨h.1.frame hw F, label_effects.mpr (CEffLab.frame hw hl (label_effects.mp h.2) F)⟩

theorem RegionEffects.roInv (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
    {P F' F : CAssn T Γ} {r : CTm T Γ l .reg} {δ : Fx}
    (he : RegionEffects Es L r P δ) (hro : δ.ro) (φ : Fx) :
    RegionEffects Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  region_effects.mpr (CEffReg.roInv hw hl (region_effects.mp he) hro φ)

/-- Return the newest variable, also in total mode. -/
theorem Region.retVar {A : S.Ty} (P : CAssn T (A :: Γ)) (φ : Fx) :
    Region μ (LTyR.arr A P φ).wk (CTm.retVar T Γ A) P :=
  Region.conseq (Region.app (Label.stoup (LTyR.arr A P φ).wk) (.var .z))
    (fun ⟨γ, x⟩ a hp => (congrArg (fun y => a ∈ P.sat (γ, y)) (val_var_z (I := T.parts) γ x)).mpr hp)

theorem Region.retUnit (P : CAssn T Γ) (φ : Fx) :
    Region μ (LTyR.arr .unit (P.wk (A := .unit)) φ) (CTm.retUnit T Γ) P :=
  Region.conseq (Region.app (Label.stoup (LTyR.arr .unit P.wk φ)) .unit)
    (fun _ _ hp => hp)

end Silmaril.SSA.SeparationInstitution.Concurrent
