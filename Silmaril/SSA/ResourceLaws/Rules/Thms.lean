module

public import Silmaril.SSA.ResourceLaws.Exchange.Thms
public import Silmaril.SSA.LocalOutcomes.Examples.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Rules

/-! Neel Krishnaswami's λ_lab with assertions, base §4.8 and theory §5.4.
New proofs for the original regions and heap operations. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref Machine LocalOutcomes
open Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {Γ : Ctx S} {l : S.LTy} {f : S.EOp}
  {Q R : Assn I Γ} (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W)

include h1 in
/-- At an individual successful primitive step, I9 for this input
is equivalent to locality in the extended sequential machine. -/
theorem step_local_iff (a : I.ty (S.esrc f)) {p : W}
    {O : Set (Res 𝔸 (I.ty (S.etrg f) × W))} (st : I.mach.step ⟨f, a⟩ p = some O) :
    LocalAt I.M (I.act f a) p ↔ ∀ g w, Join p g w →
      Fits (some '' O) g ∧ ∃ O', I.mach.step ⟨f, a⟩ w = some O' ∧
        some '' O' = tensor (some '' O) g :=
  Proofs.step_local_iff h1 a st

/-- In a fixed frame, either endpoint triple upgrades agreement
to the full unannotated region equation. -/
theorem typed_agreement {L : LTyR I Γ l} {r s : RTm I Γ l .reg}
    (a : AgreeReg r s R) : EqReg L r s R ↔ TypReg L r R ∨ TypReg L s R :=
  Proofs.typed_agreement a

include he hi h1 h2 in
/-- Havoc-past needs locality only where the given action contract applies. -/
theorem past_local (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (hl : ∀ γ, Local I.M (I.act f (I.val v γ)) (((Sg.sp f).preAt v e).sat γ))
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v (RTm.havoc Q.wk r))) (.op f v (RTm.havoc Q.wk r)) R :=
  Proofs.past_local he hi h1 h2 hv hq v e hl h r

include he hi h1 in
/-- Exchange for an individual local call reflecting compatibility. -/
theorem exchange_local (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (hn : ∀ γ, ReflectsFit I ⟨.inl f, I.val v γ⟩)
    (hl : ∀ γ, Local I.M (I.act f (I.val v γ)) (((Sg.sp f).preAt v e).sat γ))
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v r)) (.op f v (RTm.havoc Q.wk r)) R :=
  Proofs.exchange_local he hi h1 hv hq v e hn hl h r

include he hi h1 h2 in
/-- The actual havoc-past schema follows from the action's valid contract and I9. -/
theorem past_op (h9 : I9 Sg) (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v (RTm.havoc Q.wk r))) (.op f v (RTm.havoc Q.wk r)) R :=
  Proofs.past_op he hi h1 h2 h9 hv hq v e h r

include he hi h1 in
/-- The actual commute-havoc schema with a semantic nonfreeing premise. -/
theorem exchange_op (h9 : I9 Sg) (hv : (Sg.sp f).Valid (Sg.fresh f)) (hq : Precise Q)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
    (hn : ∀ γ, ReflectsFit I ⟨.inl f, I.val v γ⟩)
    (h : R.Entails ((Q.star ((Sg.sp f).preAt v e)).star .top))
    (r : RTm I (S.etrg f :: Γ) l .reg) :
    AgreeReg (RTm.havoc Q (.op f v r)) (.op f v (RTm.havoc Q.wk r)) R :=
  Proofs.exchange_op he hi h1 h9 hv hq v e hn h r

/-- Successful standard actions other than free retain every occupied address. -/
theorem standard_domain (f : Std.SEOp) (v : (Std.model 𝔸).ty (Std.sig.esrc f))
    (hf : f ≠ .free) {w u : Heap 𝔸} {B : Finset 𝔸} {x : (Std.model 𝔸).ty (Std.sig.etrg f)}
    (ex : (Std.model 𝔸).M.Exits ((Std.model 𝔸).act f v) w B x u) :
    w.dom ⊆ u.dom :=
  Proofs.standard_domain f v hf ex

theorem standard_fit (f : Std.SEOp) (v : (Std.model 𝔸).ty (Std.sig.esrc f))
    (hf : f ≠ .free) : ReflectsFit (Std.model 𝔸) ⟨.inl f, v⟩ :=
  Proofs.standard_fit f v hf

variable {Δ : Ctx Std.sig} {k : Std.sig.LTy} {op : Std.SEOp} {Q R : Assn (Std.model 𝔸) Δ}

/-- Standard read, write, allocation and choice with arbitrary precise assertions. -/
theorem standard_exchange (hf : op ≠ .free) (hq : Precise Q)
    (v : Tm Std.sig .pure Δ (Std.sig.esrc op)) (e : Tm Std.sig .pure Δ ((Std.specs 𝔸).sp op).G)
    (h : R.Entails ((Q.star (((Std.specs 𝔸).sp op).preAt v e)).star .top))
    (r : RTm (Std.model 𝔸) (Std.sig.etrg op :: Δ) k .reg) :
    AgreeReg (RTm.havoc Q (.op op v r)) (.op op v (RTm.havoc Q.wk r)) R :=
  Proofs.standard_exchange hf hq v e h r

end SSA.ResourceLaws
