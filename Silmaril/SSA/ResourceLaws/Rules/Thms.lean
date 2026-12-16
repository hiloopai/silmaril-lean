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
