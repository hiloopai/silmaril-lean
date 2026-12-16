module

public import Silmaril.SSA.LocalOutcomes.Generators.Thms
public import Silmaril.SSA.LocalOutcomes.Iteration.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.LocalOutcomes.Typing

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

/-- M12 for actual region derivations, including changes of effect by equality. -/
theorem region
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hd : Der Sg 𝓔 (.reg m L r P ε)) (hn : 𝓔.pred .nb ε) : Region r P :=
  Proofs.region hE hI hW1 hW2 hSg hAx h9 hd hn

/-- Label version of M12, restricted separately at each exit. -/
theorem label
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {m : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {K : LTyR I Γ k}
    (hd : Der Sg 𝓔 (.lab m L t K)) : Label t K :=
  Proofs.label hE hI hW1 hW2 hSg hAx h9 hd

/-- M12 as the set equation of §6.4. A deterministic partial region
can have divergence as its unique outcome. Totality rules that out. -/
theorem m12
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {m : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hd : Der Sg 𝓔 (.reg m L r P ε)) (hn : 𝓔.pred .nb ε)
    (γ : I.env Γ) (h : W) (hh : h ∈ P.sat γ) :
    ∃ O, I.M.out (r.den γ) h = some O ∧
      (∀ g w, Join h g w → Fits O g ∧ I.M.out (r.den γ) w = some (tensor O g)) ∧
      O.Nonempty ∧ (𝓔.pred .det ε → ∃ o, O = {o}) ∧ (m = .tot → none ∉ O) :=
  Proofs.m12 hE hI hW1 hW2 hSg hAx h9 hd hn γ h hh

end SSA.LocalOutcomes
