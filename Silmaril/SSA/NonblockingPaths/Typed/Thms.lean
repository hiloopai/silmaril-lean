module

public import Silmaril.SSA.NonblockingPaths.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms

/-!
# Same-path nonblocking for concurrent regions and labels

Specialize Neel Krishnaswami's effect soundness to the equivalent
finite-path predicate on every segment of the thread tree.
-/

public section

namespace SSA.NonblockingPaths

open Nom Ref Machine
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] {S : Sig} [NomSepAlg A W]
  {I : Model A S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR T.parts Γ l} {γ : I.env Γ} {p : LPart A W T.Fml} {D : Finset A}

/-- Use an existing effect certificate, including one established by
a stronger system of typing or equation rules. -/
theorem of_effAt {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW : NomSepAlg.W1 A W}
    {hL : ∀ a, I.mach.LocalAct a}
    {c : T.Tr (I.lab l)} (hc : EffAt (EffSem.std hE hI hW hL) .nb L γ D c p) :
    I.Mt.PiSafe T.sem (nonblocking I.Mt) (thrGen .nb)
      (fun _ => postE L γ p.2 .nb) (fun _ => ∅) D c p.1 := by
  rw [← psiNb_eq]
  exact hc

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {μ : Mode} {R : CRule → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 A W)
  (hW2 : NomSepAlg.W2 A W) (hL : ∀ a, I.mach.LocalAct a)
  (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab)
include hE hI hW hW2 hL hS hr hl

/-- Either typing mode, under the hypotheses of `CDerOn.valid_std`. -/
theorem typed_region {r : CTm T Γ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hd : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hb : 𝓔.pred .nb ε)
    (hp : p ∈ P.sat γ) (hγ : supp γ ⊆ D) (hk : supp p.1 ⊆ D) :
    I.Mt.PiSafe T.sem (nonblocking I.Mt) (thrGen .nb)
      (fun _ => postE L γ p.2 .nb) (fun _ => ∅) D (r.den γ) p.1 :=
  of_effAt ((CDerOn.valid_std hE hI hW hW2 hL hS hr hl hd).2 .nb (𝓔.has_fx.mpr hb) γ p hp D hγ hk)

/-- For labels, the incoming exit must have a nonblocking effect. -/
theorem typed_label {k : S.LTy} {t : CTm T Γ l (.lab k)} {K : LTyR T.parts Γ k} {e : I.lab k}
    (hd : CDerOn Sg 𝓔 Ax R (.lab μ L t K)) (hb : (K.fx e).has .nb)
    (hp : p ∈ K.at γ e) (hγ : supp γ ∪ supp e ⊆ D) (hk : supp p.1 ⊆ D) :
    I.Mt.PiSafe T.sem (nonblocking I.Mt) (thrGen .nb)
      (fun _ => postE L γ p.2 .nb) (fun _ => ∅) D (t.den γ e) p.1 :=
  of_effAt ((CDerOn.valid_std hE hI hW hW2 hL hS hr hl hd).2 .nb γ e hb p hp D hγ hk)

end SSA.NonblockingPaths
