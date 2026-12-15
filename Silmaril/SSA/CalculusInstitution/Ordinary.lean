module

public import Silmaril.SSA.CalculusInstitution.Lexical
public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Thms
public import Silmaril.SSA.Krishnaswami.Ord.R3.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

/-! # Ordinary SSA, strict and administrative normal forms -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe w v u i

/-- Krishnaswami's ordinary programs carry their own checked dominance
derivations. The two programs in an equation share only inputs and exits. -/
abbrev ordinary : Language Sig where
  Judgment := regions.Judgment
  Term {S} j := Ord.WfProg S j.1 j.2

abbrev strict : Language Sig where
  Judgment := regions.Judgment
  Term {S} j := Ord.SRgn S j.1 j.2

abbrev anf : Language Sig where
  Judgment := regions.Judgment
  Term {S} j := Ord.ARgn S j.1 j.2

def programToRegion : Lowering ordinary regions := ⟨id, fun p => p.der.reg p.prog⟩
def strictToRegion : Lowering strict regions := ⟨id, fun r => r.rgn⟩
def anfToRegion : Lowering anf regions := ⟨id, fun r => r.rgn⟩

namespace Freyd

def program : Fragment.{w, v, u, w} ordinary := programToRegion.inherited lexical
def strictRegion : Fragment.{w, v, u, w} strict := strictToRegion.inherited lexical
def anfRegion : Fragment.{w, v, u, w} anf := anfToRegion.inherited lexical

variable {H : Type i} (b : H → World.{w, v, u})

/-- Converting arbitrary lexical regions to strict SSA reflects equations too. -/
def normalize : Inst.CoHom (lexical.inFamily b).inst (strictRegion.inFamily b).inst :=
  Semantics.comorphism _ _ (fun _ e => ⟨e.judgment, e.lhs.strict, e.rhs.strict⟩) (𝟙 _)
    (fun _ M e => iff_of_eq (congrArg₂ Eq (M.as.2.sound_lab e.lhs.strict_eqv)
      (M.as.2.sound_lab e.rhs.strict_eqv)))

/-- Form a strict region with the program's supplied dominance derivation. -/
def nest : Inst.CoHom (program.inFamily b).inst (strictRegion.inFamily b).inst :=
  Semantics.comorphism _ _
    (fun _ e => ⟨e.judgment, e.lhs.der.sreg e.lhs.prog, e.rhs.der.sreg e.rhs.prog⟩) (𝟙 _)
    (fun S M e => iff_of_eq (congrArg₂
      (fun r s : Rgn S e.judgment.1 e.judgment.2 => M.as.2.interpL r.tr = M.as.2.interpL s.tr)
      (Ord.Iface.Der.rgn_sreg e.lhs.prog e.lhs.der) (Ord.Iface.Der.rgn_sreg e.rhs.prog e.rhs.der)))

/-- Erase strict regions to ordinary programs. The derivation is chosen by
Krishnaswami's R4. The choice makes the translation noncomputable. -/
noncomputable def eraseStrict : Inst.CoHom (strictRegion.inFamily b).inst (program.inFamily b).inst :=
  Semantics.comorphism _ _ (fun _ e => ⟨e.judgment, e.lhs.erase, e.rhs.erase⟩) (𝟙 _)
    (fun S M e => iff_of_eq (congrArg₂
      (fun r s : Rgn S e.judgment.1 e.judgment.2 => M.as.2.interpL r.tr = M.as.2.interpL s.tr)
      e.lhs.reg_erase e.rhs.reg_erase))

/-- Reordering the exact blocks preserves the denotation under signature change. -/
theorem reorder {S T : Sig} (f : S ⟶ T) {Γ L : Ctx S} (r s : Ord.SRgn S Γ L)
    (h : r.blocks.Reorder s.blocks) (M : ((strictRegion.inFamily b).room T).Mod) :
    ((strictRegion.inFamily b).room T).Sat M ⟨S, f, ⟨(Γ, L), r, s⟩⟩ :=
  (restrict f M.as.2).sound_lab (r.eqv_of_reorder s h)

/-- Krishnaswami's R3 in any target signature. No reachability of deleted
blocks is required. The selected blocks and the program are the same. -/
theorem dominance {S T : Sig} (f : S ⟶ T) {Γ L : Ctx S} {P : Ord.Iface S Γ L}
    (G : Ord.Prog P) {keep : Ord.Lab P.N → Prop}
    {D D' : P.KLab keep → Option (P.KLab keep)}
    (reach : ∀ n, (P.flowOn keep).Reach (some n))
    (h : Ord.Flow.Rooted D) (h' : Ord.Flow.Rooted D')
    (d : P.Der keep D Γ P.inpName L P.exitName none)
    (d' : P.Der keep D' Γ P.inpName L P.exitName none)
    (M : ((lexical.inFamily b).room T).Mod) :
    ((lexical.inFamily b).room T).Sat M ⟨S, f, ⟨(Γ, L), d.reg G, d'.reg G⟩⟩ :=
  (restrict f M.as.2).sound_lab (Ord.Iface.Der.reg_eqv reach h h' d d')

end Freyd

end Silmaril.SSA.CalculusInstitution
