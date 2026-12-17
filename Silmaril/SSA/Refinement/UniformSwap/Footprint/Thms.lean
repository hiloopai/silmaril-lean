module

public import Silmaril.SSA.Refinement.UniformSwap.Footprint.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Footprint

/-!
# The finite set of critical source names

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

variable {u : CTm T Γ ξ l (.lab m)} {γ : I.env Γ} {x : I.lab m} {p : Part A W T.Fml} {a : A}

theorem mem_critical :
    a ∈ critical u γ x p ↔ a ∈ supp x ∧ a ∉ supp γ ∪ supp p ∧
      Pool.UniformSwap.Isolates I.Mt T.sem (u.den γ) (supp γ) x p a :=
  Proofs.mem_critical

theorem retains_iff : Retains M u h ↔ ¬ IsolatedInput M u h :=
  Proofs.retains_iff

include he hw in
/-- Any finite nominal support of the source tree bounds the
critical set. This bound requires neither a typing nor a square. -/
theorem critical_subset (C : Finset A) (hC : Supports (↑C : Set A) (u.den γ x)) :
    critical u γ x p ⊆ C := Proofs.critical_subset he hw C hC

/-- The name-preserving guard of the original rule suffices. -/
theorem retains_of_keeps (keeps : h.KeepsNames M) : Retains M u h :=
  Proofs.retains_of_keeps keeps

include he hi hw hl in
/-- The precise set of input names that the map must retain depends
on the full source label, entry and part alone. -/
theorem feedback_iff_retains (pure : h.Pure) (hs : CValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h) :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔ Retains M (.fix s t) h :=
  (feedback_iff_no_isolation he hi hw hl pure hs ht ht' hh eq).trans retains_iff.symm

end SSA.Designated.Ref.UniformSwap
