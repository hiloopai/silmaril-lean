module

public import Silmaril.SSA.Refinement.UniformSwap.Typed.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Typed

/-!
# Exact source-only criteria for typed SC feedback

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

variable (pure : h.Pure) (hs : CValidLab L s K)
  (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
  (hh : CValidLab M' h M) (eq : UniformDer.Square (EqSem.pool T he hi hw hl) K M M' t t' h)

include he hi hw hl pure hs ht ht' hh eq

/-- A source input and a fixed good observer isolating one private
atom are the exact obstruction to the heterogeneous loop equation. -/
theorem feedback_iff_no_isolation :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔ ¬ IsolatedInput M (.fix s t) h :=
  ⟨fun e => Proofs.no_isolation he hi hw hl pure hs ht ht' hh eq
    (Proofs.swaps_of_feedback he hi hw hl pure hs ht ht' hh eq e),
    Proofs.feedback he hi hw hl pure hs ht ht' hh eq⟩

/-- Equivalently, compare a single source label at entries differing
by one swap. Only the map's support at the first entry matters. -/
theorem feedback_iff_swaps :
    CEqLab (EqSem.pool T he hi hw hl) L (.fix s t) (h.ssubst (.fix s t')) M ↔ PrivateSwaps M (.fix s t) h :=
  ⟨Proofs.swaps_of_feedback he hi hw hl pure hs ht ht' hh eq,
    fun sw => Proofs.feedback he hi hw hl pure hs ht ht' hh eq
      (Proofs.no_isolation he hi hw hl pure hs ht ht' hh eq sw)⟩

/-- No finite test distinguishes admitted inputs at the same part
and image. This requires neither uniformity nor non-isolation. -/
theorem finite_fiber {γ : I.env Γ} {x y : I.lab m} {q : LPart A W T.Fml}
    (hx : q ∈ M.at γ x) (hy : q ∈ M.at γ y) (same : h.den γ x = h.den γ y)
    {D : Finset A} (dx : supp γ ∪ supp x ⊆ D) (dy : supp γ ∪ supp y ⊆ D) (dp : supp q.1 ⊆ D) :
    ShowsFinS I.Mt T.sem (fun _ => ∅) D ((CTm.fix s t).den γ x) ((CTm.fix s t).den γ y) q.1
    := Proofs.finite_fiber he hi hw hl pure hs ht ht' hh eq hx hy same dx dy dp

end SSA.Designated.Ref.UniformSwap
