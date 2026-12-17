module

public import Silmaril.SSA.RunEffects.DetClosure.Basic.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Thms

/-! The reservation changes for Krishnaswami's original DetSeq and DetLoop laws. -/

public section

namespace SSA.RunEffects.DetClosure.Proofs

open Nom SepAlg Designated Designated.Ref
open scoped ProdAlg

variable {N W : Type} [DecidableEq N] [Infinite N] {S : Sig} {B : S.BaseDes} {H : S.ThrDes}
  [NomSepAlg N W] {I : Model N B W} {T : ThrModel I.toInterpretation H}

theorem single_closed (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T) :
    Closed I.Mt T.sem (Pool.DetR I.Mt T.sem) where
  single h := h
  lower := by
    intro X _ D K p c d _ le hd
    exact ((hd.of_le le).mono (Finset.subset_union_right (s₁ := D))).forget
  bind := by
    intro X Z _ _ K sd p v k Mid hk sk hv hd next valid
    -- Reserve the part, even when the comparison only supports the trees.
    have sub : K ⊆ K ∪ supp p := Finset.subset_union_left
    apply Pool.DetR.forget (s := supp p)
    refine seq hk (sk.trans sub) Finset.subset_union_right (hv.mono sub) (hd.mono sub)
      ?_ (valid.mono sub)
    -- Mid can admit the result later. Get its witness there and forget the extra names.
    rintro L z r hL hz hr ⟨U, lu, mem⟩
    have tail := next U z r ((sub.trans hL).trans lu) (supports_mono lu hz) (hr.trans lu) mem
    exact (tail.mono (Finset.subset_union_right (s₁ := L))).forget
  dagger := by
    intro X A _ _ K sd p b J a hb sk grow hv hd mem _
    -- Support of the loop need not imply support of the entry.
    have sub : K ⊆ K ∪ supp a := Finset.subset_union_left
    apply Pool.DetR.forget (s := supp a)
    exact loop (fun _ _ h => grow h) hb hv hd (sk.trans sub)
      (Machine.supports_ret_of_supp Finset.subset_union_right) (grow sub mem)

end SSA.RunEffects.DetClosure.Proofs
