module

public import Silmaril.SSA.RunEffects.DetSeq.Bind.Thms
public import Silmaril.SSA.RunEffects.DetSeq.Heap.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.RunJudgments.Sequence.Thms
import Silmaril.Proofs.SSA.RunEffects.DetSeq.Typed

/-!
# Deterministic sequencing in the standard SC model

**Neel Krishnaswami** defined `SSA.SC.DetSeq` in *ssa-v2*,
`lean/SSA/SC/Conc/EffOrderGen.lean` at
`d3fc7e26a9140566dfc09284fab29b798806d60e`. Silmaril proves it by
replaying one terminating path. See `docs/ssa/ssa-v2/deterministic-sequencing.md`.
-/

public section

namespace SSA.RunEffects.DetSeq

open Nom Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A B W} {T : ThrModel I.toInterpretation N}

/-- The path proof uses the continuation at the very reservation of the
admitted exit. The author's premise also covers smaller reservations. -/
theorem of_replayable (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (replay : Replayable I.Mt) : SSA.SC.DetSeq T :=
  fun hd sub hp hc hu next hv => bind_replayable hw hm he hi T.sem_smul h0 replay
    (hd.mono (Finset.coe_subset.mpr sub)) hp hc hu (fun K z r sk hz hr h => next K z r sk
      (Tree.supports_ret_iff.mpr ((supp_supports z).mono (Finset.coe_subset.mpr hz))) hr ⟨K, subset_rfl, h⟩) hv

/-- Every nominal intermediate and final result type is allowed. -/
theorem standard : SSA.SC.DetSeq (thr A) :=
  of_replayable Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    (Model.mt_equivariant SSA.Std.equivariantD16) (Model.mt_noInvent SSA.Std.noInventD16 Heap.w1)
    mt_not_blocked standard_replayable

section Typed

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

include he hi hw hl

/-- Validity of the prefix and admitted tails supplies composite validity for the
author's sequencing rule. Only the determinacy tag requires a model law. -/
theorem bindLaw {π : Pred} (det : π = .det → SSA.SC.DetSeq T) : Judgment.BindLaw T π :=
  Proofs.bindLaw he hi hw hl det

variable (det : SSA.SC.DetSeq T) {μ : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}

include det

/-- In either safety mode, feed the region's exits to a typed label. -/
theorem sletReg {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ k .reg}
    (ht : Reserved.Lab μ L t M) (hr : Reserved.Reg μ M r P δ) :
    Reserved.Reg μ L (.slet t r) P δ :=
  Proofs.sletReg he hi hw hl det ht hr

/-- Label composition preserves the promise at each input separately. -/
theorem sletLab {j : S.LTy} {K : LTyR T.parts Γ j} {s : CTm T Γ ξ k (.lab j)}
    (ht : Reserved.Lab μ L t M) (hs : Reserved.Lab μ M s K) :
    Reserved.Lab μ L (.slet t s) K :=
  Proofs.sletLab he hi hw hl det ht hs

end Typed

/-- All three promises compose on the standard heap. -/
theorem standard_bindLaw (π : Pred) : Judgment.BindLaw (thr A) π :=
  bindLaw SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 (fun _ => standard)

end SSA.RunEffects.DetSeq
