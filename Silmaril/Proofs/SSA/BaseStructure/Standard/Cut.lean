module

public import Silmaril.Proofs.SSA.BaseStructure.Standard.Erase

/-!
# Exact effects for stoup substitution

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable {m n : Mode} {l k j : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {M : LTyR (Std.model 𝔸) Γ k} {K : LTyR (Std.model 𝔸) Γ j}
  {P : Assn (Std.model 𝔸) Γ} {ε ε' : Fx} {t t' : RTm (Std.model 𝔸) Γ l (.lab k)}

private theorem insert_erased (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab n L t M)) :
    On Sg (HeapTypicality.effects 𝔸) NoReplace (.lab n L t (M.seq .none)) :=
  regular_insert (.narrowLab (by unfold Regular; decide) (erase_lab ht) (SubD.seq L .none)) trivial

/-- The receiving derivation excludes read-only invariance only on the active stoup.
The inserted typing may use replacement and equality to change effects. -/
theorem ssubst_reg {r : RTm (Std.model 𝔸) Γ k .reg}
    (hr : Scoped Sg (HeapTypicality.effects 𝔸) True (.reg m M r P ε)) (hm : Mode.Below n m)
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab n L t M)) :
    Der Sg (HeapTypicality.effects 𝔸) (.reg n L (r.ssubst t) P ε) := by
  obtain ⟨s⟩ := heap_structural 𝔸
  have h := BaseStructure.ssubst_reg s.values s.frame s.sequencing s.represents
    (.thenReg trivial hr Fx.none) hm (insert_erased ht)
  have hl := Der.sletReg (toMode_lab (toDer ht) (Mode.Below.part _))
    (toMode_reg (scoped_der hr) (Mode.Below.part _))
  exact .eqEffectReg h (.symmReg (.stoupBetaReg hl (toMode_reg h (Mode.Below.part _)))) hl

/-- Label substitution keeps the full output type in either mode. -/
theorem ssubst_lab {u : RTm (Std.model 𝔸) Γ k (.lab j)}
    (hu : Scoped Sg (HeapTypicality.effects 𝔸) True (.lab m M u K)) (hm : Mode.Below n m)
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab n L t M)) :
    Der Sg (HeapTypicality.effects 𝔸) (.lab n L (u.ssubst t) K) := by
  obtain ⟨s⟩ := heap_structural 𝔸
  have h := BaseStructure.ssubst_lab s.values s.frame s.sequencing s.represents
    (.thenLab trivial hu Fx.none) hm (insert_erased ht)
  have hl := Der.sletLab (toMode_lab (toDer ht) (Mode.Below.part _))
    (toMode_lab (scoped_der hu) (Mode.Below.part _))
  have he : (K.seq .none).set .none = K.set .none := by rw [seq_none, LTyR.set_set]
  have eq := Der.stoupBetaLab (.subLab hl (SubD.seq K .none)) (toMode_lab h (Mode.Below.part _))
  exact .eqEffectLab h he (.effEqLab (.symmLab eq) rfl he) hl

/-- Region equations under stoup substitution. The equations can use every rule. -/
theorem ssubst_eqReg {r r' : RTm (Std.model 𝔸) Γ k .reg}
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t M))
    (ht' : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t' M))
    (hr : Scoped Sg (HeapTypicality.effects 𝔸) True (.reg .part M r P ε))
    (hr' : Scoped Sg (HeapTypicality.effects 𝔸) True (.reg .part M r' P ε'))
    (et : Der Sg (HeapTypicality.effects 𝔸) (.eqLab L t t' M))
    (er : Der Sg (HeapTypicality.effects 𝔸) (.eqReg M r r' P)) :
    Der Sg (HeapTypicality.effects 𝔸) (.eqReg L (r.ssubst t) (r'.ssubst t') P) :=
  .transReg (.symmReg (.stoupBetaReg (.sletReg (toDer ht) (scoped_der hr))
      (ssubst_reg hr (Mode.Below.refl _) ht)))
    (.transReg (.congSletReg et er) (.stoupBetaReg (.sletReg (toDer ht') (scoped_der hr'))
      (ssubst_reg hr' (Mode.Below.refl _) ht')))

/-- Label equations under stoup substitution with the same four typing premises. -/
theorem ssubst_eqLab {u u' : RTm (Std.model 𝔸) Γ k (.lab j)}
    (ht : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t M))
    (ht' : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab .part L t' M))
    (hu : Scoped Sg (HeapTypicality.effects 𝔸) True (.lab .part M u K))
    (hu' : Scoped Sg (HeapTypicality.effects 𝔸) True (.lab .part M u' K))
    (et : Der Sg (HeapTypicality.effects 𝔸) (.eqLab L t t' M))
    (eu : Der Sg (HeapTypicality.effects 𝔸) (.eqLab M u u' K)) :
    Der Sg (HeapTypicality.effects 𝔸) (.eqLab L (u.ssubst t) (u'.ssubst t') K) :=
  .transLab (.symmLab (.stoupBetaLab (.sletLab (toDer ht) (scoped_der hu))
      (ssubst_lab hu (Mode.Below.refl _) ht)))
    (.transLab (.congSletLab et eu) (.stoupBetaLab (.sletLab (toDer ht') (scoped_der hu'))
      (ssubst_lab hu' (Mode.Below.refl _) ht')))

end SSA.BaseStructure.Standard.Proofs
