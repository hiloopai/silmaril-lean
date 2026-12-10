module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Adapter
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Extensionality
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Isabelle
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Basic.Slots

/-! # Realizing a retained structural equality instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Basic

open Core
open Library.Basic (Op)
open HOLLight (Eval HasType)

universe u
variable {v : Elaboration.Frame} {n k : Nat} {l : Lem.ToHOL.Layout n}
  {b : Lem.ToHOL.Binding v.frag l} {δ : TyEnv n} {Q : Isabelle.Pure.Model.{u} l.sign}
  {c : v.frag.Const Op.structural.scheme} {σ : Fin 1 → Ty n}
  (hr : b.refs[k]? = some ⟨Op.structural.scheme, c, σ⟩)

include hr in
theorem slotType : HasType l.sig [] (.const (.user k [])) (cmpTy (ty l.types (σ 0))) :=
  (Lem.ToHOL.Represents.global (Γ := Fin.elim0) hr).typed (.empty fun i => i.elim0)

variable (h : Op.structural.Realized v) (found : v.lookup Op.structural.key = some ⟨_, c⟩)

include h found in
/-- Representation of the other globals suffices. The comparator itself
need not occur in the binding. -/
theorem encoded_eq {N : HOLLight.Model.{u} l.sig} (R : Lem.ToHOL.Representation b v.runtime δ N)
    (ρ : HOLLight.TypeValuation.{u}) (cover : Lem.ToHOL.Covers l.types (Library.Basic.cmpTy (σ 0))) :
    letI := v.types
    let r : Ref v.frag n := ⟨Op.structural.scheme, c, σ⟩
    R.encode ρ cover (r.eval v.runtime δ) = HOLLight.Carrier.eq (HOLLight.Value N ρ (ty l.types (σ 0))) :=
  Proofs.encoded R ρ cover _ (atSymbol h found (fun j => @Ty.denote _ v.types δ (σ j)))

include h found in
/-- Check an independent interpretation, one slot at a time. No
assumption about the other constants or the judgment map is needed. -/
theorem equation_iff (e : Lem.ToHOL.AtomEquiv v.types l δ Q.object)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv Q.object ρ) (π : Nat → Prop) :
    letI := v.types
    let r : Ref v.frag n := ⟨Op.structural.scheme, c, σ⟩
    Isabelle.Pure.Holds Q ρ ν π .empty (equation (S := l.sign) (slotType hr)).val ↔
      HOLLight.ConstEval Q.object ρ (.user k []) (ty l.types r.type)
        (e.encode ρ _ (b.covers (List.mem_of_getElem? hr)) (r.eval v.runtime δ)) := by
  have op := installed_eval c σ h found e ρ ν .empty (b.covers (List.mem_of_getElem? hr))
  exact (exists_congr fun _ => and_comm).trans (HOLLight.Holds.equal_iff.symm.trans
    (Standard.VerifiedTargets.slot_iff k op))

include h found in
/-- In any representing model the entire Pure equation follows.
The induced model therefore realizes all such premises simultaneously. -/
theorem equation_valid (R : Lem.ToHOL.Representation b v.runtime δ Q.object) :
    Isabelle.Pure.Valid Q (equation (S := l.sign) (slotType hr)) := by
  intro ρ ν π
  have eqn := encoded_eq (σ := σ) h found R ρ (b.covers (List.mem_of_getElem? hr))
  exact ⟨_, eqn.symm ▸ Eval.const _ (.eq (slotType hr).wf.1), Eval.const _ (R.slot ρ hr)⟩

variable (only : b.refs = [⟨Op.structural.scheme, c, σ⟩])

include only in
theorem firstRef : b.refs[0]? = some ⟨Op.structural.scheme, c, σ⟩ := by rw [only]; rfl

include h found in
/-- With bijections on the ground carriers, this one-slot frame admits
a representation exactly when the Pure equation is valid. -/
theorem representation_iff (e : Lem.ToHOL.AtomEquiv v.types l δ Q.object) :
    Nonempty (Lem.ToHOL.Representation b v.runtime δ Q.object) ↔
      Isabelle.Pure.Valid Q (equation (S := l.sign) (slotType (firstRef only))) :=
  ⟨fun ⟨R⟩ => equation_valid (firstRef only) h found R, fun law => ⟨Proofs.one e only fun ρ =>
    let ν : HOLLight.FreeEnv Q.object ρ := fun _ A => Classical.choice (HOLLight.Value Q.object ρ A).property
    (equation_iff (firstRef only) h found e ρ ν (fun _ => False)).mp (law ρ ν _)⟩⟩

variable {a z : Ty n}
  (useFn : b.refs[k]? = some ⟨Op.structural.scheme, c, fun _ => .arr a z⟩)
  {N : HOLLight.Model.{u} l.sig}

include h found useFn in
/-- Interpret the proof in a representing model. Its only global
premise follows from the resolved equality instance. -/
theorem ext_valid (R : Lem.ToHOL.Representation b v.runtime δ N) :
    ∀ ρ ν π, Isabelle.Pure.Holds (Isabelle.HOL.expand (S := l.sign) N) ρ ν π .empty
      (extWith (ty l.types a) (ty l.types z) (.const (.user k []))) :=
  fun ρ ν π => (extProof (S := l.sign) (slotType useFn)).derives.sound _
    (fun φ p => p.elim (Isabelle.HOL.Native.expand_models N φ)
      (fun e => Set.mem_singleton_iff.mp e ▸ equation_valid useFn h found R)) ρ ν π _ (by simp)

include h found useFn in
/-- Transfer the conclusion back to this very instance. There is a
representing model for every assignment and no additional axiom. -/
theorem of_pointwise (δ : TyEnv n) (f g : @Val _ v.types δ (.arr a z)) (pw : ∀ x, f x = g x) :
    v.runtime _ c (fun _ => @Ty.denote _ v.types δ (.arr a z)) f g = true :=
  let R := b.representation v.runtime δ
  Proofs.transferExt R useFn (ext_valid h found useFn R) pw

end Silmaril.Logic.Lem.ToIsabelle.Basic
