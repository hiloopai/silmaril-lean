module

public import Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
import all Silmaril.Logic.Lem.Library.Standard.Numeral.Defs

public section
namespace Silmaril.Logic.Lem.Library.Standard.Numeral.Proofs
open Core Elaboration
variable {t : Surface.Target} {ss : Sources}

private theorem from_eq (d : Standard.Linked t ss) (ref : Shallow.Value d.development op.key op.scheme)
    (key : ref.key = op.key) (ok : d.development.files.jobs.any publishes) (τ : TyEnv 0) :
    cast (congrArg (fun D => @Val _ D τ op.scheme.body) d.prepared.scalars.eq_types.symm)
      (ref.apply τ) = op.meaning d.prepared.types τ := by
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp ok <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact Library.Adapter.standardShallow (e := op) d mem scope ref key τ

private theorem numeral_value {D B : TypeModel} (e : D = Library.Scalar.types B)
    (w : World) (hd : w.types = D) (i : Library.Adapter.Imports B w (hd.trans e)) (τ : TyEnv 0)
    (f : @Val _ D τ op.scheme.body)
    (hf : cast (congrArg (fun T => @Val _ T τ op.scheme.body) e) f = op.meaning B τ)
    (δ : TyEnv 0) (ρ : @Env _ _ D δ ctx) (k : Nat) :
    letI := Library.Scalar.types B
    let u := (Library.Scalar.payload (Γ := ctx) k).map i.scalar.hom
    f (@Term.eval _ D _ (w.runtimeAt hd) δ _ _ _ u ρ) = k := by
  cases e
  let _ := Library.Scalar.types B
  dsimp only
  change f = id at hf
  rw [hf, i.scalar.eval]
  rfl

theorem number_eq (d : Standard.Linked t ss) (ref : Shallow.Value d.development op.key op.scheme)
    (key : ref.key = op.key) (ok : d.development.files.jobs.any publishes)
    (pre : Prefix d) (τ δ : TyEnv 0) (k : Nat) :
    number d ref pre τ δ k = k :=
  numeral_value d.prepared.scalars.eq_types.symm _ _ (lib d pre) τ _ (from_eq d ref key ok τ) δ _ k

end Silmaril.Logic.Lem.Library.Standard.Numeral.Proofs
