module

import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
import Silmaril.Logic.Lem.Sugar.Adapter.Standard
meta import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
meta import Silmaril.Logic.Lem.Sugar.Adapter.Standard

/-! The pinned collection examples use a single ground numeral interpretation.
This fixture admits a numeral only at an independently determined nat type. -/

open Silmaril.Logic.Lem Core Elaboration

private abbrev carriers := TypeModel.unit.bind Sugar.Sets.head Sugar.Sets.meaning

private inductive Natural (f : Frame) {n d : Nat} (Γ : Ctx n d) :
    Surface.ExprNode → (a : Ty n) → Term f.frag Γ a → Prop where
  | numeral {raw k t} : (∀ δ ρ, @Term.eval _ f.types _ f.runtime δ _ _ _ t ρ = k) →
      Natural f Γ (.lit (.num raw k)) .nat t

private def literals (target : Surface.Target) : Rules where
  target
  expression f _ _ _ Γ := Natural f Γ

private def numbers {D : TypeModel} (target : Surface.Target) : Elaboration.Adapter (literals target) D :=
  fun _ c => {
    expression w hr _ ns ps _ ls Γ src hint :=
      match src, hint with
      | ⟨_, .lit (.num raw k)⟩, some .nat =>
        let _ := w.types
        let i := w.dataIncludes hr rfl
        let t : Term _ Γ .nat := (Data.numeral k).map i.hom
        have h : Natural w.frame Γ (.lit (.num raw k)) .nat t :=
          .numeral fun δ ρ => (i.eval δ (Data.numeral k) ρ).trans rfl
        some (.ok ⟨.nat, Checked.adapt t hr (c.rules.2.1 _ ns ps ls _ _ _ _ h)⟩)
      | _, _ => none }

private def probes {r inputs} (d : DevelopmentWith r carriers inputs) : Check (List (List Bool)) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let _ := carriers
  let M : Model d.world.frag := d.world.runtimeAt d.files.extension.types_eq
  [52,54,55,56].mapM fun (n : Nat) => do
    let e ← d.exported ⟨name "Sample", [name ("test" ++ toString n)]⟩ (Sugar.Sets.ty .nat)
    let p : Nat → Bool := cast (Sugar.Sets.carrier (Sugar.Sets.realizes_bind TypeModel.unit) Fin.elim0 .nat)
      (e.term.value M Fin.elim0)
    return [0,1,2,3].map p

-- The second unrestricted binder in test58 has no use that fixes its type.
private def profile : Sugar.Adapter.Profile where
  hints _ _ src x :=
    match src.val with
    | .quant false [.name _, .name unused] _ => if x == unused then some .bool else none
    | _ => none

private def check (target : Surface.Target) (source : String) : Bool :=
  let c := Sugar.Adapter.standard target (Sugar.Sets.realizes_bind TypeModel.unit) profile
  let hooks := ((numbers target).combine c rfl).hooks
  let results := (linkSourcesWith _ _ hooks [("sample.lem", source)]).bind fun d =>
    (probes d.development).map fun sets => (d.development.claims.map Claim.run, sets)
  let one := [false,true,false,false]
  let both := [false,true,true,false]
  results.toOption == some ([true,true,true,false,true,false,false,true,true,true,true,true], [both,one,one,both])

private def readBlocks {r D inputs} (d : DevelopmentWith r D inputs) : Check (List (List Nat)) := do
  let name := fun s => ({span := default, val := s} : Surface.Name)
  let _ := d.world.types
  ["first","second","third"].mapM fun key => do
    let e ← d.exported ⟨name "Blocks", [name key]⟩ (.list .nat)
    return e.term.value d.world.runtime Fin.elim0

private def blocks (target : Surface.Target) (source : String) : Check (List (List Nat)) :=
  let inputs := [("blocks.lem", source), ("pervasives_extra.lem", "type maybe 'a = Nothing | Just of 'a")]
  (parseSources inputs).bind fun files =>
    (Datatype.Adapter.prepareOver target carriers files [Sugar.Sets.head]).bind fun p =>
      have h : Sugar.Sets.Realizes p.plan.types :=
        (p.agrees Sugar.Sets.head (by simp)).trans (Sugar.Sets.realizes_bind TypeModel.unit)
      let types := p.plan.withPatterns target
      let hooks := (((numbers target).combine types rfl).combine (Sugar.Adapter.standard target h) rfl).hooks
      (linkFilesWith _ _ hooks files).bind readBlocks
