module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Corridors
public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Results
import Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.Transport

/-!
# Model arrows for the provable MLIR fragments of λ_lab and SSA

`Form.institutions` uses the original discrete MLIR institution.
`Form.observableIso` retains all sort maps preserving definable results,
equivalently all maps transporting native relational answers.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Relational.Form

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.MLIR.Institution (Model)

variable (b : Form) {S T : Vocabulary} {M N : Model S}

theorem transports_iff (f : Observable.Maps M N) : b.Transports f ↔ Observable.Commutes f :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Relational.transports_iff b f

def observableRoom (S : Vocabulary) : Room.{0,0,1} where
  Sen := b.Sentence S
  Mod := Cat.of (Packed S)
  Sat M := b.Holds M.unpack

noncomputable def observableComparison (S : Vocabulary) :
    Observable.institution.obj S ≅ b.observableRoom S :=
  Silmaril.SSA.IndexedProducts.roomIso (b.sentences S) (Iso.refl _) (fun M => b.satisfaction M.unpack)

noncomputable def observableInstitution : Vocabulary ⥤ Room.{0,0,1} where
  obj := b.observableRoom
  map {S T} f := (b.observableComparison S).inv ≫ Observable.institution.map f ≫
    (b.observableComparison T).hom
  map_id _ := by simp
  map_comp _ _ := by simp [Category.assoc]

theorem observable_reduct (f : S ⟶ T) : (b.observableInstitution.map f).mod = Observable.reduct f := rfl

noncomputable def observableIso : Observable.institution ≅ b.observableInstitution :=
  NatIso.ofComponents b.observableComparison (fun f => by
    change _ ≫ _ = _ ≫ (b.observableComparison _).inv ≫ _ ≫ _
    exact ((b.observableComparison _).hom_inv_id_assoc _).symm)

/-- Direct comparison with λSSA, retaining the non-discrete model arrows. -/
noncomputable def observableNative (c : Presentation) :
    b.observableInstitution ≅ Observable.nativeInstitution c :=
  b.observableIso.symm ≪≫ Observable.iso c

end SSA.Indexed.MLIR.Regions.Relational.Form
