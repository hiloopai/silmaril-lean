module

public import Silmaril.Logic.Institution.AxiomFamily.Labelled.Defs
public import Silmaril.Logic.Institution.Grothendieck.Basic

@[expose] public section

/-! # From a signature carrying axioms to a theory requiring those declarations -/

namespace Silmaril.Logic.Institution.AxiomFamily

open CategoryTheory

universe m n

variable {Sign : Type} [Category.{0} Sign] (I : Sign ⥤ Room.{0, m, n})

/-- Read a global family at the selected signature. -/
def localPresentation : IndexedCoInst.FlatSig (family I) ⥤ Presentation I where
  obj X := (presentation I X.base).obj X.fiber
  map {X Y} f := ⟨f.fiber, fun _ h => Y.base.map f.fiber (f.base.le X.fiber h)⟩
  map_id _ := rfl
  map_comp f g := Presentation.hom_ext (Category.id_comp (f.fiber ≫ g.fiber))

theorem flat_map {X Y : IndexedCoInst.FlatSig (family I)} (f : X ⟶ Y) :
    (IndexedCoInst.flat (family I)).map f =
      (localPresentation I ⋙ Theory.ofPresentation I ⋙ Theory.institution I).map f := by
  let F := Theory.ofPresentation I ⋙ Theory.institution I
  exact (F.map_comp ((inclusion I f.base.le).app X.fiber) ((presentation I Y.base).map f.fiber)).symm.trans
    (congrArg F.map (Presentation.hom_ext (Category.id_comp f.fiber)))

/-- The total institution factors through the usual institution of theories. -/
theorem flat_eq :
    IndexedCoInst.flat (family I) =
      localPresentation I ⋙ Theory.ofPresentation I ⋙ Theory.institution I :=
  Functor.ext (fun _ => rfl) fun _ _ f => flat_map I f

namespace Labelled

/-- Requiring A allows every compatible label above A, including A itself. -/
def requirement (S : Sign) (A : AxiomFamily I) : Theory (rooms I) :=
  (Theory.ofPresentation (rooms I)).obj ⟨S, {Sum.inr A}⟩

theorem requirement_iff (S : Sign) (A : AxiomFamily I) (M : Model I S) :
    Theory.modelsProperty (requirement I S A).sentences M ↔ A ≤ label I M :=
  ⟨fun h => h _ ((room I S).subset_closure _ (Set.mem_singleton _)),
   fun h _ hp => hp M (fun _ e => e.symm ▸ h)⟩

/-- A stronger requirement entails the weaker one after signature translation. -/
def require : IndexedCoInst.FlatSig (family I) ⥤ Theory (rooms I) where
  obj X := requirement I X.fiber X.base
  map {_ Y} f := Theory.homMk f.fiber fun φ h M hm =>
    ((corridor I f.fiber).sat M φ).mpr
      (h _ (fun _ e => e.symm ▸ f.base.le.trans (hm (Sum.inr Y.base) rfl)))
  map_id _ := rfl
  map_comp f g := Theory.hom_ext (Category.id_comp (f.fiber ≫ g.fiber))

/-- Remove the label, using the lower bound to recover the required axiom proofs. -/
def untag (S : Sign) (A : AxiomFamily I) :
    (requirement I S A).Models ⥤ ((institution I A).obj S).Mod :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ underlying I S) (fun M =>
    (model I A S M.obj.obj.2 (fun φ hp => M.obj.property φ
      ((requirement_iff I S A M.obj).mp M.property S hp))).property)

def encoding (S : Sign) (A : AxiomFamily I) :
    (institution I A).obj S ⟶ Theory.room (rooms I) (requirement I S A) :=
  ⟨Sum.inl, untag I S A, fun _ _ => Iff.rfl⟩

/-- The target signature is a theory of the labelled institution. -/
def fromTotal : Inst.SimpleTheoroidalCoHom (IndexedCoInst.flatInst (family I)) (inst I) where
  Φ := require I
  ρ :=
    { app X := encoding I X.fiber X.base
      naturality X Y f := by
        change (IndexedCoInst.flat (family I)).map f ≫ _ = _
        rw [flat_map I f]
        exact Room.hom_ext rfl rfl }

end Labelled
end Silmaril.Logic.Institution.AxiomFamily
