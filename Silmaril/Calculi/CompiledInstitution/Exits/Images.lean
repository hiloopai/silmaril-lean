module

public import Silmaril.Calculi.CompiledInstitution.Exits.Thms

/-! Exact comparison of the numbered graph and strict tree images,
and the observational coverage of unrestricted lexical trees. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits

open CategoryTheory Logic.Institution CalculusInstitution
open _root_.SSA (Sig Ctx Rgn)
open _root_.SSA.Ord (SRgn WfProg)
open Calculi.SSABridge (recordRegion)

universe u
variable {S : Sig} {j : Interface S} {Γ K : Ctx S}

theorem graph_emit (g : WfProg S Γ K) :
    graph.emit (j := (Γ, K)) g = strictTree.emit (j := (Γ, K)) (g.der.sreg g.prog) :=
  congrArg (fun r : Rgn S Γ K => recordRegion r.tr) (_root_.SSA.Ord.Iface.Der.rgn_sreg g.prog g.der).symm

theorem erase_emit (r : SRgn S Γ K) :
    graph.emit (j := (Γ, K)) r.erase = strictTree.emit (j := (Γ, K)) r :=
  congrArg (fun q : Rgn S Γ K => recordRegion q.tr) r.reg_erase

theorem graph_image (S : Sig) (j : Interface S) : graph.image S j = strictTree.image S j := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩; exact ⟨_, (graph_emit g).symm⟩
  · rintro _ ⟨r, rfl⟩; exact ⟨_, erase_emit r⟩

theorem graph_subset (S : Sig) (j : Interface S) : graph.image S j ⊆ tree.image S j := by
  rintro _ ⟨g, rfl⟩
  exact ⟨graph.nest g, rfl⟩

/-- Widen admission from graphs to trees, keeping the literal region. -/
def includeGraph : Lowering graph.native tree.native :=
  ⟨id, fun r => ⟨r.val, graph_subset _ _ r.property⟩⟩

def inclusion : Inst.CoHom graph.target.{u}.inst tree.target.{u}.inst :=
  Semantics.comorphism _ _ includeGraph.equation (𝟙 _) (fun _ _ _ => Iff.rfl)

theorem nest_compile (g : Equation ordinary S) :
    includeGraph.equation S (graph.compile.equation S g) =
      tree.compile.equation S (programToRegion.equation S g) := rfl

/-- Identity on code whenever two presentations have the same image. -/
def imageEquations {P Q : Presentation} (h : ∀ S j, P.image S j = Q.image S j)
    (S : Sig) : Equation P.native S ≃ Equation Q.native S where
  toFun e := ⟨e.judgment, ⟨e.lhs.val, (h S _).subset e.lhs.property⟩,
    ⟨e.rhs.val, (h S _).subset e.rhs.property⟩⟩
  invFun e := ⟨e.judgment, ⟨e.lhs.val, (h S _).symm.subset e.lhs.property⟩,
    ⟨e.rhs.val, (h S _).symm.subset e.rhs.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def imageIso {P Q : Presentation} (h : ∀ S j, P.image S j = Q.image S j) :
    P.target.{u}.institution ≅ Q.target.{u}.institution :=
  IndexedProducts.equationIso _ _ (imageEquations h) (Iso.refl models) (fun _ _ _ => Iff.rfl)

noncomputable def graphStrict :
    (show CoIns from graph.quotient.{u}.inst) ≅ (show CoIns from strictTree.quotient.{u}.inst) :=
  IndexedProducts.coInsIso (graph.iso ≪≫ imageIso graph_image ≪≫ strictTree.iso.symm)

/-- A single flat program represents the lexical region in every model. -/
theorem flatten_returns (r : Rgn S Γ K) (M : Model.{u} S) :
    returns M Γ (graph.emit (j := (Γ, K)) r.strict.erase) =
      returns M Γ (tree.emit (j := (Γ, K)) r) := by
  rw [erase_emit]
  exact (tree.adequate (j := (Γ, K)) M r.strict.rgn r).mpr (M.interp.sound_lab r.strict_eqv)

theorem graph_represents (t : tree.image S j) :
    ∃ g : graph.image S j, ∀ M : Model.{u} S, returns M j.1 g.val = returns M j.1 t.val := by
  obtain ⟨r, hr⟩ := t.property
  rw [← hr]
  exact ⟨graph.side (tree.nest r).strict.erase, flatten_returns (tree.nest r)⟩

end Silmaril.SSA.CompiledInstitution.Exits
