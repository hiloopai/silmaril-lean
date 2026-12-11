module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Translation

@[expose] public section

/-! # Comparison with the pointed modal K institution -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

open CategoryTheory Institution
variable {S T U : Modal.Signature}

namespace Form

theorem lower_embed (p : Modal.Formula S) : (embed p).lower = p := by
  induction p <;> simp_all [lower, embed]

theorem lower_map (f : S ⟶ T) (p : Form S.Atom) : (p.map f).lower = p.lower.map f := by
  induction p <;> simp_all [lower, map, Modal.Formula.map]

theorem embed_map (f : S ⟶ T) (p : Modal.Formula S) : embed (p.map f) = (embed p).map f := by
  induction p <;> simp_all [embed, map, Modal.Formula.map]

theorem map_id (p : Form S.Atom) : p.map (𝟙 S) = p := by
  induction p <;> simp_all [map]; rfl

theorem map_comp (f : S ⟶ T) (g : T ⟶ U) (p : Form S.Atom) :
    p.map (f ≫ g) = (p.map f).map g := by
  induction p <;> simp_all [map]; rfl

theorem holds_lower (M : Modal.Model S) (p : Form S.Atom) (w : M.World) :
    p.lower.Holds M w ↔ p.holds M w :=
  Proofs.Logic.Isabelle.Logics.Modal0.holds_lower M p w

theorem holds_embed (M : Modal.Model S) (p : Modal.Formula S) (w : M.World) :
    (embed p).holds M w ↔ p.Holds M w := by
  rw [← holds_lower, lower_embed]

theorem holds_map (f : S ⟶ T) (M : Modal.Model T) (p : Form S.Atom) (w : M.World) :
    (p.map f).holds M w ↔ p.holds ((Modal.reduct f).obj M) w := by
  rw [← holds_lower, lower_map, Modal.Formula.holds_map]
  exact holds_lower _ _ _

theorem holds_hom {M N : Modal.Model S} (h : M ⟶ N) (p : Form S.Atom) (w : M.World) :
    p.holds M w ↔ p.holds N (h.map w) := by
  rw [← holds_lower, Modal.Formula.holds_hom h, holds_lower]

theorem holds_sequent (M : Modal.Model S) (L R : List (Form S.Atom)) (w : M.World) :
    (sequent L R).holds M w ↔ ((∀ p ∈ L, p.holds M w) → ∃ q ∈ R, q.holds M w) :=
  Proofs.Logic.Isabelle.Logics.Modal0.holds_sequent M L R w

end Form

/-- The full propositional syntax on the existing pointed models and bounded morphisms. -/
def pointed : Inst where
  Sign := Modal.Signature
  I :=
    { obj S := ⟨Form S.Atom, Cat.of (Modal.Model S), fun M p => p.holds M M.point⟩
      map f := ⟨Form.map f, Modal.reduct f, fun M p => p.holds_map f M M.point⟩
      map_id _ := Room.hom_ext (funext Form.map_id) rfl
      map_comp f g := Room.hom_ext (funext (Form.map_comp f g)) rfl }

def toK : Inst.CoHom pointed Modal.inst where
  Φ := 𝟭 _
  ρ :=
    { app _ := ⟨Form.lower, 𝟭 _, fun M p => Form.holds_lower M p M.point⟩
      naturality _ _ f := Room.hom_ext (funext (Form.lower_map f)) rfl }

def fromK : Inst.CoHom Modal.inst pointed where
  Φ := 𝟭 _
  ρ :=
    { app _ := ⟨Form.embed, 𝟭 _, fun M p => Form.holds_embed M p M.point⟩
      naturality _ _ f := Room.hom_ext (funext (Form.embed_map f)) rfl }

/-- One composite is the identity. The other expands the extra connectives. -/
theorem retraction : fromK.comp toK = Inst.CoHom.id Modal.inst := by
  refine Inst.CoHom.ext rfl ?_
  apply NatTrans.ext; funext S
  refine Room.hom_ext ?_ rfl; exact funext (Form.lower_embed (S := S))

end Silmaril.Logic.Isabelle.Logics.Modal0
