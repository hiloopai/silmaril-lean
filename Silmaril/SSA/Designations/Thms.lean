module

public import Silmaril.SSA.KrishnaswamiBridge.Sig.EEqv.Thms
public import Silmaril.SSA.Krishnaswami9BA.Sig.Transport.Thms

/-!
# Transporting designated signatures

On the four-field API of Neel Krishnaswami's *ssa-v2* at `e62cbca4`,
characterize the possible target of an erased signature morphism.
The two pairs of fields are separate parameters in his B3′ revision.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designations

variable {S S' S'' : Sig}

/-- Image of the choice operation and the location, thread and lock sorts. -/
def image (h : Sig.Hom S S') (D : S.Des) : S'.Des :=
  ⟨h.flip D.flip, h.base D.loc, h.base D.tid, h.base D.lck⟩

@[simp] theorem image_id (D : S.Des) : image (Sig.Hom.id S) D = D := rfl

theorem image_comp (h : Sig.Hom S S') (g : Sig.Hom S' S'') (D : S.Des) :
    image (h.comp g) D = image g (image h D) := rfl

/-- The four choice laws transport to the computed designation. -/
def lift (h : Sig.Hom S S') (D : S.Des) :
    ESig.Hom (ESig.ofDes S D) (ESig.ofDes S' (image h D)) :=
  ESig.Hom.ofFlip h rfl rfl rfl rfl

@[simp] theorem lift_toHom (h : Sig.Hom S S') (D : S.Des) :
    (lift h D).toHom = h := rfl

private theorem flip_eq {F G : S.Flip} (h : F.op = G.op) : F = G := by
  cases F; cases G; cases h; rfl

/-- Every erased morphism has this target designation, whatever its axiom tables. -/
theorem target {E E' : ESig} (h : ESig.Hom E E') : image h.toHom E.des = E'.des := by
  have hf : h.toHom.flip E.flip = E'.flip := flip_eq h.flip_eq
  simp only [image, ESig.des, hf, h.loc_eq, h.tid_eq, h.lck_eq]

/-- For fixed erased signatures the axiom-preservation proof carries no further data. -/
theorem unique {E E' : ESig} {g k : ESig.Hom E E'} (h : g.toHom = k.toHom) : g = k := by
  cases g; cases k; cases h; rfl

/-- With exactly the four choice laws on both sides, the designation test is sufficient. -/
theorem lift_iff (h : Sig.Hom S S') (D : S.Des) (D' : S'.Des) :
    (∃ g : ESig.Hom (ESig.ofDes S D) (ESig.ofDes S' D'), g.toHom = h) ↔ image h D = D' := by
  constructor
  · rintro ⟨g, rfl⟩; exact target g
  · rintro rfl; exact ⟨lift h D, rfl⟩

end SSA.Designations
