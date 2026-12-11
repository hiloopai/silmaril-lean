module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
open Core Elaboration Reconstruction
variable {A : Assignment} {w : World} {t : Surface.Target} {text : String} {n : Nat} {a : Ty n}

theorem available : (assign? A w t text a).isSome ↔ Nonempty (Assigned A w t text a) := by
  constructor
  · intro h; exact ⟨(assign? A w t text a).get h⟩
  · rintro ⟨⟨r, h, eq⟩⟩
    unfold assign?
    split <;> simp_all

theorem unique (x y : Assigned A w t text a) : x = y := by
  obtain ⟨r, h, _⟩ := x
  obtain ⟨u, g, _⟩ := y
  cases Option.some.inj (h.symm.trans g)
  rfl

variable {ps : List String} {D : TypeModel}

theorem realizes (M : @Model D w.frag) (δ : TyEnv ps.length) :
    letI := D
    Expression.Realizes (X := Quoted A w t ps) M δ Quoted.code (fun _ _ => True) (Quoted.meaning M δ) := by
  intro q n qs op cs _
  cases op with
  | token b =>
    obtain ⟨r, _, eq⟩ := b
    cases eq
    rfl

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
