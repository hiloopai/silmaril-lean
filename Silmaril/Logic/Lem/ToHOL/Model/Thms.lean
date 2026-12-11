module

public import Silmaril.Logic.Lem.ToHOL.Model.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Model

/-! # Standard HOL models induced by linked declarations -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {F G H : Fragment} {n k : Nat} {l : Layout n}

namespace Binding

theorem ext {b b' : Binding F l} (h : b.refs = b'.refs) : b = b' := by
  cases b; cases b'; cases h; rfl

variable (b : Binding F l)

theorem map_id : b.map (Hom.id F) = b := by
  apply ext
  exact List.map_id _

theorem map_comp (f : Hom F G) (g : Hom G H) :
    b.map (Hom.comp f g) = (b.map f).map g := by
  apply ext
  simp only [map, List.map_map]
  rfl

variable {tm : TypeModel}

theorem model_map (f : Hom F G) (M : Model G) (δ : TyEnv n) :
    (b.map f).model M δ = b.model (M.reduct f) δ :=
  Proofs.model_map b f M δ

/-- A fixed atom table and consistently numbered slots give a genuine
HOL inclusion, including repeated occurrences of the same reference. -/
theorem sign_le {l' : Layout n} (c : Binding G l') (f : Hom F G)
    (types : l.types = l'.types) (slots : (b.map f).refs <+: c.refs) : l.sign ≤ l'.sign := by
  have h := slots.map Ref.type
  rw [(b.map f).types, c.types] at h
  exact ⟨by simp [Layout.sign, Layout.sig, types], by simpa [Layout.sign, Layout.sig, types] using h.map (scheme l'.types)⟩

/-- Canonical models commute with these inclusions. Only the
instances actually stored in the smaller binding need agree. -/
theorem model_reduct {l' : Layout n} (c : Binding G l') (f : Hom F G)
    (types : l.types = l'.types) (slots : (b.map f).refs <+: c.refs)
    (inc : l.sign ≤ l'.sign) (M : Model F) (N : Model G) (δ : TyEnv n)
    (ok : ∀ r ∈ b.refs, (r.map f).eval N δ = r.eval M δ) :
    Institution.Metatheory.HOL.Model.reduct inc (c.model N δ) = b.model M δ :=
  Proofs.model_reduct b c f types slots inc M N δ ok

theorem eval_global (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})
    {r : Ref F n} (hr : b.refs[k]? = some r) :
    HOLLight.ConstEval (b.model M δ) ρ (.user k []) (ty l.types r.type)
      (encode tm δ ρ (b.covers (List.mem_of_getElem? hr)) (r.eval M δ)) :=
  Proofs.eval_global b M δ ρ hr

end Binding

/-- Components are the repository's HOL sequent rooms in the small universe. -/
def family : Targets.Family.{1, 1} where
  Layout := Layout
  room l := Institution.Metatheory.HOL.inst.{0}.obj l.sign
  Bind := Binding
  rename f b := b.map f
  rename_id := Binding.map_id
  rename_comp f g b := b.map_comp f g
  induce b M δ := letI := M.types; CategoryTheory.Discrete.mk (b.model M.terms δ)
  induce_rename f b M δ :=
    letI := M.types
    congrArg CategoryTheory.Discrete.mk (b.model_map f M.terms δ)

abbrev institution := family.institution

end Silmaril.Logic.Lem.ToHOL
