module

public import Silmaril.Logic.Lem.ToHOL.Types.Thms
public import Silmaril.Logic.Lem.Targets.Thms

/-! # Linking a finite HOL signature to a Lem fragment -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core
open Institution.Metatheory (HolSig)

variable {n : Nat} {F G : Fragment}

/-- The layout is independent of the identities of the resolved globals. -/
structure Layout (n : Nat) where
  types : List (Ty n)
  slots : List (Ty n)
  covers : ∀ a ∈ slots, Covers types a

def Layout.sig (l : Layout n) : HOLLight.Signature :=
  ⟨ops l.types, l.slots.map (scheme l.types)⟩

def Layout.sign (l : Layout n) : HolSig := ⟨l.sig⟩

theorem Layout.valid (l : Layout n) : l.sig.Valid := by
  rintro _ hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  exact ⟨wellFormed (l.covers a ha), scoped_zero _ _⟩

/-- Slots may share an instance. A binding retains phantom type arguments. -/
structure Binding (F : Fragment) (l : Layout n) where
  refs : List (Ref F n)
  types : refs.map Ref.type = l.slots

namespace Binding

variable {l : Layout n} (b : Binding F l)

def map (f : Hom F G) : Binding G l :=
  ⟨b.refs.map (Ref.map f), by rw [List.map_map]; exact b.types⟩

theorem covers {r : Ref F n} (hr : r ∈ b.refs) : Covers l.types r.type :=
  l.covers _ (b.types ▸ List.mem_map_of_mem hr)

theorem lookup {k : Nat} {r : Ref F n} (hr : b.refs[k]? = some r) :
    l.sig.consts[k]? = some (scheme l.types r.type) := by
  simp only [Layout.sig, ← b.types, List.getElem?_map, hr, Option.map_some]

theorem bound {k : Nat} {s : HOLLight.Scheme} (hs : l.sig.consts[k]? = some s) :
    k < b.refs.length := by
  simpa only [Layout.sig, ← b.types, List.length_map] using (List.getElem?_eq_some_iff.mp hs).1

/-- Every slot is interpreted from the same scheme model at its actual
pointed arguments, even when several arguments have the same carrier. -/
def model {tm : TypeModel} (M : Model F) (δ : TyEnv n) : HOLLight.Model.{0} l.sig where
  toTypeModel := typeModel tm l.types δ
  constant k s hs args :=
    let r := b.refs[k]'(b.bound hs)
    let h : scheme l.types r.type = s :=
      Option.some.inj ((b.lookup (List.getElem?_eq_getElem (b.bound hs))).symm.trans hs)
    cast (congrArg (fun t : HOLLight.Scheme =>
      (t.body.denote (typeModel tm l.types δ) (HOLLight.Carrier.assignment args)).val) h)
      (encode tm δ _ (b.covers (List.getElem_mem _)) (r.eval M δ))

end Binding
end Silmaril.Logic.Lem.ToHOL
