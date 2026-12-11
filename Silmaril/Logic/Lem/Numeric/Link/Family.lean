module

public import Silmaril.Logic.Lem.Numeric.Defs

/-! # Typed numeric families independent of file elaboration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric

open Core (Fragment Hom)
variable {n k : Nat} {F G H : Fragment}

/-- Even two assignments with identical Core types may give different bodies.
Keep the assignment in the identity and allow only admitted instances. -/
inductive Scheme.Instance (s : Scheme n k) : Core.Scheme → Type where
  | mk (ν : Assignment k) (ok : Satisfies s.ranges ν) : s.Instance ⟨n, s.body.erase ν⟩

def Scheme.fragment (s : Scheme n k) : Fragment := ⟨s.Instance⟩

/-- The payload of a canonical name. The hom supplies a symbol of the
specialized Core scheme at every admitted numeric assignment. -/
structure Family (F : Fragment) where
  arity : Nat
  lengths : Nat
  scheme : Scheme arity lengths
  hom : Hom scheme.fragment F

def Family.symbol (p : Family F) (ν : Assignment p.lengths) (ok : Satisfies p.scheme.ranges ν) :
    F.Const ⟨p.arity, p.scheme.body.erase ν⟩ :=
  p.hom _ (.mk ν ok)

def Family.map (f : Hom F G) (p : Family F) : Family G :=
  ⟨p.arity, p.lengths, p.scheme, p.hom.comp f⟩

theorem Family.map_id (p : Family F) : p.map (Hom.id F) = p := rfl

theorem Family.map_comp (p : Family F) (f : Hom F G) (g : Hom G H) :
    (p.map f).map g = p.map (f.comp g) := rfl

theorem Family.symbol_map (p : Family F) (f : Hom F G)
    (ν : Assignment p.lengths) (ok : Satisfies p.scheme.ranges ν) :
    (p.map f).symbol ν ok = f _ (p.symbol ν ok) := rfl

/-- Later models that agree on the earlier symbols preserve every instance. -/
theorem Family.eval_map [Core.TypeModel] (p : Family F) (f : Hom F G)
    (M : Core.Model F) (N : Core.Model G) (h : N.reduct f = M)
    (ν : Assignment p.lengths) (ok : Satisfies p.scheme.ranges ν) (δ : Core.TyEnv p.arity) :
    N _ ((p.map f).symbol ν ok) δ = M _ (p.symbol ν ok) δ := by
  rw [← h]
  rfl

end Silmaril.Logic.Lem.Numeric
