module

public import Silmaril.Wasm.Wax.Full.Correspondence.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Correspondence.Kernel

public section

namespace Silmaril.Wasm.Wax.Full.Correspondence

variable {o : Options} {p : Profile} {read : Decoder} {a b u v : Source} {c d : Wasm.Module}

theorem forward_positive {K : Type} {has : Source → K → Prop} {core : K → Wasm.Module}
    {same : Source → Source → Prop}
    (projects : ∀ {a k}, has a k → Projects o a (core k))
    (valid : ∀ {a k}, has a k → Wasm.Validation.ModuleValid (core k)) :
    Forward o (positive has core same) :=
  Proofs.Wasm.Wax.Full.Correspondence.forward_positive projects valid

theorem projects_unique (h : Projects o a c) (k : Projects o a d) : c = d :=
  Proofs.Wasm.Wax.Full.Correspondence.unique h k

theorem image_iff (f : Forward o p) : p.image c ↔ ∃ a, p.scope a ∧ Projects o a c :=
  ⟨fun ⟨a, h, e⟩ => ⟨a, f.inScope h, f.complete e⟩, fun ⟨a, h, pr⟩ =>
    ⟨a, (f.adequate a).mpr ⟨c, f.sound h pr⟩, f.sound h pr⟩⟩

theorem reverse_iff (r : Reverse p read) : (∃ a, read c = some a) ↔ p.image c :=
  ⟨fun ⟨a, h⟩ => ⟨a, r.sound h⟩, r.complete⟩

theorem recompile (f : Forward o p) (r : Reverse p read) (h : read c = some a) :
    Projects o a c ∧ Wasm.Validation.ModuleValid c :=
  ⟨f.complete (r.sound h).2, f.valid (r.sound h).2⟩

/-- Each admitted input normalizes and its representative normalizes to itself. -/
theorem normalizes_idem (f : Forward o p) (r : Reverse p read) (h : p.admitted a) :
    ∃ u, Normalizes o read a u ∧ p.admitted u ∧ Normalizes o read u u :=
  Proofs.Wasm.Wax.Full.Correspondence.normal f r h

/-- In particular, normalization is single-valued. -/
theorem kernel_iff_normal (f : Forward o p) (r : Reverse p read)
    (ha : Normalizes o read a u) (hb : Normalizes o read b v) :
    Kernel o a b ↔ u = v :=
  Proofs.Wasm.Wax.Full.Correspondence.kernel f r ha hb

theorem same_iff_normal (f : Forward o p) (r : Reverse p read) (k : KernelExact o p)
    (aOk : p.admitted a) (bOk : p.admitted b)
    (ha : Normalizes o read a u) (hb : Normalizes o read b v) :
    p.same a b ↔ u = v :=
  (k aOk bOk).trans (kernel_iff_normal f r ha hb)

end Silmaril.Wasm.Wax.Full.Correspondence
