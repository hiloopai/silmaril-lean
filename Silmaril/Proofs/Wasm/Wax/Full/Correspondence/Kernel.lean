module

public import Silmaril.Wasm.Wax.Full.Correspondence.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Correspondence

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Correspondence

variable {o : Options} {p : Profile} {read : Decoder} {a b u v : Source}

theorem unique {c d : Silmaril.Wasm.Module} (h : Projects o a c) (k : Projects o a d) : c = d := by
  obtain ⟨x, l, hx, hl⟩ := h
  obtain ⟨y, m, hy, hm⟩ := k
  have eq := Except.ok.inj (hx.symm.trans hy)
  subst y
  exact congrArg Prod.fst (Except.ok.inj (hl.symm.trans hm))

theorem forward_positive {K : Type} {has : Source → K → Prop} {core : K → Silmaril.Wasm.Module}
    {same : Source → Source → Prop}
    (projects : ∀ {a k}, has a k → Projects o a (core k))
    (valid : ∀ {a k}, has a k → Silmaril.Wasm.Validation.ModuleValid (core k)) :
    Forward o (positive has core same) where
  inScope := id
  adequate _ := ⟨fun ⟨k, h⟩ => ⟨_, k, h, rfl⟩, fun ⟨_, k, h, _⟩ => ⟨k, h⟩⟩
  projects := by
    rintro a out ⟨k, h⟩ ho
    obtain ⟨o, l, eo, el⟩ := projects h
    have e := Except.ok.inj (eo.symm.trans ho)
    subst out
    exact ⟨_, l, el⟩
  sound := fun ⟨k, h⟩ g => ⟨k, h, unique g (projects h)⟩
  complete := by
    rintro a c ⟨k, h, rfl⟩
    exact projects h
  valid := by
    rintro a c ⟨k, h, rfl⟩
    exact valid h

theorem normal (f : Forward o p) (r : Reverse p read) (h : p.admitted a) :
    ∃ u, Normalizes o read a u ∧ p.admitted u ∧ Normalizes o read u u := by
  obtain ⟨c, e⟩ := (f.adequate a).mp h
  obtain ⟨u, hu⟩ := r.complete ⟨a, h, e⟩
  obtain ⟨g, k⟩ := r.sound hu
  exact ⟨u, ⟨c, f.complete e, hu⟩, g, c, f.complete k, hu⟩

theorem kernel (f : Forward o p) (r : Reverse p read)
    (ha : Normalizes o read a u) (hb : Normalizes o read b v) :
    Kernel o a b ↔ u = v := by
  obtain ⟨c, hc, hu⟩ := ha
  obtain ⟨d, hd, hv⟩ := hb
  constructor
  · rintro ⟨m, h, k⟩
    rw [(unique hc h).trans (unique k hd)] at hu
    exact Option.some.inj (hu.symm.trans hv)
  · intro eq
    subst v
    have cd := unique (f.complete (r.sound hu).2) (f.complete (r.sound hv).2)
    exact ⟨d, cd ▸ hc, hd⟩

end Silmaril.Proofs.Wasm.Wax.Full.Correspondence
