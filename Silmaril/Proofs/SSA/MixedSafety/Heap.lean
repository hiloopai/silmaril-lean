module

public import Silmaril.SSA.MixedSafety.Heap.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg
open scoped ProdAlg

variable {𝔸 H C Y : Type} [DecidableEq 𝔸] [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C] [Nominal 𝔸 Y]
  {P : Fam 𝔸 Y (H × C)}

theorem slice_functional (hp : NoCell P) : (slice P).Functional ↔ P.Functional := by
  constructor
  · intro hf w r p t q x y h₁ h₂ hx hy
    exact hf h₁.1 h₂.1 (hp x p.1 p.2 hx) (hp y q.1 q.2 hy)
  · intro hf w r p t q x y h₁ h₂ hx hy
    exact hf (w := (w, emp)) (w₁ := (r, emp)) (p₁ := (p, emp))
      (w₂ := (t, emp)) (p₂ := (q, emp)) ⟨h₁, join_emp emp⟩ ⟨h₂, join_emp emp⟩ hx hy

theorem slice_reads (hp : NoCell P) (h : H) (c : C) (b : Y) :
    Reads (slice P) h b ↔ Reads P (h, c) b := by
  constructor
  · rintro ⟨r, p, hj, hx⟩
    exact ⟨(r, c), (p, emp), ⟨hj, join_emp c⟩, hx⟩
  · rintro ⟨r, p, hj, hx⟩
    exact ⟨r.1, p.1, hj.1, hp b p.1 p.2 hx⟩

end Silmaril.Proofs.SSA.MixedSafety
