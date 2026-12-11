module

public import Silmaril.Logic.Lem.Reconstruction.Language.RetentionDefs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Core Elaboration
variable {g u : Store} {w v : World} {D : TypeModel}

private theorem same {k s} {x y : w.frag.Const s}
    (hx : w.lookup k = some ⟨s, x⟩) (hy : w.lookup k = some ⟨s, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hy))).2

private theorem qualified (a : Symbols g w) (b : Symbols u w) {s}
    {x : Qualified.Slot g s} {y : Qualified.Slot u s} (h : x.Same y) :
    a.qualified s x = b.qualified s y := by
  have hx := a.fits s x
  have hy := b.fits s y
  cases h with
  | value | method | factory | lengthFactory => exact same hx hy
  | family =>
    obtain ⟨f, hf, h₁⟩ := hx
    obtain ⟨t, ht, h₂⟩ := hy
    have eq : f = t := eq_of_heq (Numeric.Family.mk.inj (Option.some.inj (hf.symm.trans ht))).2.2.2
    exact h₁.symm.trans (eq ▸ h₂)

theorem retains (a : Symbols g w) (b : Symbols u v) (i : Extension w v) (M : @Model D v.frag) :
    (a.read (M.reduct i.hom)).Retains (b.read M) := by
  rw [← a.read_after]
  constructor
  · intro k s x y
    exact congrArg (M s) (same ((a.after i).found (Store.symbol ⟨k, x⟩)) (b.found (Store.symbol ⟨k, y⟩)))
  · intro s x y h
    exact congrArg (M s) (qualified (a.after i) b h)

theorem definition {k} {sig : Signature} {body : Body w.frag sig.scheme} {group}
    (b : Symbols (g.add [(k, sig.scheme)]) (w.extend k sig.scheme body group)) (hd : w.types = D)
    (x : (g.add [(k, sig.scheme)]).known k sig.scheme) :
    (b.read ((w.extend k sig.scheme body group).runtimeAt hd)).plain sig.scheme ⟨k, x⟩ =
      body.value (w.runtimeAt hd) := by
  cases hd
  have fresh : (w.extend k sig.scheme body group).lookup k = some ⟨sig.scheme, .inr .fresh⟩ := by
    simp only [World.extend, ↓reduceIte]
  exact congrArg ((w.extend k sig.scheme body group).runtime _) (same (b.found (Store.symbol ⟨k, x⟩)) fresh)

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
