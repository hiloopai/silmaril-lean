module

public import Silmaril.Formats.TextDecoder.Subcategory.Defs
public import Silmaril.Formats.TextDecoder.Instances.Thms

/-! Proofs for `Silmaril.Formats.TextDecoder.Subcategory.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open CategoryTheory Silmaril.Formats.TextDecoder

theorem isTotalP_iff (X : PCharDecoder) :
    IsTotalP X ↔ ∃ Y : CharDecoder, totalToPartial.obj Y = X := by
  constructor
  · intro h
    refine ⟨⟨X.Src, fun a => (X.dec a).get (h a)⟩, ?_⟩
    cases X with
    | mk S d =>
      show Decoder.mk S (some ∘ fun a => (d a).get (h a)) = Decoder.mk S d
      congr 1
      funext a
      exact Option.some_get (h a)
  · rintro ⟨Y, rfl⟩ a
    rfl

theorem totalInj_iff (Y : CharDecoder) :
    (IsTotalP ⊓ IsInjOnSuccess) (totalToPartial.obj Y) ↔ Function.Injective Y.dec := by
  constructor
  · rintro ⟨-, h⟩ a b hab
    exact h (a := Y.dec a) rfl (show some (Y.dec b) = some (Y.dec a) from by rw [hab])
  · intro h
    refine ⟨fun _ => rfl, fun a b c ha hb => h ?_⟩
    exact Option.some.inj (ha.trans hb.symm)

theorem isWidthImage_iff (X : PCharDecoder) : IsWidthImage X ↔ ∃ n, HasSrc (BitVec n) X := by
  constructor
  · rintro ⟨⟨n, d⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, h⟩
    cases X with
    | mk S d =>
      have h : S = BitVec n := h
      subst h
      exact ⟨⟨n, d⟩, rfl⟩

theorem isTotalP_of_iso {X Y : PCharDecoder} (e : X ≅ Y) (h : IsTotalP X) : IsTotalP Y := by
  intro b
  rw [← e.inv.comm b]
  exact h _

theorem isInjOnSuccess_of_iso {X Y : PCharDecoder} (e : X ≅ Y) (h : IsInjOnSuccess X) :
    IsInjOnSuccess Y := by
  intro b b' c hb hb'
  have hi : ∀ y, e.hom.ren (e.inv.ren y) = y := fun y =>
    congrFun (congrArg Decoder.Hom.ren e.inv_hom_id) y
  rw [← e.inv.comm b] at hb
  rw [← e.inv.comm b'] at hb'
  rw [← hi b, ← hi b', h hb hb']

theorem not_isTotalP_natCharDec : ¬ IsTotalP natCharDec := fun h => by
  have := h (0xD800 : ℕ)
  simp [natCharDec, natChar] at this
  exact absurd this (by decide)

theorem not_isInjOnSuccess_constP : ¬ IsInjOnSuccess constP := fun h =>
  Bool.noConfusion (h (s := (true : Bool)) (s' := false) rfl rfl)

theorem hasSrcIso_of_iso {α : Type} {X Y : PCharDecoder} (e : X ≅ Y) (h : HasSrcIso α X) :
    HasSrcIso α Y := by
  obtain ⟨f⟩ := h
  refine ⟨Equiv.trans ⟨e.inv.ren, e.hom.ren, fun y => ?_, fun x => ?_⟩ f⟩
  · exact congrFun (congrArg Decoder.Hom.ren e.inv_hom_id) y
  · exact congrFun (congrArg Decoder.Hom.ren e.hom_inv_id) x

end Silmaril.Proofs.Formats.TextDecoder
