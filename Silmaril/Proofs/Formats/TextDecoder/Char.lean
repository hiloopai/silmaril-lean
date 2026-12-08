module

public import Silmaril.Formats.TextDecoder.Char.Defs

/-! Proofs for `Silmaril.Formats.TextDecoder.Char.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.TextDecoder

open CategoryTheory Silmaril.Formats.TextDecoder

variable {τ τ' β : Type}

theorem post_map_injective (g : τ → τ') {X Y : Decoder τ} :
    Function.Injective ((Decoder.post g).map (X := X) (Y := Y)) := by
  intro f f' h
  apply Decoder.hom_ext
  exact congrArg (fun k : (Decoder.post g).obj X ⟶ (Decoder.post g).obj Y => k.ren) h

theorem post_map_surjective {g : τ → τ'} (hg : Function.Injective g) {X Y : Decoder τ} :
    Function.Surjective ((Decoder.post g).map (X := X) (Y := Y)) := by
  intro f
  exact ⟨⟨f.ren, fun a => hg (f.comm a)⟩, rfl⟩

theorem post_obj_injective {g : τ → τ'} (hg : Function.Injective g) :
    Function.Injective (Decoder.post g).obj := by
  rintro ⟨A, d⟩ ⟨B, e⟩ h
  simp only [Decoder.post, Decoder.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have : d = e := funext fun a => hg (congrFun (eq_of_heq h) a)
  rw [this]

theorem isEmpty_hom_of_reject {X : Decoder (Option β)} {a : X.Src} (ha : X.dec a = none)
    (Y : Decoder β) : IsEmpty (X ⟶ (Decoder.post some).obj Y) := by
  refine ⟨fun f => ?_⟩
  have := f.comm a
  rw [ha] at this
  cases this

theorem strictToLax_map_injective {X Y : Decoder (Option β)} :
    Function.Injective ((LaxDecoder.strictToLax β).map (X := X) (Y := Y)) := by
  intro f f' h
  apply Decoder.hom_ext
  exact congrArg LaxDecoder.Hom.ren h

theorem not_full_strictToLax (b : β) : ¬ (LaxDecoder.strictToLax β).Full := by
  intro hF
  let X : Decoder (Option β) := ⟨Unit, fun _ => none⟩
  let Y : Decoder (Option β) := ⟨Unit, fun _ => some b⟩
  let f : (LaxDecoder.strictToLax β).obj X ⟶ (LaxDecoder.strictToLax β).obj Y :=
    ⟨id, fun _ _ h => by cases h⟩
  obtain ⟨g, -⟩ := hF.map_surjective f
  have := g.comm ()
  cases this

theorem extToLax_map_injective {α : Type} {d e : PDec α β} :
    Function.Injective ((LaxDecoder.extToLax α β).map (X := d) (Y := e)) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem not_full_extToLax : ¬ (LaxDecoder.extToLax Bool β).Full := by
  intro hF
  let d : PDec Bool β := ⊥
  let f : (LaxDecoder.extToLax Bool β).obj d ⟶ (LaxDecoder.extToLax Bool β).obj d :=
    ⟨not, fun _ _ h => by cases h⟩
  obtain ⟨g, hg⟩ := hF.map_surjective f
  have := congrFun (congrArg LaxDecoder.Hom.ren hg) true
  cases this

theorem subsingleton_hom {X Y : Decoder τ} (hY : Function.Injective Y.dec) :
    Subsingleton (X ⟶ Y) := by
  refine ⟨fun f g => Decoder.hom_ext (funext fun a => hY ?_)⟩
  rw [f.comm, g.comm]

theorem values_mono {X Y : Decoder τ} (f : X ⟶ Y) : X.values ⊆ Y.values := by
  rintro _ ⟨a, rfl⟩
  exact ⟨f.ren a, f.comm a⟩

theorem nonempty_hom_iff {X Y : Decoder τ} :
    Nonempty (X ⟶ Y) ↔ X.values ⊆ Y.values := by
  constructor
  · rintro ⟨f⟩
    exact values_mono f
  · intro h
    have hs : ∀ a, ∃ b, Y.dec b = X.dec a := fun a => h ⟨a, rfl⟩
    exact ⟨⟨fun a => Classical.choose (hs a), fun a => Classical.choose_spec (hs a)⟩⟩

theorem ren_injective {X Y : Decoder τ} (hX : Function.Injective X.dec) (f : X ⟶ Y) :
    Function.Injective f.ren := by
  intro a a' h
  apply hX
  rw [← f.comm a, ← f.comm a', h]

theorem covered_mono_lax {X Y : LaxDecoder β} (f : X ⟶ Y) :
    covered X.toDecoder.dec ⊆ covered Y.toDecoder.dec := by
  rintro b ⟨a, ha⟩
  exact ⟨f.ren a, f.preserves a b ha⟩

end Silmaril.Proofs.Formats.TextDecoder
