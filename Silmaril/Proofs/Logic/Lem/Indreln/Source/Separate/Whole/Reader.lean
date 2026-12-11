module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Combined

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Proofs
open Core Development Reconstruction
open Elaboration (World Rules Extension CheckedInstallation)
open Standard.Denotation.Whole (inputLaw)

variable {w v : World} {t : Surface.Target} {f : Family} {T : TypeModel} {C : f.Codec T}
  {e : Extension w v} {r : Rules} {level : String → Nat} {s d p}

theorem owns_union {a b : Rules} (l : Owns C level a) (h : Owns C level b) (eq : a.target = b.target) :
    Owns C level (a.union b eq) := by
  intro w s span ts rs cs p v
  simp only [Rules.union]
  rintro ((ok | ok) | ⟨args, ok | ok⟩)
  · exact l _ _ _ _ _ _ _ _ (.inl ok)
  · rw [eq]; exact h _ _ _ _ _ _ _ _ (.inl ok)
  · exact l _ _ _ _ _ _ _ _ (.inr ⟨args, ok⟩)
  · rw [eq]; exact h _ _ _ _ _ _ _ _ (.inr ⟨args, ok⟩)

theorem ready {span ts rs cs} (own : Owns C level r) (hr : w.rules = some r)
    (i : CheckedInstallation w s ⟨span, .relations ts rs cs⟩ p) (batch : installs i.extension) :
    ∃ x : Whole.Installation _ i.extension s ⟨span, .relations ts rs cs⟩ p,
      (alternatives r.target C level).install x := by
  have active : w.rules.map Rules.target = some r.target := by rw [hr]; rfl
  obtain ⟨u, on, auth⟩ := i.justified
  cases Option.some.inj (on.symm.trans hr)
  have h := own w.frame s span ts rs cs p i.world.frame
    (auth.imp_right fun ⟨xs, hx, _⟩ => ⟨xs, hx⟩)
  rcases h with sep | mapped | base
  · obtain ⟨a⟩ := (evidence_iff (e := i.extension) active).mpr sep
    have matched : law _ C a.installation := ⟨a, rfl⟩
    exact ⟨a.installation.left, .inl ⟨_, rfl, matched, (pinned_iff _ batch).mpr matched⟩⟩
  · obtain ⟨y, h⟩ := (Mapped.Coverage.aligned_iff i.extension active).mpr mapped
    exact ⟨y.left.right, .inr ⟨_, rfl, .inl ⟨_, rfl, h, (Mapped.Coverage.Inputs.pinned_iff _ batch).mpr h⟩⟩⟩
  · obtain ⟨y, h⟩ := (Source.Coverage.aligned_iff i.extension hr).mpr base
    exact ⟨y.right.right, .inr ⟨_, rfl, .inr ⟨_, rfl, h, (Source.Coverage.Inputs.pinned_iff _ _).mpr h⟩⟩⟩

theorem input {x : Whole.Installation _ e s d p} (h : (alternatives t C level).install x) :
    inputLaw pinned (selectedMeaning t C level) x := by
  intro I ok
  rcases h with ⟨a, rfl, _, ha⟩ | ⟨_, rfl, ⟨b, rfl, _, hb⟩ | ⟨c, rfl, _, hc⟩⟩
  · exact .inl ⟨a, rfl, ha I ok⟩
  · exact .inr (.inl ⟨b, rfl, hb I ok⟩)
  · exact .inr (.inr ⟨c, rfl, hc I ok⟩)

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Proofs
