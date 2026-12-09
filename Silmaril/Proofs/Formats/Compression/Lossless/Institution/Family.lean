module

public import Silmaril.Formats.Compression.Lossless.Institution.Family.Defs
public import Silmaril.Formats.Compression.Lossless.Institution.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Institution.Family

open CategoryTheory
open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Inst

variable {α : Type}

theorem sat_of_hom_not_reflect :
    ∃ (F G : NamedFamily Bytes) (hF : F.Lawful) (hG : G.Lawful) (f : NamedFamily.Hom F G) (φ : Sen ⟨F.Names⟩),
      Sat (Model.ofNamedFamily G hG) (Sen.map f.sig φ) ∧ ¬ Sat (Model.ofNamedFamily F hF) φ :=
  ⟨⟨Unit, fun _ _ _ => False⟩, ⟨Unit, fun _ => Rel.identity⟩, fun _ _ _ _ h => h.elim,
    fun _ _ _ _ hx hy => hx.trans hy.symm, ⟨id, fun _ _ h => h, fun _ _ _ h => h.elim⟩,
    (⟨(), []⟩, ⟨(), []⟩), ⟨[], rfl, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem ofNamedFamily_eq_reduct {F G : NamedFamily α} (hF : F.Lawful) (hG : G.Lawful) (f : NamedFamily.Hom F G)
    (exact : f.Exact) : Model.ofNamedFamily F hF = (Model.ofNamedFamily G hG).reduct f.sig := by
  cases hM : Model.ofNamedFamily F hF
  unfold Model.ofNamedFamily at hM
  simp only [Model.mk.injEq] at hM
  subst hM
  congr 1
  funext n
  exact Silmaril.Formats.Compression.Lossless.ext (exact.2 n).symm

end Silmaril.Proofs.Formats.Compression.Lossless.Institution.Family
