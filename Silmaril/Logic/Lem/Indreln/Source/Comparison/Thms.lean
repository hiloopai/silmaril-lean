module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Comparison

/-! # Meaning of a successfully reconstructed source block -/

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison.Reconstructed

open Core
open Elaboration (World Scope Publication)
variable {F : Fragment} {D T : TypeModel} {n m : Nat} {σ : Signature n m}
  {t : Surface.Target} {w : World} {s : Scope} {dcl : Surface.Decl} {pub : Publication}
  {f : Hom F w.frag} {B : Block F σ} (c : Reconstructed t w s dcl pub f B)

/-- All least facts, at any interpretation of the earlier symbols. -/
theorem denotes (M : @Model T w.frag) (δ : TyEnv n) :
    c.block.denotes M δ = B.denotes (M.reduct f) δ := by
  unfold block
  rw [c.block_eq, Block.denotes_map]

variable (Q : Adapter.Full D) (plain : ¬ generates c.batch.group.members)

/-- Replaying the executable-first installer produces exactly this
installation, even if an executable strategy happens to succeed. -/
theorem install {r : Elaboration.Rules} (hp : (Adapter.policy t).Included r)
    (hr : w.rules = some r) (realize : Adapter.Realizer w.types) :
    Adapter.installWithFull Q hp hr realize s dcl pub = .ok (c.batch.withFull Q hp hr plain) := by
  rw [Adapter.installWithFull_eq, Adapter.Batch.withFull_eq, Adapter.logicalInstall, c.checked]
  exact dite_eq_right plain

theorem lookup (k : Fin m) :
    (c.world Q plain).lookup (s.key (B.names k)) = some ⟨_, c.hom _ (.inr (.rel k))⟩ :=
  Proofs.lookup c Q plain k

theorem lookup_old {key x} (h : w.lookup key = some x) :
    (c.world Q plain).lookup key = some (x.map Hom.left) := by
  simp only [world, World.install, World.batch, Adapter.fullPackage, h]
  split
  · next y hy => cases h.symm.trans (Adapter.fresh _ c.batch.advertised _ y hy)
  · rfl

/-- Reduct on the whole fragment, including every earlier symbol.
The next block can therefore reuse the new predicates. -/
theorem model (M : @Model T w.frag) :
    (M.sum (Adapter.fullModel Q c.batch.group.linked plain M)).reduct c.hom =
      Compile.extend B (M.reduct f) :=
  Proofs.model c Q plain M

theorem runtime :
    letI := w.types
    (c.world Q plain).runtime.reduct c.hom = Compile.extend B (w.runtime.reduct f) :=
  c.model Q plain w.runtime

theorem holds (p : Sentence (F.sum (declarations σ))) :
    letI := w.types
    (p.map c.hom).holds ⟨w.types, (c.world Q plain).runtime⟩ ↔
      p.holds ⟨w.types, Compile.extend B (w.runtime.reduct f)⟩ := by
  erw [Sentence.holds_map, Interpretation.reduct, c.runtime Q plain]

end Silmaril.Logic.Lem.Indreln.Source.Comparison.Reconstructed
