module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Defs

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison.Proofs

open Core
open Elaboration (World Scope Publication)
variable {F G : Fragment} {D T : TypeModel} {n m : Nat} {σ : Signature n m}
  {t : Surface.Target} {w : World} {s : Scope} {dcl : Surface.Decl} {pub : Publication}

private theorem reindex_model {i j : Profile} (h : i = j) (b : Block F i.sig) (M : @Model T F) :
    (Compile.extend b M).reduct (F := F.sum (declarations j.sig))
        (G := F.sum (declarations i.sig)) (fun ty => Sum.map id (rename h ty)) =
      Compile.extend (reindex h b) M := by
  cases h
  funext ty c
  cases c with
  | inl _ => rfl
  | inr x => cases x; rfl

private theorem predicate_model {rs rules} (b : Linked (Adapter.environment s) w s rs rules)
    (M : @Model T w.frag) (Q : Adapter.Full D) (plain : ¬ generates rs) :
    (M.sum (Adapter.fullModel Q b plain M)).reduct (F := w.frag.sum (declarations b.sig))
        (G := w.frag.sum (Adapter.fragment b))
        (fun ty => Sum.map id (predicates b ty)) =
      Compile.extend b.block M := by
  rw [Adapter.fullModel_eq]
  funext ty c
  cases c with
  | inl _ => rfl
  | inr y => cases y; rfl

variable {f : Hom F w.frag} {B : Block F σ} (c : Reconstructed t w s dcl pub f B)
  (Q : Adapter.Full D) (plain : ¬ generates c.batch.group.members)

theorem model (M : @Model T w.frag) :
    (M.sum (Adapter.fullModel Q c.batch.group.linked plain M)).reduct c.hom =
      Compile.extend B (M.reduct f) := by
  rw [← Compile.reduct_map f M B, ← c.block_eq,
    ← reindex_model c.header c.batch.group.linked.block M,
    ← predicate_model c.batch.group.linked M Q plain]
  funext ty x
  cases x <;> rfl

private theorem rename_key {i j : Profile} (h : i = j) (b : Block F i.sig)
    (k : Fin j.members) :
    ∃ l, (reindex h b).names k = b.names l ∧
      (⟨_, rename h _ (.rel k)⟩ : Elaboration.Entry (declarations i.sig)) = ⟨_, .rel l⟩ := by
  cases h
  exact ⟨k, rfl, rfl⟩

theorem lookup (k : Fin m) :
    (c.world Q plain).lookup (s.key (B.names k)) =
      some ⟨_, c.hom _ (.inr (.rel k))⟩ := by
  let b := c.batch.group.linked
  obtain ⟨l, hn, hi⟩ := rename_key c.header b.block k
  rw [c.block_eq] at hn
  change B.names k = b.block.names l at hn
  rw [hn]
  have key := Adapter.lookup_exact b c.batch.advertised ⟨_, .rel l⟩
  have he := congrArg (Elaboration.Entry.map ((predicates b).comp
    (Hom.right (F := w.frag)))) hi
  change (⟨_, c.hom _ (.inr (.rel k))⟩ : Elaboration.Entry (c.world Q plain).frag) = _ at he
  rw [he]
  change Adapter.lookup b (s.key (b.block.names l)) = _ at key
  simp only [Reconstructed.world, Elaboration.World.install, Elaboration.World.batch, Adapter.fullPackage, b, key]
  rfl

end Silmaril.Logic.Lem.Indreln.Source.Comparison.Proofs
