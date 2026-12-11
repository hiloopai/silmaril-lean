module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs
import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Sites

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
open Core Elaboration Development Classes.Reconstruction.Whole
variable {w v : World} {f : Extension w v} {s d p}

public theorem qualifiedWith_iff {target : Surface.Target} {r : Rules} {D : TypeModel}
    {inc : Component (Classes.Adapter.rules target) r D} {L : Classes.Reconstruction.Whole.Profile r D}
    (P : InstallPolicy) (i : Reconstruction.Whole.Installation (Classes.Reconstruction.Whole.contractWith inc L) f s d p) :
    inputLaw P (qualifiedMeaningWith inc L) i ↔ Classes.Reconstruction.Whole.lawWith inc L i := by
  rw [input_iff]
  constructor
  · intro all
    obtain ⟨N, ⟨hn, _⟩, _⟩ := expands P (Development.fixed w)
      ((Reconstruction.Whole.covered_iff f).mpr ⟨i⟩) (runtime w) ⟨rfl, fun _ h => h.elim⟩
    exact (all _ N hn).1
  · intro h C N hn
    let _ := N.types
    refine ⟨h, fun x b _ => ?_⟩
    obtain ⟨c, hc⟩ := b.added.stored.2.1
    exact ⟨c, hc, fun data lists δ μ rule =>
      ⟨b.admitted P C hn hc δ μ data lists rule, b.eval data lists rule⟩⟩

public theorem qualified_iff {target : Surface.Target} {r : Rules} {D : TypeModel}
    {inc : Component (Classes.Adapter.rules target) r D} (P : InstallPolicy)
    (i : Reconstruction.Whole.Installation (Classes.Reconstruction.Whole.contract inc) f s d p) :
    inputLaw P (qualifiedMeaning inc) i ↔ Classes.Reconstruction.Whole.law inc i := by
  rw [input_iff]
  constructor
  · intro all
    obtain ⟨N, ⟨hn, _⟩, _⟩ := expands P (Development.fixed w)
      ((Reconstruction.Whole.covered_iff f).mpr ⟨i⟩) (runtime w) ⟨rfl, fun _ h => h.elim⟩
    exact (all _ N hn).1
  · intro h C N hn
    let _ := N.types
    have all := (input_iff i _).mp ((qualifiedWith_iff P i).mpr h) C N hn
    refine ⟨h, fun x b eq => ?_⟩
    obtain ⟨c, hc, eval⟩ := all.2 x b eq
    exact ⟨c, hc, fun data lists δ =>
      eval data lists δ _ (realizes inc x.on x.types s.visible _ δ data)⟩

public theorem specifications_not_qualified {g : Datatype.Adapter.Prepared} {target : Surface.Target}
    {r : Rules} {D : TypeModel} {inc : Component (Classes.Adapter.rules target) r D}
    {plan : Reconstruction.Whole.Plan d} (h : wrappers.union (description g) f s d p plan) :
    ¬ Classes.Reconstruction.Whole.contract inc f s d p plan := by
  rintro ⟨x, _⟩
  have one := x.count
  rcases h with wrap | h
  · obtain ⟨b⟩ := wrap
    have spec := b.spec
    generalize d.val = node at spec one
    cases spec
    cases one
  · have spec := h.1
    generalize d.val = node at spec one
    cases spec
    cases one

end Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
