module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Check
public import Silmaril.Logic.Lem.ToIsabelle.Shared.Schema
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Shared.Check
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Shared.Consequence

/-! # Adequacy of one shared native presentation -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core
open Elaboration (Build)
open Development (InstallPolicy Contract linked installs)
open Institution (Corridor)

variable {t reg w fs} {b : Build t reg w fs} {C : Contract w.frag}

theorem mark_old {u v} (e : Elaboration.Extension u v) (old : ∀ s, u.frag.Const s → Bool)
    (s) (c : u.frag.Const s) : mark e old s (e.hom s c) = old s c :=
  Proofs.mark_old e old s c

theorem ground_of_simple (ok : simple b) : Ground b :=
  Proofs.ground ok

theorem free_of_definitionsOnly (g : Ground b) (M : Candidate b C)
    (ok : definitionsOnly b) : FreeOn C g M.val :=
  Proofs.free_of_definitionsOnly g M ok

variable [DecidableEq (Ref b.world.frag 0)]

def Readback.ofSimple (ok : simple b) (M : Interpretation b.world.frag)
    (free : FreeOn C (ground_of_simple ok) M) : Readback C (ground_of_simple ok) :=
  ⟨M, free, Proofs.separated _ ok M.types, Proofs.types _ ok⟩

/-- With an unrestricted initial contract, even inputs used by the
history can take arbitrary native values. -/
def Readback.unrestricted (ok : simple b) : Readback ⟨Set.univ, ∅⟩ (ground_of_simple ok) :=
  ofSimple ok (Development.runtime b.world) (fun _ _ => ⟨Set.mem_univ _, fun _ hp => hp.elim⟩)

/-- For constrained inputs, a syntax check suffices if every referenced
symbol comes from an ordinary definition of this build. -/
def Readback.ofDefinitions (ok : simple b) (onlyDefs : definitionsOnly b)
    (init : Development.runtime w ∈ C.admitted) : Readback C (ground_of_simple ok) :=
  ofSimple ok (Development.runtime b.world) (free_of_definitionsOnly _
    ⟨Development.runtime b.world, (Development.runtime_reduct b.files.extension).symm ▸ init⟩ onlyDefs)

variable {g : Ground b} (a : Readback C g)
  (P : InstallPolicy) (ordinary : installs b.files.extension = false)

include ordinary in
theorem Readback.admitted_iff (N : ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).Mod) :
    (a.read N.obj.as.object).val ∈ (linked b P C).contract.admitted ↔
      N ∈ ((Isabelle.rooms Isabelle.HOL.Native.theory).obj (layout g).sign).modelsOf (presentation g).axioms :=
  Proofs.admitted_iff P ordinary a N

include a ordinary in
/-- A background satisfying the input condition always extends through
ordinary definitions. The conclusion asserts nothing about the truth of goals. -/
theorem Readback.consistent :
    ∃ M : (linked b P C).Model,
      expand g M.val ∈ ((Isabelle.rooms Isabelle.HOL.Native.theory).obj (layout g).sign).modelsOf
        (presentation g).axioms :=
  Proofs.consistent P ordinary a

include a ordinary in
/-- Exactly the same simultaneous positive and negative outcomes
are possible on the two sides. -/
theorem Readback.outcomes_iff (yes : Set (Goal b)) :
    (∃ M : (linked b P C).Model, ∀ q : Goal b, q.val.sentence.holds M.val ↔ q ∈ yes) ↔
      ∃ N ∈ ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).modelsOf
          (presentation g).axioms, ∀ q : Goal b, Isabelle.Pure.Valid N.obj.as (judgment g (goalSite b q)) ↔ q ∈ yes :=
  Proofs.outcomes_iff P ordinary a yes

include a ordinary in
theorem Readback.hol_entails_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      (Institution.Metatheory.HOL.room.{0} (layout g).sign).Entails
        (sequent g '' laws b ∪ sequent g '' (goalSite b '' ps)) (sequent g (goalSite b q)) := by
  have h := Corridor.entails_map_iff_of_elemExpansive a.expansive (laws b ∪ goalSite b '' ps) (goalSite b q)
  erw [Set.image_union] at h
  exact (Proofs.consequence b P C ordinary ps q).trans h

include a ordinary in
/-- The signature and defining axioms are independent of which goals
we take as premises, or as the conclusion. Quantifies over all models
of the native Isabelle/HOL room at that signature. -/
theorem Readback.entails_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).Entails
        ((presentation g).axioms ∪ judgment g '' (goalSite b '' ps)) (judgment g (goalSite b q)) := by
  have h := Corridor.entails_map_iff_of_elemExpansive a.native_expansive (laws b ∪ goalSite b '' ps) (goalSite b q)
  erw [Set.image_union] at h
  exact (Proofs.consequence b P C ordinary ps q).trans h

include a ordinary in
theorem Readback.valid_iff (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ∅ q.val.sentence ↔
      ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).Entails
        (presentation g).axioms (judgment g (goalSite b q)) := by
  have h := a.entails_iff P ordinary ∅ q
  erw [Set.image_empty, Set.image_empty, Set.image_empty, Set.union_empty] at h
  exact h

/-- The adapted linker pins its starting runtime. When no initial
symbols occur in the compiled rows, no pinning axioms are needed on
the native side. -/
theorem adapted_iff {r I xs} (d : Elaboration.DevelopmentWith r I xs)
    [DecidableEq (Ref d.world.frag 0)] (ok : simple d) (onlyDefs : definitionsOnly d)
    (h : installs d.files.extension = false) (q : Goal d) :
    let g := ground_of_simple ok
    ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).Entails
      (presentation g).axioms (judgment g (goalSite d q)) ↔ q.val.sentence.holds (Development.runtime d.world) :=
  let R := Readback.ofDefinitions (C := Development.fixed _) ok onlyDefs ⟨Set.mem_singleton _, fun _ hx => hx.elim⟩
  (R.valid_iff Development.pinned h q).symm.trans (Development.adapted_sentence d q.val.sentence)

end Silmaril.Logic.Lem.ToIsabelle.Shared
