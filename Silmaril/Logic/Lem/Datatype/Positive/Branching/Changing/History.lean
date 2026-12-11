module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Source
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Groups.Thms

/-! # Successive declarations with one simultaneous interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {U : Profiles} {D : TypeModel} {n : Nat}

def protectedHeads (S : Schema (described U)) :=
  List.ofFn (U.head S.header) ++ S.header.old

/-- Reuse a checked schema in a larger model. This also applies to
a table allocated by another policy. -/
def rebase (g : Supplied (described U) D) (J : TypeModel)
    (keep : Agrees (protectedHeads g.schema) J D) : Supplied (described U) J :=
  ⟨g.before, g.schema, realizes_of _ g.realizes
    (fun c hc => keep c (List.mem_append_right _ hc))
    (fun i => keep _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))⟩

def protectedBy (P : Prepared (described U) n) :=
  P.groups.flatMap (fun g => protectedHeads g.schema)

/-- Allocate the next declaration before linking. Every earlier group
retains its actual lexical input and its full interpretation. -/
def extend {path E ds} (P : Prepared (described U) n) (b : Batch path E ds (described U))
    (safe : protectedBy P ⊆ b.schema.header.old) : Prepared (described U) (n+1) :=
  let Q := prepare b P.types
  let e := agreesAt b.schema.labels P.types b.checked b.fresh
  ⟨Q.before, Q.schema, Q.types, Q.realizes,
    P.groups.attach.map (fun g => rebase g.val Q.types
      (fun c hc => e c (safe (List.mem_flatMap.mpr ⟨_, g.property, hc⟩)))),
    by simp [Prepared.groups, P.count]⟩

theorem extend_agrees {path E ds} (P : Prepared (described U) n) (b : Batch path E ds (described U))
    (safe : protectedBy P ⊆ b.schema.header.old) :
    Agrees (protectedBy P) (extend P b safe).types P.types :=
  fun c hc => agreesAt b.schema.labels P.types b.checked b.fresh c (safe hc)

theorem extend_schemas {path E ds} (P : Prepared (described U) n) (b : Batch path E ds (described U))
    (safe : protectedBy P ⊆ b.schema.header.old) :
    (extend P b safe).groups.map (·.schema) = b.schema :: P.groups.map (·.schema) := by
  simp [extend, prepare, Prepared.groups, rebase, List.map_map, Function.comp_def]

/-- The ledger suffices for any number of successive groups. Both
`Batch.env` and `Batch.remember` carry the same protected heads. -/
theorem prepare_within {path E ds} (b : Batch path E ds (described U)) (D : TypeModel) :
    protectedBy (prepare b D) ⊆ b.env.heads := by
  simp only [protectedBy, prepare, Prepared.groups, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact fun _ hc => hc

theorem next_safe {path E ds} {P : Prepared (described U) n} (b : Batch path E ds (described U))
    (within : protectedBy P ⊆ E.heads) : protectedBy P ⊆ b.schema.header.old :=
  fun _ hc => Source.Groups.heads b.declared (within hc)

theorem extend_within {path E ds} (P : Prepared (described U) n) (b : Batch path E ds (described U))
    (safe : protectedBy P ⊆ b.schema.header.old) : protectedBy (extend P b safe) ⊆ b.env.heads := by
  simp only [protectedBy, ← List.flatMap_map (f := Supplied.schema) (g := protectedHeads), extend_schemas,
    List.flatMap_cons]
  rw [List.flatMap_map]; intro c hc
  exact (List.mem_append.mp hc).elim id (fun e => List.mem_append_right _ (safe e))

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
