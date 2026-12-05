module

public import Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context.Run
public import Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence.Leaves
public import Silmaril.Elf.Corpus.SqliteBuildQueries.Thms
public import Silmaril.Elf.Corpus.SqliteBuildQueries.Source.Projection.Thms
public import Silmaril.Elf.Corpus.SqliteBuildQueries.Source.Elaboration.Thms

/-! # The contextual build-query obligations

The machine side is `flat_implements` at the default `-O2` placement: every
System V call reaches one first return, the machine being deterministic, with
the constant in EAX. The source side is the forced Core run of `Run`. The
elaboration fact unpacks `actualBody`, and `cbv` checks that the function
information is recorded under the procedure's own symbol.
-/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context

open Silmaril.Elf.Corpus.SqliteBuildQueries
open Silmaril.Project.Shapes (Placement)
open Silmaril.Project.Shapes.SysV (Implements)
open Silmaril.Project.Shapes.Contextual (Obligation)
open Silmaril.X86.FnContract (FirstReturn firstReturn_unique returned_of_result)
open Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Equivalence (flat_implements setsEax_movI32)

attribute [local cbv_eval] Silmaril.Cerberus.Elaboration.Expressions.expression.eq_def
attribute [local cbv_eval] List.mergeSort_pair List.mergeSort_nil List.mergeSort_singleton

/-- The getter's constant as a natural number. -/
def resultNat : Getter → Nat
  | .versionNumber => 3054001
  | .threadsafe => 1

/-- The default `-O2` getter implements its constant with no frame. -/
theorem implements (g : Getter) :
    Implements Silmaril.X86.Open.isa (Context.placement g)
      Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.signature 0
      (Silmaril.Elf.Corpus.SqliteBuildQueries.Equivalence.meaning (resultNat g)) := by
  cases g
  · exact flat_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel)
      (setsEax_movI32 _) (by decide)
  · exact flat_implements (n := 5) rfl rfl (by decide +kernel) (by decide +kernel)
      (setsEax_movI32 _) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
set_option cbv.maxSteps 16000000 in
/-- The elaborated file records the procedure's function information under its
own symbol. -/
theorem funInfo_symbol (g : Getter) :
    match Silmaril.Project.Shapes.C.procedureNamed Source.Elaboration.core g.name with
    | some (sym, _) =>
      (Source.Elaboration.core.funInfo.find? fun e => e.1.key == sym.key).map Prod.fst = some sym
    | none => False := by
  cases g <;> cbv

/-- The getter's C function elaborates to `Source.Elaboration.function`. -/
theorem elaborates (g : Getter) :
    Silmaril.Project.Shapes.C.ElaboratesWith Source.inputs Source.ail g.name
      (Source.Elaboration.function g) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Source.Elaboration.body_exists g)
  have hbody : (Source.Elaboration.function g).body = b := by
    simp [Source.Elaboration.function, hb]
  refine ⟨Source.Elaboration.core, Source.Elaboration.run_eq_core, rfl, ?_⟩
  rw [hbody]
  have hsym := funInfo_symbol g
  unfold Source.Elaboration.actualBody at hb
  cases hp : Silmaril.Project.Shapes.C.procedureNamed Source.Elaboration.core g.name with
  | none =>
    rw [hp] at hb
    cases hb
  | some p =>
    obtain ⟨sym, decl⟩ := p
    rw [hp] at hb hsym
    simp only at hsym
    simp only [Option.bind_eq_bind, Option.bind_some] at hb
    split at hb
    · rename_i _ symbol loc marker body heq
      obtain ⟨hs, hd⟩ := Prod.mk.inj heq
      subst hs hd
      cases hf : List.find? (fun entry => entry.1.key == sym.key) Source.Elaboration.core.funInfo with
      | none =>
        rw [hf] at hb
        cases hb
      | some e =>
        obtain ⟨sym', info⟩ := e
        rw [hf] at hb hsym
        simp only [Option.map_some, Option.some.injEq] at hsym
        subst hsym
        simp only [Option.bind_some] at hb
        split at hb
        · split at hb
          · rename_i hcond
            simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hcond
            simp only [pure, Option.some.injEq] at hb
            subst hb
            exact ⟨sym', loc, marker, _, rfl, info, hf, by simp [Source.Elaboration.function, hcond.1.1]⟩
          · simp at hb
        · cases hb
    · cases hb

/-- **The contextual obligation**: every joint entry is safe, the machine reaches
one first return with the ABI restored and memory unchanged, and the Core run
reaches the same `int` with the entry's allocations, bytes, dead objects and
output. -/
theorem obligation (g : Getter) :
    Obligation (Source.Elaboration.function g) Silmaril.X86.Open.isa (Context.placement g)
      (Context.context g) := by
  obtain ⟨enter, -, strict⟩ := implements g
  refine ⟨fun _ => ?_, fun _ s m ⟨hs, hm, _⟩ => ?_, fun c hc => (by cases hc),
    fun _ s m ⟨hs, hm, _, hl, habi⟩ => ?_⟩
  · obtain ⟨m, hl, habi, hce⟩ := enter .nil
    exact ⟨Context.prepare g, m, rfl, hce, trivial, hl, habi⟩
  · obtain rfl : s = Context.prepare g := hs
    have hm : Silmaril.Project.Shapes.SysV.CallEntry (Context.placement g) Source.signature 0
        .nil m := hm
    exact ⟨hm.entered, safe g⟩
  · obtain rfl : s = Context.prepare g := hs
    obtain ⟨t, runs, res⟩ := strict m hl habi ⟨.nil, hm, trivial⟩
    have first : FirstReturn Silmaril.X86.Open.isa m t := ⟨runs, returned_of_result res⟩
    refine ⟨⟨t, first⟩, fun t' first' => ?_⟩
    obtain rfl : t = t' := firstReturn_unique first first'
    obtain ⟨r, hr, hres⟩ := res.post .nil trivial trivial
    have rax : (t.core.read .rax).setWidth 32 = BitVec.ofNat 32 (resultNat g) := hres.trans hr
    obtain ⟨hc, hst, ha, hb, hd, ho⟩ := final g
    refine ⟨res.abi, res.frame, _, _,
      forcedSteps_reaches 72 (Option.some_get (final_isSome g)).symm, ⟨hc, hst⟩, ?_⟩
    refine Prod.ext ?_ (eq_true ⟨ha, hb, hd, ho⟩)
    change some (result g) = some ((t.core.read .rax).setWidth 32).toInt
    rw [rax]
    cases g <;> decide +kernel

/-- **The getter's contextual statement**: the source projection, the bytes in
the default shared object, the elaboration and the obligation. -/
theorem holds (g : Getter) : Silmaril.Elf.Corpus.SqliteBuildQueries.Context.statement g := by
  unfold Silmaril.Elf.Corpus.SqliteBuildQueries.Context.statement
  refine ⟨Source.Projection.byte_projection, ?_, elaborates g, obligation g⟩
  cases g
  · exact version_at
  · exact threadsafe_at

end Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context
