module

public import Silmaril.Cerberus.Bmc.InitializedPointers.Defs
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedPointers

open Silmaril.Cerberus Core
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedPointers

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

theorem project_iff (p : InitializedCandidate.Profile σ param input keys e) (env : Snapshot) (t : TargetInt) :
    (project p env t).isSome = true ↔
      env param.binder.key = some (.objectPointer (initializerFields p.row)) ∧ t.bytes = p.row.input.byteSize ∧
        ∀ i, (atVertex p env i).isSome = true := by
  unfold project
  have hall : (Cat.vertices (ids p.body.metadata.preexec).length).all (fun i => (atVertex p env i).isSome) = true ↔
      ∀ i, (atVertex p env i).isSome = true :=
    ⟨fun h i => List.all_eq_true.mp h i (List.mem_ofFn.mpr ⟨i, rfl⟩),
      fun h => List.all_eq_true.mpr (fun i _ => h i)⟩
  split
  next h => simp [h.1, h.2, hall]
  next h =>
    constructor
    · intro h'
      contradiction
    · rintro ⟨hparam, hsize, _⟩
      exact (h ⟨hparam, hsize⟩).elim

theorem source_operand (c : Projection p env t) (i : Vertex p.body.metadata.preexec) :
    ∃ o, (occurrences [] e)[i.val]? = some o ∧
      CoreActionMetadata.Classifies (pathId o.1) o.2 (p.body.metadata.entry i) ∧
      ∃ op, operand o.2 = some op ∧ resolve env op = some (c.cells i) := by
  let m := p.body.metadata
  have h := (generate_direct_exact _ _ _ p.body.checked).2.1.rows
  change List.Forall₂ RowMatches (occurrences [] e) m.rows at h
  obtain ⟨hlen, hr⟩ := List.forall₂_iff_get.mp h
  have hrows : m.rows.length = (ids m.preexec).length := by
    simpa [ids] using congrArg List.length m.aligned
  have hi : i.val < m.rows.length := hrows.symm ▸ i.isLt
  have ho : i.val < (occurrences [] e).length := hlen.symm ▸ hi
  let o := (occurrences [] e)[i.val]
  have he : (occurrences [] e)[i.val]? = some o := List.getElem?_eq_getElem ho
  have hr' := hr i.val ho hi
  change RowMatches o m.rows[i.val] at hr'
  have hid : pathId o.1 = (m.entry i).id := Option.some.inj hr'.2.1
  have hclass : CoreActionMetadata.Classifies (pathId o.1) o.2 (m.entry i) := hid ▸ hr'.2.2
  have hread := c.exact i
  rw [atVertex, he] at hread
  change (operand o.2).bind (resolve env) = some (c.cells i) at hread
  exact ⟨o, he, hclass, Option.bind_eq_some_iff.mp hread⟩

theorem memory_cell (c : Projection p env t) (i : Vertex p.body.metadata.preexec) (o : Occurrence M a) (ptr : Sym)
    (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr)) :
    ∃ fields, env ptr.key = some (.objectPointer fields) ∧ c.cells i = .memory fields := by
  have he := c.exact i
  rcases hp with hp | hp <;> rw [atVertex, ho] at he <;>
    change (operand o.2).bind (resolve env) = _ at he <;> rw [hp] at he
  all_goals
    cases hf : env ptr.key with
    | none => simp [Option.bind, resolve, hf] at he
    | some b =>
      cases b with
      | other => simp [Option.bind, resolve, hf] at he
      | objectPointer fields => exact ⟨fields, rfl, by simpa [Option.bind, resolve, hf, eq_comm] using he⟩

theorem evaluated_equations (c : Projection p env t) (obs : WitnessInputs p) (i : Vertex p.body.metadata.preexec)
    (o : Occurrence M a) (ptr : Sym) (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr)) :
    ∃ fields, env ptr.key = some (.objectPointer fields) ∧
      (c.inputs obs).span i = ⟨fields.address, ⟨fields.address.index + ((t.bytes : Int) - 1)⟩⟩ ∧
      (c.inputs obs).sites i = some ⟨.int, fields.address.index, t.lo, t.hi⟩ := by
  obtain ⟨fields, hf, hc⟩ := memory_cell c i o ptr ho hp
  exact ⟨fields, hf, by simp [Projection.inputs, hc, Cell.addressSpan], by simp [Projection.inputs, hc, Cell.site]⟩

theorem parameter_span_site (c : Projection p env t) (obs : WitnessInputs p) (i : Vertex p.body.metadata.preexec)
    (o : Occurrence M a) (ptr : Sym) (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr)) (hk : ptr.key = param.binder.key) :
    (c.inputs obs).span i = p.row.span ∧
      p.sites (c.inputs obs) (p.lift i) = p.sites (c.inputs obs) p.init := by
  obtain ⟨fields, hf, hs, ht⟩ := evaluated_equations c obs i o ptr ho hp
  have he : fields = initializerFields p.row := by
    rw [hk, c.parameter_eq] at hf
    cases hf
    rfl
  subst fields
  constructor
  · rw [hs]
    simp only [initializerFields, ScalarParamInit.Row.span, c.size_eq]
    congr 1
    congr 1
    omega
  · change ((c.inputs obs).sites i).filter (fun site => site.base == ((c.inputs obs).span i).base.index) = _
    rw [hs, ht]
    change (some (⟨.int, (initializerFields p.row).address.index, t.lo, t.hi⟩ : ScalarRfSmt.Site)).filter _ =
      some ⟨.int, p.row.span.base.index, t.lo, t.hi⟩
    simp [initializerFields, ScalarParamInit.Row.span]

end Silmaril.Proofs.Cerberus.Bmc.InitializedPointers
