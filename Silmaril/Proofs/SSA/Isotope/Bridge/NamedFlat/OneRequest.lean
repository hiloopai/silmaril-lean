module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs

/-! # Proofs: elaborated one-request RTL blocks are syntactic one-request blocks -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (opFree oneRequestBlock)

universe v w

variable {V K : Type w} {F : Type v}

theorem value_opFree {n : Nat} (names : Names V n) :
    ∀ (v : Val V) {t : LetCase.LocallyNameless.Tm Empty F n}, value names v = some t → opFree t = true
  | .var reg, t, h => by
    simp only [value, Option.map_eq_some_iff] at h
    obtain ⟨i, -, rfl⟩ := h
    rfl
  | .unit, t, h => by
    simp only [value, Option.some.injEq] at h
    subst h
    rfl
  | .pair a b, t, h => by
    simp only [value, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ta, ha, tb, hb, rfl⟩ := h
    simp [opFree, value_opFree names a ha, value_opFree names b hb]

theorem operand_opFree {n : Nat} (names : Names V n) (o : Op V F) (hc : o.callFree = true)
    {t : LetCase.LocallyNameless.Tm Empty F n} (h : operand names o = some t) : opFree t = true := by
  cases o with
  | val v => exact value_opFree names v h
  | app => simp [Op.callFree] at hc
  | inl v | inr v =>
    simp only [operand, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simpa [opFree] using value_opFree names v ha
  | abort => simp [operand] at h

variable [DecidableEq V]

theorem term_opFree {labels : Nat} (index : K → Option (Fin labels)) :
    ∀ {n : Nat} (names : Names V n) (τ : CFG.Term V K F), τ.callFree = true →
      ∀ {f : LambdaSSA.Flat F labels n}, term index names τ = some f →
        LambdaSSA.Acyclic.FlatLetCase.Flat.opFree f = true
  | _, names, .br label arg, _, f, h => by
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨i, -, a, ha, rfl⟩ := h
    exact value_opFree names arg ha
  | _, names, .case o x t y u, hc, f, h => by
    simp only [CFG.Term.callFree, Bool.and_eq_true] at hc
    simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, l, hl, r, hr, rfl⟩ := h
    simp [LambdaSSA.Acyclic.FlatLetCase.Flat.opFree, operand_opFree names o hc.1.1 hd,
      term_opFree index _ t hc.1.2 hl, term_opFree index _ u hc.2 hr]

theorem body_opFree {labels : Nat} (index : K → Option (Fin labels)) :
    ∀ {n : Nat} (names : Names V n) (β : CFG.Body V K F), β.callFree = true →
      ∀ {f : LambdaSSA.Flat F labels n}, body index names β = some f →
        LambdaSSA.Acyclic.FlatLetCase.Flat.opFree f = true
  | _, names, .term τ, hc, f, h => term_opFree index names τ hc h
  | _, names, .let1 x o β, hc, f, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, k, hk, rfl⟩ := h
    simp [LambdaSSA.Acyclic.FlatLetCase.Flat.opFree, operand_opFree names o hc.1 ha,
      body_opFree index _ β hc.2 hk]
  | _, names, .let2 x y o β, hc, f, h => by
    simp only [CFG.Body.callFree, Bool.and_eq_true] at hc
    simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, k, hk, rfl⟩ := h
    simp [LambdaSSA.Acyclic.FlatLetCase.Flat.opFree, operand_opFree names o hc.1 ha,
      body_opFree index _ β hc.2 hk]

/-- An elaborated one-request RTL block is a syntactic one-request block. -/
theorem body_oneRequest {labels n : Nat} (index : K → Option (Fin labels)) (names : Names V n)
    (β : CFG.Body V K F) (hb : β.oneRequest = true) {f : LambdaSSA.Flat F labels n}
    (h : body index names β = some f) : oneRequestBlock f = true := by
  match β, hb, h with
  | .let1 x (.app g a) rest, hb, h =>
    simp only [CFG.Body.oneRequest] at hb
    simp only [body, operand, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨t, ht, rfl⟩, k, hk, rfl⟩ := h
    simp [oneRequestBlock, value_opFree names a ht, body_opFree index _ rest hb hk]

theorem tabulate_some {A : Type v} : ∀ (count : Nat) (f : Fin count → Option A) {bs : Fin count → A},
    tabulate count f = some bs → ∀ i, f i = some (bs i)
  | 0, _, _, _, i => i.elim0
  | count + 1, f, bs, h, i => by
    simp only [tabulate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨head, hh, rest, hr, rfl⟩ := h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hh
    · simpa using tabulate_some count _ hr j

variable [DecidableEq K]

/-- **Every block of an elaborated one-request RTL table is a syntactic
one-request block.** -/
theorem elaborate_oneRequest {n : Nat} (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n} (accepted : elaborate graph exits captures = some g)
    (hone : graph.oneRequestBlocks = true) (j : Fin graph.blocks.length) : oneRequestBlock (g.block j) = true := by
  simp only [elaborate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, -, blocks, hblocks, rfl⟩ := accepted
  have hj := tabulate_some _ _ hblocks j
  refine body_oneRequest _ _ _ ?_ hj
  simp only [CFG.oneRequestBlocks, List.all_eq_true] at hone
  exact hone _ (List.getElem_mem _)

/-- An entry that jumps elaborates to a jump with the compiled argument. -/
theorem elaborate_entry {n : Nat} (graph : CFG V K F) (exits : List K) (captures : Fin n → V)
    {g : LambdaSSA.FiniteCFG F graph.blocks.length exits.length n} (accepted : elaborate graph exits captures = some g)
    {k : K} {arg : Val V} (hentry : graph.entry = .term (.br k arg)) :
    ∃ i a, g.entry = .br i a ∧ labelIndex graph.blocks exits k = some i ∧ value (first captures) arg = some a := by
  simp only [elaborate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at accepted
  obtain ⟨entry, he, blocks, -, rfl⟩ := accepted
  rw [hentry] at he
  simp only [body, term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
  obtain ⟨i, hi, a, ha, rfl⟩ := he
  exact ⟨i, a, rfl, hi, ha⟩

end Silmaril.Isotope.Bridge.NamedFlat
