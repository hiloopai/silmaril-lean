module

public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat.Defs
public import Silmaril.Logic.SAT.CNF.Thms
import Batteries.Data.List.Lemmas
import Std.Data.String.ToInt

public section

namespace Silmaril.Proofs.ProofFormats.ProblemRepresentation.Dasl.Sat

open Silmaril.ProofFormats.ProblemRepresentation.Dasl.Sat
open Silmaril.Logic.SAT (CNF Clause Lit)
open Silmaril.Logic.Smt (SE)
open Silmaril.ProofFormats.ProblemRepresentation

private theorem mapM_eq_some_iff {A B : Type} {read : A → Option B} {encode : B → A} {good : B → Prop}
    (h : ∀ a b, read a = some b ↔ good b ∧ encode b = a) (as : List A) (bs : List B) :
    as.mapM read = some bs ↔ (∀ b ∈ bs, good b) ∧ bs.map encode = as := by
  rw [List.mapM_eq_some_iff_forall₂]
  induction bs generalizing as with
  | nil => cases as <;> simp
  | cons b bs ih =>
    cases as with
    | nil => simp
    | cons a as =>
      rw [List.forall₂_cons, ih, h]
      simp only [List.forall_mem_cons, List.map_cons, List.cons.injEq]
      tauto

theorem readLit_eq_some {form : SE} {lit : Lit} :
    readLit? form = some lit ↔ lit ≠ 0 ∧ .atom lit.repr = form := by
  cases form with
  | list items => simp [readLit?]
  | atom token =>
    constructor
    · simp only [readLit?, Bind.bind, Option.bind_eq_some_iff, SE.atom.injEq]
      rintro ⟨n, _, h⟩
      split at h <;> simp_all
    · rintro ⟨hn, h⟩
      cases h
      simp [readLit?, hn]

private theorem readClause_eq_some (form : SE) (clause : Clause) :
    readClause? form = some clause ↔ (0 : Lit) ∉ clause ∧ clauseForm clause = form := by
  cases form with
  | atom token => simp [readClause?, clauseForm]
  | list items =>
    simp only [readClause?, clauseForm, SE.list.injEq]
    rw [mapM_eq_some_iff (fun a b => readLit_eq_some (form := a) (lit := b))]
    exact and_congr ⟨fun h hm => h _ hm rfl, fun h _ hm e => h (e ▸ hm)⟩ Iff.rfl

private theorem tag_decode {form : SE} {items : List SE} :
    (Silmaril.ProofFormats.DaslSyntax.taggedList "cnf").decode? form = some items ↔
      form = .list (.atom "cnf" :: items) := by
  cases form with
  | atom token => simp [Silmaril.ProofFormats.DaslSyntax.taggedList]
  | list forms =>
    cases forms with
    | nil => simp [Silmaril.ProofFormats.DaslSyntax.taggedList]
    | cons head tail =>
      cases head <;> simp [Silmaril.ProofFormats.DaslSyntax.taggedList]

theorem readForm_eq_some {form : SE} {formula : CNF} :
    readForm? form = some formula ↔ ZeroFree formula ∧ formulaForm formula = form := by
  simp only [readForm?, Option.bind_eq_some_iff, tag_decode, mapM_eq_some_iff readClause_eq_some]
  constructor
  · rintro ⟨_, rfl, valid, rfl⟩
    exact ⟨valid, rfl⟩
  · rintro ⟨valid, rfl⟩
    exact ⟨_, rfl, valid, rfl⟩

open Silmaril.Logic.SAT.Dimacs in
private theorem cnf_zeroFree (tokens : List Int) :
    ZeroFree (cnf tokens) ∧ (0 : Lit) ∉ pending tokens := by
  induction tokens using List.reverseRecOn with
  | nil => change ZeroFree [] ∧ (0 : Lit) ∉ []; simp [ZeroFree]
  | append_singleton xs x ih =>
    by_cases hx : x = 0
    · subst x
      rw [cnf_snoc_zero, pending_snoc_zero]
      refine ⟨fun c hc => ?_, List.not_mem_nil⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact ih.1 c hc
      · exact (List.mem_singleton.mp hc).symm ▸ ih.2
    · rw [cnf_snoc_ne xs hx, pending_snoc_ne xs hx]
      exact ⟨ih.1, by simp [ih.2, Ne.symm hx]⟩

private theorem decodeStream_zeroFree {tokens : List Int} {formula : CNF}
    (h : Dimacs.decodeStream? tokens = some formula) : ZeroFree formula := by
  have valid := (cnf_zeroFree tokens).1
  cases hr : Silmaril.Logic.SAT.Dimacs.read tokens with
  | mk clauses pending =>
    cases pending <;> simp [Dimacs.decodeStream?, hr] at h
    subst formula
    simpa [Silmaril.Logic.SAT.Dimacs.cnf, hr] using valid

theorem dimacs_zeroFree {text : String} {formula : CNF}
    (h : Dimacs.parse? text = some formula) : ZeroFree formula := by
  unfold Dimacs.parse? at h
  dsimp only at h
  split at h
  next header body _ =>
    split at h
    next vars clauses _ =>
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, decoded, read, counts⟩ := h
      split at counts
      · exact (Option.some.inj counts) ▸ decodeStream_zeroFree read
      · contradiction
    next => simp at h
  next => simp at h

end Silmaril.Proofs.ProofFormats.ProblemRepresentation.Dasl.Sat
