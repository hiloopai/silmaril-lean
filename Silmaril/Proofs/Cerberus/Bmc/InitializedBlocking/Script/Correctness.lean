module

public import Silmaril.Cerberus.Bmc.InitializedBlocking.Script.Defs
public import Silmaril.Cerberus.Bmc.InitializedReport.Defs
import Silmaril.Cerberus.Bmc.InitializedBlocking.Thms
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.InitializedReport.Thms
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedBlocking.Script

open Silmaril.Cerberus Core Silmaril.Logic.Smt
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedPointers Bmc.InitializedThreads Bmc.InitializedBlocking

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

private theorem witness_var {n k : Nat} (hk : k < n + n) :
    blockerSort (ScalarRfScript.declarations n) (.var (WitnessSmt.name k)) = some .int := by
  apply ScalarRfScript.lookup_decl (d := (WitnessSmt.name k, .int))
  exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)

private theorem sort_and {Γ : List (String × Ty)} {a b : Term}
    (ha : blockerSort Γ a = some .bool) (hb : blockerSort Γ b = some .bool) :
    blockerSort Γ (FiniteGuarded.and a b) = some .bool := by
  simp [blockerSort, FiniteGuarded.and, ha, hb]

private theorem sort_all {Γ : List (String × Ty)} (xs : List Term)
    (h : ∀ t ∈ xs, blockerSort Γ t = some .bool) : blockerSort Γ (CatSmt.allTerms xs) = some .bool := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    exact sort_and (h a List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem sort_rf {n : Nat} (x : WitnessSmt.Fixed n) (a b : Fin n) :
    blockerSort (ScalarRfScript.declarations n) (WitnessSmt.rawRf x a b) = some .bool := by
  apply sort_and rfl
  have hb := witness_var (n := n) (k := b.val) (by omega)
  change (if (blockerSort _ (.var (WitnessSmt.name b.val)) == some .int) && (some Ty.int == some .int)
    then some Ty.bool else none) = some Ty.bool
  simp [hb]

private theorem sort_co {n : Nat} (x : WitnessSmt.Fixed n) (a b : Fin n) :
    blockerSort (ScalarRfScript.declarations n) (WitnessSmt.rawCo x a b) = some .bool := by
  apply sort_and (sort_and (sort_and ?_ rfl) rfl) rfl
  have ha := witness_var (n := n) (k := n + a.val) (by omega)
  have hb := witness_var (n := n) (k := n + b.val) (by omega)
  change (if (blockerSort _ (.var (WitnessSmt.name (n + a.val))) == some .int) &&
    (blockerSort _ (.var (WitnessSmt.name (n + b.val))) == some .int) then some Ty.bool else none) = some Ty.bool
  simp [ha, hb]

private theorem cat_decls (Γ : List (String × Ty)) (ts : List Term) : (CatSmt.script Γ ts).decls = Γ := by
  simp [CatSmt.script, Script.decls, List.filterMap_append, List.filterMap_map]

private theorem cat_asserts (Γ : List (String × Ty)) (ts : List Term) : (CatSmt.script Γ ts).asserts = ts := by
  simp [CatSmt.script, Script.asserts, List.filterMap_append, List.filterMap_map]

theorem clause_sort (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (old : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (display : Bool) : blockerSort (p.scriptAt v (observations c flags) loc).decls (clause c flags v loc old display) =
      some .bool := by
  rw [InitializedCandidate.Profile.scriptAt, cat_decls]
  let x := p.fixed v (observations c flags) loc
  let pre := p.metadata.preexec
  let rf := (pairs pre v x old display .rf).map (fun q => WitnessSmt.rawRf x q.1 q.2)
  let co := (pairs pre v x old display .co).map (fun q => WitnessSmt.rawCo x q.1 q.2)
  have h := sort_and (sort_all rf (fun _ hm => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm; exact sort_rf x q.1 q.2))
    (sort_all co (fun _ hm => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm; exact sort_co x q.1 q.2))
  change blockerSort _ (CatSmt.neg (FiniteGuarded.and (CatSmt.allTerms rf) (CatSmt.allTerms co))) = some .bool
  simp [CatSmt.neg, blockerSort, h]

theorem decodeClause_sort (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool)
    (s : Script) (term : Term) (hs : script c v flags = some s) (hb : decodeClause c flags v old hr display = some term) :
    blockerSort s.decls term = some .bool := by
  obtain ⟨loc, hl, rfl⟩ := (p.emits_iff v (observations c flags) s).mp hs
  have he : clause c flags v loc (WitnessSmt.decode old hr) display = term := by simpa [decodeClause, hl] using hb
  rw [← he]
  exact clause_sort c flags v loc _ display

private theorem append_at (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (hl : p.location (observations c flags) = some loc) :
    let s := p.scriptAt v (observations c flags) loc
    let b := clause c flags v loc (WitnessSmt.decode old hr) display
    append c flags v old hr display = some (CatSmt.script s.decls (s.asserts ++ [b])) := by
  simp [append, hl, Bind.bind, Option.bind, clause_sort]

theorem append_isSome (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s : Script)
    (hs : script c v flags = some s) : (append c flags v old hr display).isSome = true := by
  obtain ⟨loc, hl, _⟩ := (p.emits_iff v (observations c flags) s).mp hs
  rw [append_at c flags v old hr display loc hl]
  rfl

private theorem read_appended (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') :
    ∃ loc, p.location (observations c flags) = some loc ∧ p.scriptAt v (observations c flags) loc = s ∧
      s' = CatSmt.script s.decls (s.asserts ++ [clause c flags v loc (WitnessSmt.decode old hr) display]) := by
  obtain ⟨loc, hl, he⟩ := (p.emits_iff v (observations c flags) s).mp hs
  exact ⟨loc, hl, he, by simpa only [append_at c flags v old hr display loc hl, he, Option.some.injEq] using ha.symm⟩

theorem append_layout (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') :
    ∃ b, decodeClause c flags v old hr display = some b ∧ blockerSort s.decls b = some .bool ∧
      s'.decls = s.decls ∧ s'.asserts = s.asserts ++ [b] ∧
        s'.cmds = s.cmds.dropLast ++ [.assert b, .checkSat] ∧ s'.wellFormed = true := by
  obtain ⟨loc, hl, he, hs'⟩ := read_appended c flags v old hr display s s' hs ha
  let b := clause c flags v loc (WitnessSmt.decode old hr) display
  refine ⟨b, by simp [decodeClause, hl, b], he ▸ clause_sort c flags v loc _ display, ?_, ?_, ?_, ?_⟩
  · rw [hs', cat_decls]
  · rw [hs', cat_asserts]
  · rw [hs', ← he, InitializedCandidate.Profile.scriptAt, cat_decls, cat_asserts]
    simp [CatSmt.script, List.append_assoc, b]
  · rw [hs', ← he, InitializedCandidate.Profile.scriptAt, cat_decls]
    exact ScalarRfScript.context_wellFormed _ _

private theorem eval_true_iff {ρ : Model} (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (old next : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (display : Bool) (h : WitnessSmt.Represents ρ next) :
    (clause c flags v loc old display).eval (p.scriptAt v (observations c flags) loc).decls ρ = some (.bool true) ↔
      ¬ Retains (fixedFootprint c flags v loc old display) (fixedFootprint c flags v loc next display) := by
  obtain ⟨b, he, hf⟩ := eval_clause c flags v loc old next display h
  dsimp only [fixedFootprint]
  rw [InitializedCandidate.Profile.scriptAt, cat_decls, he, ← hf]
  cases b <;> simp

theorem append_holds_iff (c : Projection p env t) (flags : Flags p) (v : σ) (old next : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') :
    s'.Holds next ↔ s.Holds next ∧ ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ hn : @WitnessSmt.InRange (ids p.metadata.preexec).length next,
        ¬ Retains (fixedFootprint c flags v loc (WitnessSmt.decode old hr) display)
          (fixedFootprint c flags v loc (WitnessSmt.decode next hn) display) := by
  obtain ⟨loc, hl, he, hs'⟩ := read_appended c flags v old hr display s s' hs ha
  let b := clause c flags v loc (WitnessSmt.decode old hr) display
  have hsplit : s'.Holds next ↔ s.Holds next ∧ b.eval s.decls next = some (.bool true) := by
    rw [hs']
    simp only [Script.Holds, cat_decls, cat_asserts, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, beq_iff_eq, and_assoc]
    rfl
  rw [hsplit]
  constructor
  · rintro ⟨hm, ht⟩
    obtain ⟨m, hl', hn, _, hnrep, _, _⟩ := p.extract_decoded v (observations c flags) s hs next hm display
    have : m = loc := Option.some.inj (hl'.symm.trans hl)
    subst m
    exact ⟨hm, loc, hl, hn, (eval_true_iff c flags v loc _ _ display hnrep).mp (he.symm ▸ ht)⟩
  · rintro ⟨hm, m, hmLoc, hn, hnot⟩
    obtain ⟨_, _, hn', _, hnrep, _, _⟩ := p.extract_decoded v (observations c flags) s hs next hm display
    have : m = loc := Option.some.inj (hmLoc.symm.trans hl)
    subst m
    exact ⟨hm, he ▸ (eval_true_iff c flags v loc _ (WitnessSmt.decode next hn') display hnrep).mpr hnot⟩

theorem extract_survivor (c : Projection p env t) (flags : Flags p) (v : σ) (old next : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') (hm : s'.Holds next) :
    ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ (hn : @WitnessSmt.InRange (ids p.metadata.preexec).length next)
        (view : GenericExtraction.ExecutionView) (rows : List InitializedReport.Row),
        let w := WitnessSmt.decode next hn
        let values := ScalarRfScript.decodeValues _ next
        ¬ Retains (fixedFootprint c flags v loc (WitnessSmt.decode old hr) display)
          (fixedFootprint c flags v loc w display) ∧
        GenericExtraction.extract p.metadata.preexec v
          ((p.decodedMetadata v (observations c flags) loc values).candidate w) display = .ok (.execution view) ∧
        InitializedReport.decodeRows c flags v next hn display = some rows ∧
          rows.map InitializedReport.Row.erase = view.preexec.actions := by
  obtain ⟨hb, loc, hl, hn, hnot⟩ := (append_holds_iff c flags v old next hr display s s' hs ha).mp hm
  obtain ⟨loc', hl', hn', view, rows, _, _, hx, hd, he⟩ := InitializedReport.extract_decoded c flags v s hs next hb display
  have : loc' = loc := Option.some.inj (hl'.symm.trans hl)
  subst loc'
  exact ⟨loc, hl, hn', view, rows, hnot, hx, hd, he⟩

end Silmaril.Proofs.Cerberus.Bmc.InitializedBlocking.Script
