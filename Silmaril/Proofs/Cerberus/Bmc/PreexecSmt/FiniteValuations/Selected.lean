module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Thms
public import Silmaril.Logic.BoolDomain.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Proofs

open Preexec Silmaril.Logic.Smt
open FiniteGuarded.Staged (Agrees Sorted eval_append)

private abbrev Eval (Γ : List (String × Ty)) (ρ : Model) (t : Term) (b : Bool) : Prop :=
  t.eval Γ ρ = some (.bool b)

/-! ### Names -/

theorem nameIndex_tagName (j : Nat) : WitnessSmt.nameIndex (tagName j) = j := by
  simp [WitnessSmt.nameIndex, tagName, Nat.ofDigitChars_ten_toDigits]

theorem tagName_ne_name (j i : Nat) : tagName j ≠ WitnessSmt.name i := by
  intro h
  have := congrArg List.head? (String.ofList_injective h)
  simp at this

theorem tagName_inj {i j : Nat} (h : tagName i = tagName j) : i = j := by
  simpa [nameIndex_tagName] using congrArg WitnessSmt.nameIndex h

theorem mem_tagDecls {k : Nat} {d : String × Ty} : d ∈ tagDecls k ↔ ∃ j : Fin k, d = (tagName j.val, .bool) := by
  simp [tagDecls, List.mem_ofFn, eq_comm]

theorem mem_witness {n : Nat} {d : String × Ty} (h : d ∈ WitnessSmt.declarations n) :
    ∃ i, d = (WitnessSmt.name i, .int) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨i.val, rfl⟩

theorem declarations_nodup (n k : Nat) : ((declarations n k).map Prod.fst).Nodup := by
  rw [declarations, List.map_append, List.nodup_append]
  refine ⟨WitnessSmt.declarations_nodup n, ?_, ?_⟩
  · change ((List.ofFn (fun j : Fin k => (tagName j.val, Ty.bool))).map Prod.fst).Nodup
    rw [List.map_ofFn]
    change (List.ofFn (fun j : Fin k => tagName j.val)).Pairwise (· ≠ ·)
    simpa only [List.finRange, List.map_ofFn, Function.comp_def] using
      (List.nodup_finRange k).map (S := (· ≠ ·)) (fun j : Fin k => tagName j.val)
        (fun a b hab he => hab (Fin.ext (tagName_inj he)))
  · intro a ha b hb hab
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, rfl⟩ := mem_witness hd
    obtain ⟨j, rfl⟩ := mem_tagDecls.mp he
    exact tagName_ne_name j.val i hab.symm

/-! ### Script packaging -/

private theorem holds_cat (Γ : List (String × Ty)) (ts : List Term) (ρ : Model) :
    (CatSmt.script Γ ts).Holds ρ ↔ Sorted Γ ρ ∧ ∀ t ∈ ts, t.eval Γ ρ = some (.bool true) := by
  have hn : ts.filterMap (fun _ => (none : Option (String × Ty))) = [] := by
    simp [List.filterMap_eq_nil_iff]
  simp [CatSmt.script, Script.Holds, Script.decls, Script.asserts, Sorted,
    List.filterMap_map, List.filterMap_append, List.all_eq_true, beq_iff_eq, Function.comp_def, hn]

private theorem eval_and {Γ : List (String × Ty)} {ρ : Model} {t u : Term} {a b : Bool}
    (ht : Eval Γ ρ t a) (hu : Eval Γ ρ u b) : Eval Γ ρ (FiniteGuarded.and t u) (a && b) := by
  simp [Eval, FiniteGuarded.and, Term.eval, Args.eval, Op.apply, bools, ht, hu]

private theorem eval_or {Γ : List (String × Ty)} {ρ : Model} {t u : Term} {a b : Bool}
    (ht : Eval Γ ρ t a) (hu : Eval Γ ρ u b) : Eval Γ ρ (FiniteGuarded.or t u) (a || b) := by
  simp [Eval, FiniteGuarded.or, Term.eval, Args.eval, Op.apply, bools, ht, hu]

private theorem eval_all {Γ : List (String × Ty)} {ρ : Model} (ts : List Term)
    (h : ∀ t ∈ ts, ∃ b, Eval Γ ρ t b) :
    ∃ b, Eval Γ ρ (CatSmt.allTerms ts) b ∧ (b = true ↔ ∀ t ∈ ts, Eval Γ ρ t true) := by
  induction ts with
  | nil => exact ⟨true, rfl, by simp⟩
  | cons t ts ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb, hiff⟩ := ih h.2
    refine ⟨a && b, eval_and ha hb, ?_⟩
    simp only [List.forall_mem_cons, Bool.and_eq_true, Eval, ha, Option.some.injEq, Val.bool.injEq, hiff]

private theorem eval_any {Γ : List (String × Ty)} {ρ : Model} {α : Type} (vs : List α)
    (f : α → Term) (h : ∀ v ∈ vs, ∃ b, Eval Γ ρ (f v) b) :
    ∃ b, Eval Γ ρ (CatSmt.anyTerms (vs.map f)) b ∧ (b = true ↔ ∃ v ∈ vs, Eval Γ ρ (f v) true) := by
  induction vs with
  | nil => exact ⟨false, rfl, by simp⟩
  | cons v vs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb, hiff⟩ := ih h.2
    refine ⟨a || b, eval_or ha hb, ?_⟩
    rw [Bool.or_eq_true, hiff]
    have head : Eval Γ ρ (f v) true ↔ a = true := by
      unfold Eval at ha ⊢
      rw [ha, Option.some.injEq, Val.bool.injEq]
    rw [← head]
    constructor
    · rintro (hv | ⟨u, hu, htrue⟩)
      · exact ⟨v, List.mem_cons_self, hv⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, htrue⟩
    · rintro ⟨u, hu, htrue⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl htrue
      · exact .inr ⟨u, hu, htrue⟩

/-! ### Tags -/

theorem tag_cell {k : Nat} {ρ : Model} (hs : Sorted (tagDecls k) ρ) (j : Fin k) :
    ρ (tagName j.val) = .bool (decodeTags k ρ j) := by
  have h := hs _ (mem_tagDecls.mpr ⟨j, rfl⟩)
  simp only [decodeTags, readBool]
  cases hv : ρ (tagName j.val) <;> simp_all [Val.hasSort]

private theorem tag_declared {n k : Nat} (j : Fin k) :
    (declarations n k).any (·.1 == tagName j.val) = true :=
  List.any_eq_true.mpr ⟨_, List.mem_append_right _ (mem_tagDecls.mpr ⟨j, rfl⟩), by simp⟩

theorem eval_tagTerm {n k : Nat} {ρ : Model} (hs : Sorted (tagDecls k) ρ) (j : Fin k) (b : Bool) :
    (tagTerm j b).eval (declarations n k) ρ = some (.bool (decodeTags k ρ j == b)) := by
  cases b <;> simp [tagTerm, Term.eval, Args.eval, Op.apply, tag_declared, tag_cell hs j]

/-! ### Exact selection -/

private theorem split {n : Nat} (x : WitnessSmt.Fixed n) :
    WitnessSmt.assertions x = WitnessSmt.ranges n ++ WitnessSmt.bodyTerms x := List.append_assoc _ _ _

private theorem eval_witness {n k : Nat} (x : WitnessSmt.Fixed n) {t : Term}
    (h : t ∈ WitnessSmt.ranges n ++ WitnessSmt.bodyTerms x) (ρ : Model) :
    t.eval (declarations n k) ρ = t.eval (WitnessSmt.declarations n) ρ :=
  WitnessSmt.eval_assertion_append x (split x ▸ h) _ ρ

private theorem sorted_split {n k : Nat} {ρ : Model} :
    Sorted (declarations n k) ρ ↔ WitnessSmt.WellTyped n ρ ∧ Sorted (tagDecls k) ρ := by
  simp only [Sorted, declarations, List.forall_mem_append, WitnessSmt.WellTyped, List.all_eq_true]

theorem holds_iff {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) (ρ : Model) :
    (script m).Holds ρ ↔ Sorted (tagDecls k) ρ ∧ (m.script (decodeTags k ρ)).Holds ρ := by
  let n := (ids p).length
  rw [script, holds_cat, sorted_split, Metadata.script, WitnessSmt.script, split,
    WitnessSmt.script_holds_terms]
  simp only [List.forall_mem_append, List.forall_mem_singleton]
  have hr_eq : (∀ t ∈ WitnessSmt.ranges n, t.eval (declarations n k) ρ = some (.bool true)) ↔
      (∀ t ∈ WitnessSmt.ranges n, t.eval (WitnessSmt.declarations n) ρ = some (.bool true)) :=
    forall₂_congr fun t ht => by
      rw [eval_witness (m.fixed fun _ => false) (List.mem_append_left _ ht)]
  rw [hr_eq]
  constructor
  · rintro ⟨⟨hw, hs⟩, hr, hd⟩
    have hrep := WitnessSmt.decode_represents hw ((WitnessSmt.eval_ranges_iff hw).mp hr)
    refine ⟨hs, hw, hr, ?_⟩
    have branch (v : Fin k → Bool) := eval_all (Γ := declarations n k) (ρ := ρ)
      (tagTerms v ++ WitnessSmt.bodyTerms (m.fixed v)) (fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
          exact ⟨_, eval_tagTerm hs j (v j)⟩
        · obtain ⟨b, hb⟩ := WitnessSmt.body_eval_bool hrep (m.fixed v) t ht
          exact ⟨b, (eval_witness (m.fixed v) (List.mem_append_right _ ht) ρ).trans hb⟩)
    obtain ⟨b, hb, hiff⟩ := eval_any (Logic.boolDomain k) _ (fun v _ => (branch v).elim fun c hc => ⟨c, hc.1⟩)
    have := (hiff.mp (by unfold Eval at hb; rw [hd] at hb; cases hb; rfl))
    obtain ⟨v, -, hv⟩ := this
    obtain ⟨c, hc, hciff⟩ := branch v
    have hall := hciff.mp (by unfold Eval at hc hv; rw [hv] at hc; cases hc; rfl)
    have hvdec : v = decodeTags k ρ := funext fun j => by
      have h1 := hall _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
      have h2 := eval_tagTerm (n := n) hs j (v j)
      have h3 : (decodeTags k ρ j == v j) = true := by
        have := h2.symm.trans h1
        simpa using this
      exact (beq_iff_eq.mp h3).symm
    subst hvdec
    intro t ht
    rw [← eval_witness (k := k) (m.fixed _) (List.mem_append_right _ ht)]
    exact hall t (List.mem_append_right _ ht)
  · rintro ⟨hs, hw, hr, hb⟩
    have hrep := WitnessSmt.decode_represents hw ((WitnessSmt.eval_ranges_iff hw).mp hr)
    refine ⟨⟨hw, hs⟩, hr, ?_⟩
    let v := decodeTags k ρ
    have branch (u : Fin k → Bool) := eval_all (Γ := declarations n k) (ρ := ρ)
      (tagTerms u ++ WitnessSmt.bodyTerms (m.fixed u)) (fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
          exact ⟨_, eval_tagTerm hs j (u j)⟩
        · obtain ⟨b, hb⟩ := WitnessSmt.body_eval_bool hrep (m.fixed u) t ht
          exact ⟨b, (eval_witness (m.fixed u) (List.mem_append_right _ ht) ρ).trans hb⟩)
    obtain ⟨b, hbe, hiff⟩ := eval_any (Logic.boolDomain k) _ (fun u _ => (branch u).elim fun c hc => ⟨c, hc.1⟩)
    obtain ⟨c, hc, hciff⟩ := branch v
    have hct : c = true := hciff.mpr fun t ht => by
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
        show Term.eval (declarations n k) ρ _ = some (.bool true)
        rw [eval_tagTerm hs j (v j)]
        simp [v]
      · show Term.eval (declarations n k) ρ t = some (.bool true)
        rw [eval_witness (m.fixed v) (List.mem_append_right _ ht)]
        exact hb t ht
    subst hct
    have hbt := hiff.mpr ⟨v, Logic.mem_boolDomain _, hc⟩
    subst hbt
    exact hbe

/-! ### Extension and restriction -/

theorem encodeTags_tag {k : Nat} (ρ : Model) (v : Fin k → Bool) (j : Fin k) :
    encodeTags ρ v (tagName j.val) = .bool (v j) := by
  simp [encodeTags, nameIndex_tagName]

theorem encodeTags_name {k : Nat} (ρ : Model) (v : Fin k → Bool) (i : Nat) :
    encodeTags ρ v (WitnessSmt.name i) = ρ (WitnessSmt.name i) := by
  unfold encodeTags
  split
  · split
    · rename_i h
      exact absurd h fun h' => tagName_ne_name _ i h'.symm
    · rfl
  · rfl

theorem encodeTags_agrees {n k : Nat} (ρ : Model) (v : Fin k → Bool) :
    Agrees (WitnessSmt.declarations n) ρ (encodeTags ρ v) := fun d hd => by
  obtain ⟨i, rfl⟩ := mem_witness hd
  exact encodeTags_name ρ v i

theorem encodeTags_sorted {k : Nat} (ρ : Model) (v : Fin k → Bool) : Sorted (tagDecls k) (encodeTags ρ v) :=
  fun d hd => by
    obtain ⟨j, rfl⟩ := mem_tagDecls.mp hd
    simp [encodeTags_tag, Val.hasSort]

theorem decodeTags_encodeTags {k : Nat} (ρ : Model) (v : Fin k → Bool) : decodeTags k (encodeTags ρ v) = v :=
  funext fun j => by simp [decodeTags, readBool, encodeTags_tag]

theorem fixed_holds_encodeTags {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p)
    {ρ : Model} {v u : Fin k → Bool} (h : (m.script v).Holds ρ) : (m.script v).Holds (encodeTags ρ u) := by
  have ha := encodeTags_agrees (n := (ids p).length) ρ u
  rw [Metadata.script, WitnessSmt.script, WitnessSmt.script_holds_terms] at h ⊢
  refine ⟨List.all_eq_true.mpr fun d hd => ?_, fun t ht => ?_⟩
  · rw [ha d hd]; exact List.all_eq_true.mp h.1 d hd
  · simpa using eval_append (Δ := []) ha (h.2 t ht)

theorem extend {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) {ρ : Model} {v : Fin k → Bool}
    (h : (m.script v).Holds ρ) :
    (script m).Holds (encodeTags ρ v) ∧ decodeTags k (encodeTags ρ v) = v ∧
      Agrees (WitnessSmt.declarations (ids p).length) ρ (encodeTags ρ v) := by
  refine ⟨(holds_iff m _).mpr ⟨encodeTags_sorted ρ v, ?_⟩, decodeTags_encodeTags ρ v, encodeTags_agrees ρ v⟩
  rw [decodeTags_encodeTags]
  exact fixed_holds_encodeTags m h

theorem restrict {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) {ρ : Model}
    (h : (script m).Holds ρ) : (FiniteValuations.script m (Logic.boolDomain k)).Holds ρ :=
  (FiniteValuations.holds_iff m _ ρ).mpr ⟨_, Logic.mem_boolDomain _, ((holds_iff m ρ).mp h).2⟩

theorem sat_iff {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p) :
    (script m).Sat ↔ (FiniteValuations.script m (Logic.boolDomain k)).Sat := by
  constructor
  · rintro ⟨ρ, h⟩; exact ⟨ρ, restrict m h⟩
  · rintro ⟨ρ, h⟩
    obtain ⟨v, -, hv⟩ := (FiniteValuations.holds_iff m _ ρ).mp h
    exact ⟨_, (extend m hv).1⟩

open GenericExtraction.ModelUB in
theorem extract_of_holds {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p)
    (hp : m.checkPartition = true) (display : Bool) {ρ : Model} (h : (script m).Holds ρ) :
    let v := decodeTags k ρ
    (m.script v).Holds ρ ∧ ∃ hr : @WitnessSmt.InRange (ids p).length ρ,
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      Agrees (DecodedUB.readout (m.fixed v) ρ) ((m.candidate (WitnessSmt.decode ρ hr)).envForRC11 p v display) ∧
      (∃ r, ConcreteRC11.run p v (m.candidate (WitnessSmt.decode ρ hr)) display = .ok (.checked r) ∧
        r.consistent = true) ∧
      let c := m.candidate (WitnessSmt.decode ρ hr)
      let es := edges p c display (DecodedUB.readout (m.fixed v) ρ)
      ubView (GenericExtraction.extract p v c display) = some ([("race", es)], es.isEmpty) := by
  intro v
  have hs := ((holds_iff m ρ).mp h).2
  obtain ⟨hr, hrep, hpass⟩ := WitnessSmt.decode_of_holds hs
  obtain ⟨_, hub⟩ := DecodedUB.extract_of_holds m v hp display hs
  exact ⟨hs, hr, hrep, DecodedUB.agrees m v display hrep, checked_of_passes m v hp _ display hpass, hub⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Proofs
