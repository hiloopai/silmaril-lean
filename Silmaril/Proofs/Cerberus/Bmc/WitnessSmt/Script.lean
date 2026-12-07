module

public import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.Eval
public import Silmaril.Cerberus.Bmc.CatSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.Proofs

open Cat Silmaril.Logic.Smt

abbrev AllTrue (n : Nat) (ρ : Model) (ts : List Term) : Prop :=
  ∀ t ∈ ts, t.eval (declarations n) ρ = some (.bool true)

private theorem all_append {n : Nat} {ρ : Model} {ts us : List Term} :
    AllTrue n ρ (ts ++ us) ↔ AllTrue n ρ ts ∧ AllTrue n ρ us := by
  simp [AllTrue, or_imp, forall_and]

theorem holds_terms {n : Nat} {ρ : Model} {ts : List Term} :
    (CatSmt.script (declarations n) ts).Holds ρ ↔ WellTyped n ρ ∧ AllTrue n ρ ts := by
  have hf : ts.filterMap (fun _ => (none : Option (String × Ty))) = [] := by
    simp [List.filterMap_eq_nil_iff]
  simp [CatSmt.script, Script.Holds, Script.decls, Script.asserts, List.filterMap_map,
    Function.comp_def, hf, WellTyped, List.all_eq_true, beq_iff_eq]

private theorem all_map_eval {n : Nat} {ρ : Model} {α : Type} (xs : List α) {f : α → Term}
    {b : α → Bool} (h : ∀ i, At (n := n) ρ (f i) (.bool (b i))) :
    AllTrue n ρ (xs.map f) ↔ xs.all b = true := by
  simp only [AllTrue, List.mem_map, forall_exists_index, and_imp, List.all_eq_true]
  constructor
  · intro hs i hi
    simpa [h i] using hs (f i) i hi rfl
  · intro hs _ i hi he
    subst he
    simpa [hs i hi] using h i

theorem ranges_iff {n : Nat} {ρ : Model} (hs : WellTyped n ρ) :
    AllTrue n ρ (ranges n) ↔ @InRange n ρ := by
  rw [ranges, all_map_eval _ (evalRange hs)]
  simp [InRange, List.all_eq_true, mem_vertices]

private theorem pair_checks {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) :
    AllTrue n ρ ((vertices n).flatMap (fun a => (vertices n).map (pairTerm x a))) ↔
      (vertices n).all (fun a => (vertices n).all ((x.witness w).checkPair x.active a)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro hs a ha
    apply (all_map_eval _ (evalPair h x a)).mp
    intro t ht
    exact hs t (List.mem_flatMap.mpr ⟨a, ha, ht⟩)
  · intro hs t ht
    obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp ht
    exact (all_map_eval _ (evalPair h x a)).mpr (hs a ha) t hmem

theorem base_iff {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n) :
    AllTrue n ρ (baseTerms x) ↔ (x.witness w).check x.active x.initial = true := by
  simp only [baseTerms, all_append, all_map_eval _ (evalRead h x), pair_checks h x,
    all_map_eval _ (evalClockCheck h x), BaseWitness.Witness.check, Bool.and_eq_true]

theorem compiled {n : Nat} (x : Fixed n) : CatSmt.compileChecks RC11.program (catInputs x) = .ok (catTerms x) := by
  rfl

theorem body_eval_bool {n : Nat} {ρ : Model} {w : Choices n} (h : Represents ρ w) (x : Fixed n)
    (t : Term) (ht : t ∈ bodyTerms x) : ∃ b, t.eval (declarations n) ρ = some (.bool b) := by
  rcases List.mem_append.mp ht with hbase | hcat
  · rcases List.mem_append.mp hbase with hrest | hclock
    · rcases List.mem_append.mp hrest with hread | hpair
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hread
        exact ⟨_, evalRead h x r⟩
      · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hpair
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        exact ⟨_, evalPair h x a b⟩
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hclock
      exact ⟨_, evalClockCheck h x a⟩
  · have he := CatSmt.eval_compileChecks (interprets h x) RC11.program
    rw [compiled x] at he
    cases hcheck : RC11.program.evalChecks (x.env w) with
    | error e => simp [hcheck, Except.map] at he
    | ok bs =>
      have hv : (catTerms x).map (Term.eval (declarations n) ρ) = bs.map (some ∘ Val.bool) := by
        simpa [hcheck, Except.map] using he
      have hm : t.eval (declarations n) ρ ∈ (catTerms x).map (Term.eval (declarations n) ρ) :=
        List.mem_map.mpr ⟨t, hcat, rfl⟩
      rw [hv] at hm
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hm
      exact ⟨b, hb.symm⟩

theorem holds_iff {n : Nat} {ρ : Model} {w : Choices n} (x : Fixed n)
    (hs : WellTyped n ρ) (hr : Represents ρ w) : (script x).Holds ρ ↔ Passes x w := by
  have hcat := CatSmt.script_holds_iff (interprets hr x) (compiled x)
  rw [holds_terms] at hcat
  rw [script, holds_terms, assertions, all_append, all_append, ranges_iff hs, base_iff hr x]
  have hsort : ((declarations n).all fun d => (ρ d.1).hasSort d.2) = true := hs
  simp only [WellTyped, hsort, true_and] at hcat
  simp only [hs, represents_range hr, true_and, Passes]
  exact and_congr_right fun _ => hcat

theorem decode_of_holds {n : Nat} {ρ : Model} {x : Fixed n} (h : (script x).Holds ρ) :
    ∃ hr : @InRange n ρ, Represents ρ (decode ρ hr) ∧ Passes x (decode ρ hr) := by
  have hm := (holds_terms (ρ := ρ) (ts := assertions x)).mp h
  have hr := (ranges_iff hm.1).mp (all_append.mp (all_append.mp hm.2).1).1
  have hd := decode_represents hm.1 hr
  exact ⟨hr, hd, (holds_iff x hm.1 hd).mp h⟩

theorem sat_iff {n : Nat} (x : Fixed n) : (script x).Sat ↔ ∃ w : Choices n, Passes x w := by
  constructor
  · rintro ⟨ρ, h⟩
    obtain ⟨hr, _, hp⟩ := decode_of_holds h
    exact ⟨decode ρ hr, hp⟩
  · rintro ⟨w, hw⟩
    exact ⟨encode w, (holds_iff x (encode_typed w) (encode_represents w)).mpr hw⟩

end Silmaril.Cerberus.Bmc.WitnessSmt.Proofs
