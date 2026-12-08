module

public import Silmaril.Formats.JsonQuery.Interpreter.Defs

/-!
# Proofs for `Silmaril.Formats.JsonQuery.Interpreter`

Proves:
1. Complete lattice laws and pointwise characterizations (`sSup`, `sInf`, `iSup`, `iInf`)
   for `RelInterp B Q O`, plus closure properties of `Functional` and `Total`.
2. Order-reflecting graph embedding of `PartialInterp B Q O` into `RelInterp B Q O`
   and exact characterization of its image as `Functional` relations.
3. Embedding of `TotalInterp B Q O` into `PartialInterp B Q O` and `RelInterp B Q O`,
   exact characterization of its image as `Functional ∧ Total`, and maximality.
4. Meets (`meet`, `meetClassical`, `sInfPartial`) and compatible joins (`orElse`,
   `sSupPartial`) for `PartialInterp B Q O`, plus the complete lattice of restrictions
   `Set.Iic f`.
5. Conflict theorems: conflicting deterministic partial interpreters have no common
   deterministic upper bound, whereas their relational union `f.graph ⊔ g.graph` exists
   in `RelInterp B Q O` and is non-functional.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonQuery.Interpreter

open Silmaril.Formats.JsonQuery.Interpreter

universe u v w

variable {B : Type u} {Q : Type v} {O : Type w}

/-! ## 1. Pointwise complete lattice laws for `RelInterp` -/

theorem sSup_apply (S : Set (RelInterp B Q O)) (b : B) (q : Q) (o : O) :
    (sSup S) b q o ↔ ∃ R ∈ S, R b q o := by
  have h1 : (sSup S) b q o =
      ((sSup (S : Set (B → Q → O → Prop))) b) q o := rfl
  rw [h1, _root_.sSup_apply, _root_.iSup_apply, _root_.iSup_apply, iSup_Prop_eq]
  exact ⟨fun ⟨⟨R, hR⟩, h⟩ => ⟨R, hR, h⟩, fun ⟨R, hR, h⟩ => ⟨⟨R, hR⟩, h⟩⟩

theorem sInf_apply (S : Set (RelInterp B Q O)) (b : B) (q : Q) (o : O) :
    (sInf S) b q o ↔ ∀ R ∈ S, R b q o := by
  have h1 : (sInf S) b q o =
      ((sInf (S : Set (B → Q → O → Prop))) b) q o := rfl
  rw [h1, _root_.sInf_apply, _root_.iInf_apply, _root_.iInf_apply, iInf_Prop_eq]
  exact ⟨fun h R hR => h ⟨R, hR⟩, fun h R => h R.1 R.2⟩

theorem iSup_apply {ι : Sort*} (R : ι → RelInterp B Q O) (b : B) (q : Q) (o : O) :
    (⨆ i, R i) b q o ↔ ∃ i, R i b q o := by
  rw [iSup, sSup_apply]
  simp

theorem iInf_apply {ι : Sort*} (R : ι → RelInterp B Q O) (b : B) (q : Q) (o : O) :
    (⨅ i, R i) b q o ↔ ∀ i, R i b q o := by
  rw [iInf, sInf_apply]
  simp

theorem functional_bot : (⊥ : RelInterp B Q O).Functional :=
  fun _ _ _ _ h _ => False.elim h

theorem functional_anti {R S : RelInterp B Q O} (hle : R ≤ S) (hS : S.Functional) :
    R.Functional :=
  fun b q o₁ o₂ h₁ h₂ => hS b q o₁ o₂ (hle b q o₁ h₁) (hle b q o₂ h₂)

theorem functional_inf {R S : RelInterp B Q O} (hR : R.Functional) :
    (R ⊓ S).Functional :=
  functional_anti inf_le_left hR

theorem functional_sInf {S : Set (RelInterp B Q O)} {R : RelInterp B Q O}
    (hR : R ∈ S) (hF : R.Functional) : (sInf S).Functional :=
  functional_anti (sInf_le hR) hF

theorem functional_sup_iff {R S : RelInterp B Q O} :
    (R ⊔ S).Functional ↔ R.Functional ∧ S.Functional ∧ R.Compatible S := by
  constructor
  · intro h
    refine ⟨functional_anti le_sup_left h, functional_anti le_sup_right h, ?_⟩
    intro b q o₁ o₂ h₁ h₂
    exact h b q o₁ o₂ (Or.inl h₁) (Or.inr h₂)
  · rintro ⟨hR, hS, hC⟩ b q o₁ o₂ (h₁ | h₁) (h₂ | h₂)
    · exact hR b q o₁ o₂ h₁ h₂
    · exact hC b q o₁ o₂ h₁ h₂
    · exact (hC b q o₂ o₁ h₂ h₁).symm
    · exact hS b q o₁ o₂ h₁ h₂

theorem functional_sSup_iff {S : Set (RelInterp B Q O)} :
    (sSup S).Functional ↔ ∀ R ∈ S, ∀ T ∈ S, R.Compatible T := by
  constructor
  · intro h R hR T hT b q o₁ o₂ h₁ h₂
    exact h b q o₁ o₂ ((sSup_apply S b q o₁).2 ⟨R, hR, h₁⟩)
      ((sSup_apply S b q o₂).2 ⟨T, hT, h₂⟩)
  · intro h b q o₁ o₂ h₁ h₂
    rcases (sSup_apply S b q o₁).1 h₁ with ⟨R, hR, hR₁⟩
    rcases (sSup_apply S b q o₂).1 h₂ with ⟨T, hT, hT₂⟩
    exact h R hR T hT b q o₁ o₂ hR₁ hT₂

theorem total_top [Nonempty O] : (⊤ : RelInterp B Q O).Total :=
  fun _ _ => let ⟨o⟩ := ‹Nonempty O›; ⟨o, trivial⟩

theorem total_mono {R S : RelInterp B Q O} (hle : R ≤ S) (hR : R.Total) :
    S.Total := fun b q =>
  let ⟨o, ho⟩ := hR b q
  ⟨o, hle b q o ho⟩

theorem total_sup_left {R S : RelInterp B Q O} (hR : R.Total) : (R ⊔ S).Total :=
  total_mono le_sup_left hR

theorem total_sSup {S : Set (RelInterp B Q O)} {R : RelInterp B Q O}
    (hR : R ∈ S) (hT : R.Total) : (sSup S).Total :=
  total_mono (le_sSup hR) hT

/-! ## 2. Graph embedding of `PartialInterp` -/

theorem graph_bot : (⊥ : PartialInterp B Q O).graph = ⊥ := by
  ext b q o
  simp [PartialInterp.graph]

theorem graph_functional (f : PartialInterp B Q O) : f.graph.Functional := by
  intro b q o₁ o₂ h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

theorem graph_le_graph {f g : PartialInterp B Q O} : f.graph ≤ g.graph ↔ f ≤ g :=
  Iff.rfl

theorem graph_injective : Function.Injective (PartialInterp.graph (B := B) (Q := Q) (O := O)) := by
  intro f g h
  exact le_antisymm (graph_le_graph.1 h.le) (graph_le_graph.1 h.ge)

theorem ofFunctional_graph (f : PartialInterp B Q O) :
    PartialInterp.ofFunctional f.graph = f := by
  apply PartialInterp.ext
  intro b q
  simp only [PartialInterp.ofFunctional, PartialInterp.run_of, PartialInterp.graph]
  cases hf : f.run b q with
  | none =>
    have hne : ¬ ∃ o, (none : Option O) = some o := by rintro ⟨o, h⟩; cases h
    rw [dif_neg hne]
  | some o =>
    have hex : ∃ o', (some o : Option O) = some o' := ⟨o, rfl⟩
    rw [dif_pos hex]
    exact congrArg some (Option.some.inj hex.choose_spec.symm)

theorem graph_ofFunctional {R : RelInterp B Q O} (hR : R.Functional) :
    (PartialInterp.ofFunctional R).graph = R := by
  ext b q o
  simp only [PartialInterp.graph, PartialInterp.ofFunctional, PartialInterp.run_of]
  by_cases hex : ∃ o', R b q o'
  · rw [dif_pos hex]
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hex.choose_spec
    · intro ho; exact hR b q _ _ hex.choose_spec ho
  · rw [dif_neg hex]
    exact ⟨fun h => by cases h, fun ho => False.elim (hex ⟨o, ho⟩)⟩

theorem functional_iff_exists_graph {R : RelInterp B Q O} :
    R.Functional ↔ ∃ f : PartialInterp B Q O, f.graph = R :=
  ⟨fun hR => ⟨PartialInterp.ofFunctional R, graph_ofFunctional hR⟩,
   fun ⟨f, hf⟩ => hf ▸ graph_functional f⟩

/-! ## 3. Embedding of `TotalInterp` and maximality -/

theorem total_graph_eq_toPartial_graph (f : TotalInterp B Q O) :
    f.graph = f.toPartial.graph := by
  ext b q o
  simp [TotalInterp.graph, PartialInterp.graph, TotalInterp.toPartial]

theorem toPartial_injective :
    Function.Injective (TotalInterp.toPartial (B := B) (Q := Q) (O := O)) := by
  intro f g h
  apply TotalInterp.ext
  intro b q
  have hb := congrFun (congrFun h b) q
  exact Option.some.inj hb

theorem total_graph_injective :
    Function.Injective (TotalInterp.graph (B := B) (Q := Q) (O := O)) := by
  intro f g h
  apply toPartial_injective
  apply graph_injective
  rw [← total_graph_eq_toPartial_graph, ← total_graph_eq_toPartial_graph, h]

theorem total_graph_functional (f : TotalInterp B Q O) : f.graph.Functional := by
  rw [total_graph_eq_toPartial_graph]
  exact graph_functional f.toPartial

theorem total_graph_total (f : TotalInterp B Q O) : f.graph.Total :=
  fun b q => ⟨f.run b q, rfl⟩

theorem functional_total_iff_exists_total_graph {R : RelInterp B Q O} :
    (R.Functional ∧ R.Total) ↔ ∃ f : TotalInterp B Q O, f.graph = R := by
  constructor
  · rintro ⟨hF, hT⟩
    refine ⟨TotalInterp.of (fun b q => (hT b q).choose), ?_⟩
    ext b q o
    simp only [TotalInterp.graph, TotalInterp.run_of]
    constructor
    · rintro rfl; exact (hT b q).choose_spec
    · intro ho; exact hF b q _ _ (hT b q).choose_spec ho
  · rintro ⟨f, rfl⟩
    exact ⟨total_graph_functional f, total_graph_total f⟩

theorem total_graph_le_iff_eq {f g : TotalInterp B Q O} :
    f.graph ≤ g.graph ↔ f = g := by
  constructor
  · intro h
    apply TotalInterp.ext
    intro b q
    exact (h b q (f.run b q) rfl).symm
  · rintro rfl
    exact le_rfl

theorem total_toPartial_le_iff_eq {f g : TotalInterp B Q O} :
    f.toPartial ≤ g.toPartial ↔ f = g := by
  rw [← graph_le_graph, ← total_graph_eq_toPartial_graph, ← total_graph_eq_toPartial_graph]
  exact total_graph_le_iff_eq

theorem total_graph_le_partial_iff {f : TotalInterp B Q O} {g : PartialInterp B Q O} :
    f.graph ≤ g.graph ↔ g = f.toPartial := by
  constructor
  · intro h
    apply PartialInterp.ext
    intro b q
    exact h b q (f.run b q) rfl
  · rintro rfl
    rw [total_graph_eq_toPartial_graph]

theorem isMax_of_isTotal {f : PartialInterp B Q O} (htot : f.IsTotal) : IsMax f := by
  intro g hfg
  intro b q o hg
  cases hf : f.run b q with
  | none =>
    have hsome := htot b q
    simp [hf] at hsome
  | some o' =>
    have h1 := hfg b q o' hf
    rw [h1] at hg
    cases Option.some.inj hg
    exact hf

theorem toPartial_isMax (f : TotalInterp B Q O) : IsMax f.toPartial :=
  isMax_of_isTotal (fun _ _ => rfl)

theorem isTotal_of_isMax [Nonempty O] {f : PartialInterp B Q O} (hmax : IsMax f) :
    f.IsTotal := by
  classical
  intro b q
  cases hf : f.run b q with
  | some _ => rfl
  | none =>
    obtain ⟨o₀⟩ := ‹Nonempty O›
    let g : PartialInterp B Q O :=
      PartialInterp.of fun b' q' => if b' = b ∧ q' = q then some o₀ else f.run b' q'
    have hfg : f ≤ g := by
      intro b' q' o h
      show (if b' = b ∧ q' = q then some o₀ else f.run b' q') = some o
      split_ifs with hbq
      · rcases hbq with ⟨rfl, rfl⟩
        rw [hf] at h
        cases h
      · exact h
    have hgf : g ≤ f := hmax hfg
    have hg : g.run b q = some o₀ := by simp [g]
    have := hgf b q o₀ hg
    rw [hf] at this
    cases this

/-! ## 4. Meets and compatible joins for `PartialInterp` -/

theorem graph_meet [DecidableEq O] (f g : PartialInterp B Q O) :
    (f.meet g).graph = f.graph ⊓ g.graph := by
  ext b q o
  simp only [PartialInterp.graph, PartialInterp.meet, PartialInterp.run_of, RelInterp.inf_apply]
  cases hf : f.run b q with
  | none => simp
  | some o₁ =>
    cases hg : g.run b q with
    | none => simp
    | some o₂ =>
      by_cases h12 : o₁ = o₂
      · subst h12; simp
      · simp only [h12, ↓reduceIte, Option.some.injEq]
        exact ⟨fun h => by cases h, fun ⟨h1, h2⟩ => h12 (h1.trans h2.symm)⟩

theorem meet_isGLB [DecidableEq O] (f g : PartialInterp B Q O) :
    IsGLB {f, g} (f.meet g) := by
  constructor
  · rintro x (rfl | rfl)
    · rw [← graph_le_graph, graph_meet]; exact inf_le_left
    · rw [← graph_le_graph, graph_meet]; exact inf_le_right
  · intro x hx
    rw [← graph_le_graph, graph_meet]
    exact le_inf (graph_le_graph.2 (hx (Set.mem_insert f {g})))
      (graph_le_graph.2 (hx (Set.mem_insert_of_mem f rfl)))

theorem graph_meetClassical (f g : PartialInterp B Q O) :
    (f.meetClassical g).graph = f.graph ⊓ g.graph := by
  classical
  ext b q o
  simp only [PartialInterp.graph, PartialInterp.meetClassical, PartialInterp.run_of,
    RelInterp.inf_apply]
  cases hf : f.run b q with
  | none => simp
  | some o₁ =>
    cases hg : g.run b q with
    | none => simp
    | some o₂ =>
      by_cases h12 : o₁ = o₂
      · subst h12; simp
      · simp only [h12, ↓reduceIte, Option.some.injEq]
        exact ⟨fun h => by cases h, fun ⟨h1, h2⟩ => h12 (h1.trans h2.symm)⟩

theorem meetClassical_isGLB (f g : PartialInterp B Q O) :
    IsGLB {f, g} (f.meetClassical g) := by
  constructor
  · rintro x (rfl | rfl)
    · rw [← graph_le_graph, graph_meetClassical]; exact inf_le_left
    · rw [← graph_le_graph, graph_meetClassical]; exact inf_le_right
  · intro x hx
    rw [← graph_le_graph, graph_meetClassical]
    exact le_inf (graph_le_graph.2 (hx (Set.mem_insert f {g})))
      (graph_le_graph.2 (hx (Set.mem_insert_of_mem f rfl)))

theorem functional_sInf_graphs {S : Set (PartialInterp B Q O)} (hS : S.Nonempty) :
    (sInf (PartialInterp.graph '' S)).Functional := by
  rcases hS with ⟨f, hf⟩
  exact functional_sInf ⟨f, hf, rfl⟩ (graph_functional f)

theorem graph_sInfPartial {S : Set (PartialInterp B Q O)} (hS : S.Nonempty) :
    (PartialInterp.sInfPartial S).graph = sInf (PartialInterp.graph '' S) :=
  graph_ofFunctional (functional_sInf_graphs hS)

theorem sInfPartial_isGLB {S : Set (PartialInterp B Q O)} (hS : S.Nonempty) :
    IsGLB S (PartialInterp.sInfPartial S) := by
  constructor
  · intro f hf
    rw [← graph_le_graph, graph_sInfPartial hS]
    exact sInf_le ⟨f, hf, rfl⟩
  · intro x hx
    rw [← graph_le_graph, graph_sInfPartial hS]
    refine le_sInf ?_
    rintro _ ⟨f, hf, rfl⟩
    exact graph_le_graph.2 (hx hf)

theorem functional_sup_graph_iff {f g : PartialInterp B Q O} :
    (f.graph ⊔ g.graph).Functional ↔ f.Compatible g := by
  rw [functional_sup_iff]
  exact ⟨fun ⟨_, _, hC⟩ => hC, fun hC => ⟨graph_functional f, graph_functional g, hC⟩⟩

theorem graph_orElse_of_compatible {f g : PartialInterp B Q O} (h : f.Compatible g) :
    (f.orElse g).graph = f.graph ⊔ g.graph := by
  ext b q o
  simp only [PartialInterp.graph, PartialInterp.orElse, PartialInterp.run_of, RelInterp.sup_apply]
  cases hf : f.run b q with
  | none => simp
  | some o₁ =>
    simp only [Option.some.injEq]
    constructor
    · intro h1; exact Or.inl h1
    · rintro (h1 | h2)
      · exact h1
      · exact h b q o₁ o hf h2

theorem orElse_isLUB {f g : PartialInterp B Q O} (h : f.Compatible g) :
    IsLUB {f, g} (f.orElse g) := by
  constructor
  · rintro x (rfl | rfl)
    · rw [← graph_le_graph, graph_orElse_of_compatible h]; exact le_sup_left
    · rw [← graph_le_graph, graph_orElse_of_compatible h]; exact le_sup_right
  · intro x hx
    rw [← graph_le_graph, graph_orElse_of_compatible h]
    exact sup_le (graph_le_graph.2 (hx (Set.mem_insert f {g})))
      (graph_le_graph.2 (hx (Set.mem_insert_of_mem f rfl)))

theorem compatible_of_le {f g u : PartialInterp B Q O} (hf : f ≤ u) (hg : g ≤ u) :
    f.Compatible g := by
  intro b q o₁ o₂ h₁ h₂
  exact Option.some.inj ((hf b q o₁ h₁).symm.trans (hg b q o₂ h₂))

theorem functional_sSup_graphs_iff {S : Set (PartialInterp B Q O)} :
    (sSup (PartialInterp.graph '' S)).Functional ↔ PartialInterp.PairwiseCompatible S := by
  rw [functional_sSup_iff]
  constructor
  · intro h f hf g hg
    exact h f.graph ⟨f, hf, rfl⟩ g.graph ⟨g, hg, rfl⟩
  · rintro h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    exact h f hf g hg

theorem graph_sSupPartial_of_compatible {S : Set (PartialInterp B Q O)}
    (h : PartialInterp.PairwiseCompatible S) :
    (PartialInterp.sSupPartial S).graph = sSup (PartialInterp.graph '' S) :=
  graph_ofFunctional (functional_sSup_graphs_iff.2 h)

theorem sSupPartial_isLUB {S : Set (PartialInterp B Q O)}
    (h : PartialInterp.PairwiseCompatible S) :
    IsLUB S (PartialInterp.sSupPartial S) := by
  constructor
  · intro f hf
    rw [← graph_le_graph, graph_sSupPartial_of_compatible h]
    exact le_sSup ⟨f, hf, rfl⟩
  · intro x hx
    rw [← graph_le_graph, graph_sSupPartial_of_compatible h]
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    exact graph_le_graph.2 (hx hf)

theorem ofFunctional_mem_iic (f : PartialInterp B Q O) (R : Set.Iic f.graph) :
    PartialInterp.ofFunctional R.1 ≤ f := by
  rw [← graph_le_graph, graph_ofFunctional (functional_anti R.2 (graph_functional f))]
  exact R.2

theorem graph_ofFunctional_iic (f : PartialInterp B Q O) (R : Set.Iic f.graph) :
    (PartialInterp.ofFunctional R.1).graph = R.1 :=
  graph_ofFunctional (functional_anti R.2 (graph_functional f))

theorem restrict_le (f : PartialInterp B Q O) (P : B → Q → Prop) :
    f.restrict P ≤ f := by
  classical
  intro b q o h
  simp only [PartialInterp.restrict, PartialInterp.run_of] at h
  split_ifs at h with hP
  · exact h
  · cases h

/-! ## 5. Conflict and non-existence of common deterministic upper bounds -/

theorem not_exists_ub_of_conflict {f g : PartialInterp B Q O} {b : B} {q : Q} {o₁ o₂ : O}
    (hf : f.run b q = some o₁) (hg : g.run b q = some o₂) (hne : o₁ ≠ o₂) :
    ¬ ∃ u : PartialInterp B Q O, f ≤ u ∧ g ≤ u := by
  rintro ⟨u, hfu, hgu⟩
  exact hne (compatible_of_le hfu hgu b q o₁ o₂ hf hg)

theorem relSup_nonfunctional_of_conflict {f g : PartialInterp B Q O} {b : B} {q : Q} {o₁ o₂ : O}
    (hf : f.run b q = some o₁) (hg : g.run b q = some o₂) (hne : o₁ ≠ o₂) :
    f.graph ≤ f.graph ⊔ g.graph ∧
    g.graph ≤ f.graph ⊔ g.graph ∧
    (f.graph ⊔ g.graph) b q o₁ ∧
    (f.graph ⊔ g.graph) b q o₂ ∧
    ¬ (f.graph ⊔ g.graph).Functional := by
  refine ⟨le_sup_left, le_sup_right, Or.inl hf, Or.inr hg, ?_⟩
  intro hF
  exact hne (hF b q o₁ o₂ (Or.inl hf) (Or.inr hg))

theorem not_exists_top {b : B} {q : Q} {o₁ o₂ : O} (hne : o₁ ≠ o₂) :
    ¬ ∃ u : PartialInterp B Q O, ∀ f : PartialInterp B Q O, f ≤ u := by
  rintro ⟨u, hu⟩
  let f₁ : PartialInterp B Q O := PartialInterp.of fun _ _ => some o₁
  let f₂ : PartialInterp B Q O := PartialInterp.of fun _ _ => some o₂
  exact not_exists_ub_of_conflict (b := b) (q := q) (f := f₁) (g := f₂) rfl rfl hne
    ⟨u, hu f₁, hu f₂⟩

end Silmaril.Proofs.Formats.JsonQuery.Interpreter
