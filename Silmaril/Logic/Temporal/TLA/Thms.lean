module

public import Silmaril.Logic.Temporal.TLA.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.Stuttering
import Silmaril.Proofs.Logic.Temporal.TLA.Temporal

public section

namespace Silmaril.Logic.Temporal.TLA

universe u v w

variable {S V W : Type u}

namespace Action

/-- The defining equation of `A \cdot B`: a single shared intermediate state. -/
theorem compose_iff (A B : Action S) (s t : S) :
    A.compose B s t ↔ ∃ m, A s m ∧ B m t := Iff.rfl

/-- A composed step enables `A` at its source and ends a `B` step at its target.
The converse fails when the two witnesses differ. -/
theorem compose_separate {A B : Action S} {s t : S} (h : A.compose B s t) :
    A.enabled s ∧ ∃ m, B m t :=
  let ⟨m, hA, hB⟩ := h
  ⟨⟨m, hA⟩, m, hB⟩

theorem enabled_compose (A B : Action S) (s : S) :
    (A.compose B).enabled s ↔ ∃ m, A s m ∧ B.enabled m :=
  ⟨fun ⟨t, m, hA, hB⟩ => ⟨m, hA, t, hB⟩, fun ⟨m, hA, t, hB⟩ => ⟨t, m, hA, hB⟩⟩

/-- The pulled-back successor is the image of a source state: `ENABLED` of a
pullback is target-space enabledness with the witness restricted to the range. -/
theorem enabled_comap_iff (f : S → W) (A : Action W) (s : S) :
    (A.comap f).enabled s ↔ ∃ u, A (f s) u ∧ ∃ t, f t = u :=
  ⟨fun ⟨t, h⟩ => ⟨f t, h, t, rfl⟩, fun ⟨_, h, t, ht⟩ => ⟨t, by subst ht; exact h⟩⟩

/-- A pulled-back successor is a target-space successor. -/
theorem enabled_of_enabled_comap {f : S → W} {A : Action W} {s : S} (h : (A.comap f).enabled s) :
    A.enabled (f s) :=
  let ⟨t, ht⟩ := h
  ⟨f t, ht⟩

/-- Equality holds when every target-space successor at `f s` is an image of `f`. -/
theorem enabled_comap_iff_of_range {f : S → W} {A : Action W} {s : S}
    (h : ∀ u, A (f s) u → ∃ t, f t = u) : (A.comap f).enabled s ↔ A.enabled (f s) :=
  ⟨enabled_of_enabled_comap, fun ⟨u, hu⟩ => (enabled_comap_iff f A s).2 ⟨u, hu, h u hu⟩⟩

/-- A surjective state map satisfies the range hypothesis at every state. -/
theorem enabled_comap_iff_of_surjective {f : S → W} (hf : Function.Surjective f) (A : Action W)
    (s : S) : (A.comap f).enabled s ↔ A.enabled (f s) :=
  enabled_comap_iff_of_range fun u _ => hf u

/-- The range hypothesis cannot be dropped. The diagonal `b ↦ (b, b)` is not
surjective: `x' ≠ y'` is enabled at every target state, but no successor in the
image of the diagonal satisfies it. -/
theorem enabled_comap_diagonal (b : Bool) :
    Action.enabled (fun (_ u : Bool × Bool) => u.1 ≠ u.2) (b, b) ∧
      ¬ (Action.comap (fun c : Bool => (c, c)) fun (_ u : Bool × Bool) => u.1 ≠ u.2).enabled b :=
  ⟨⟨(true, false), Bool.noConfusion⟩, fun ⟨_, h⟩ => h rfl⟩

end Action

namespace Behavior

variable {σ σ' : Behavior S} {H : Behavior S → Prop} {n m : Nat}

/-- The empty prefix extends to an `H` behavior iff `H` is satisfiable. -/
theorem prefixSat_zero : σ.PrefixSat 0 H ↔ ∃ τ, H τ :=
  ⟨fun ⟨τ, _, h⟩ => ⟨τ, h⟩, fun ⟨τ, h⟩ => ⟨τ, fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩⟩

/-- The prefix of length one is the initial state. -/
theorem prefixSat_one : σ.PrefixSat 1 H ↔ ∃ τ, τ 0 = σ 0 ∧ H τ :=
  ⟨fun ⟨τ, hτ, h⟩ => ⟨τ, hτ 0 Nat.zero_lt_one, h⟩,
    fun ⟨τ, h0, h⟩ => ⟨τ, fun i hi => by obtain rfl := Nat.lt_one_iff.1 hi; exact h0, h⟩⟩

/-- A longer extendable prefix has extendable shorter prefixes. -/
theorem prefixSat_of_le (hnm : n ≤ m) (h : σ.PrefixSat m H) : σ.PrefixSat n H :=
  let ⟨τ, hτ, hH⟩ := h
  ⟨τ, fun i hi => hτ i (Nat.lt_of_lt_of_le hi hnm), hH⟩

theorem prefixSat_of_sat (h : H σ) (n : Nat) : σ.PrefixSat n H := ⟨σ, fun _ _ => rfl, h⟩

/-- `PrefixSat` reads only the first `n` states. -/
theorem prefixSat_congr (h : ∀ i, i < n → σ i = σ' i) : σ.PrefixSat n H ↔ σ'.PrefixSat n H :=
  ⟨fun ⟨τ, hτ, hH⟩ => ⟨τ, fun i hi => (hτ i hi).trans (h i hi), hH⟩,
    fun ⟨τ, hτ, hH⟩ => ⟨τ, fun i hi => (hτ i hi).trans (h i hi).symm, hH⟩⟩

theorem closure_of_sat (h : H σ) : σ.closure H := prefixSat_of_sat h

/-- A finite prefix extends to the safety closure iff it extends to the property. -/
theorem prefixSat_closure : σ.PrefixSat n (closure H) ↔ σ.PrefixSat n H :=
  ⟨fun ⟨_, hτ, hc⟩ => let ⟨ν, hν, hH⟩ := hc n; ⟨ν, fun i hi => (hν i hi).trans (hτ i hi), hH⟩,
    fun ⟨τ, hτ, hH⟩ => ⟨τ, hτ, closure_of_sat hH⟩⟩

theorem closure_closure : σ.closure (closure H) ↔ σ.closure H :=
  forall_congr' fun _ => prefixSat_closure

end Behavior

namespace guarantees

open Behavior

variable {F G : Behavior S → Prop} {σ : Behavior S}

/-- The defining equation of `F -+-> G` with its prefix-extension quantifiers spelled out. -/
theorem iff : guarantees F G σ ↔ (F σ → G σ) ∧ ∀ n,
    (∃ τ : Behavior S, (∀ i, i < n → τ i = σ i) ∧ F τ) →
      ∃ τ : Behavior S, (∀ i, i < n + 1 → τ i = σ i) ∧ G τ := Iff.rfl

/-- The §10.7 reading: if the safety property of `F` is not violated by the first `n`
states, then the safety property of `G` is not violated by the first `n + 1`. -/
theorem iff_closure : guarantees F G σ ↔
    (F σ → G σ) ∧ ∀ n, σ.PrefixSat n (closure F) → σ.PrefixSat (n + 1) (closure G) :=
  and_congr Iff.rfl (forall_congr' fun _ => imp_congr prefixSat_closure.symm prefixSat_closure.symm)

theorem imp (h : guarantees F G σ) : F σ → G σ := h.1

/-- If `σ` never violates the safety property of `F`, it never violates that of `G`. -/
theorem closure (h : guarantees F G σ) (hF : σ.closure F) : σ.closure G :=
  fun n => prefixSat_of_le (Nat.le_succ n) (h.2 n (hF n))

/-- The empty prefix: a satisfiable assumption makes the first state extend to `G`. -/
theorem initial (h : guarantees F G σ) (hF : ∃ τ, F τ) : ∃ τ, τ 0 = σ 0 ∧ G τ :=
  prefixSat_one.1 (h.2 0 (prefixSat_zero.2 hF))

/-- An unsatisfiable assumption guarantees anything. -/
theorem of_unsat (hF : ∀ τ, ¬ F τ) : guarantees F G σ :=
  ⟨fun h => absurd h (hF σ), fun _ ⟨τ, _, h⟩ => absurd h (hF τ)⟩

/-- With a valid assumption, `TRUE -+-> G` is `G`. -/
theorem true_left_iff : guarantees (fun _ => True) G σ ↔ G σ :=
  ⟨fun h => h.1 trivial, fun hG => ⟨fun _ => hG, fun _ _ => prefixSat_of_sat hG _⟩⟩

end guarantees

namespace Formula

theorem holds_suffix (p : Formula S) (σ : Behavior S) (n i : Nat) :
    p.Holds (σ.suffix n) i ↔ p.Holds σ (n + i) :=
  Proofs.Logic.Temporal.TLA.holds_suffix p σ n i

theorem sat_suffix (p : Formula S) (σ : Behavior S) (n : Nat) :
    p.Sat (σ.suffix n) ↔ p.Holds σ n := p.holds_suffix σ n 0

theorem holds_disj (p q : Formula S) (σ : Behavior S) (n : Nat) :
    (p.disj q).Holds σ n ↔ p.Holds σ n ∨ q.Holds σ n :=
  Proofs.Logic.Temporal.TLA.holds_disj p q σ n

theorem holds_imp (p q : Formula S) (σ : Behavior S) (n : Nat) :
    (p.imp q).Holds σ n ↔ (p.Holds σ n → q.Holds σ n) :=
  Proofs.Logic.Temporal.TLA.holds_imp p q σ n

theorem holds_existsRigid (p : V → Formula S) (σ : Behavior S) (n : Nat) :
    (Formula.existsRigid p).Holds σ n ↔ ∃ v, (p v).Holds σ n := Iff.rfl

theorem holds_existsFlex (p : Formula (S × V)) (σ : Behavior S) (n : Nat) :
    (Formula.existsFlex p).Holds σ n ↔ hide p.Sat (σ.suffix n) := Iff.rfl

theorem sat_existsFlex (p : Formula (S × V)) (σ : Behavior S) :
    (Formula.existsFlex p).Sat σ ↔ hide p.Sat σ := by
  have h : σ.suffix 0 = σ := funext fun i => congrArg σ (Nat.zero_add i)
  simpa only [h, Sat] using holds_existsFlex p σ 0

theorem sat_forallFlex (p : Formula (S × V)) (σ : Behavior S) :
    (p.forallFlex).Sat σ ↔ ∀ τ, StutterEquiv σ (τ.map Prod.fst) → p.Sat τ := by
  classical
  change ¬(Formula.existsFlex (.neg p)).Sat σ ↔ _
  rw [sat_existsFlex]
  simp only [hide, not_exists, not_and, Formula.Sat, Formula.Holds, Classical.not_not]

theorem holds_forallRigid (p : V → Formula S) (σ : Behavior S) (n : Nat) :
    (Formula.forallRigid p).Holds σ n ↔ ∀ v, (p v).Holds σ n := by
  classical
  simp only [Formula.forallRigid, Formula.Holds, not_exists, Classical.not_not]

theorem holds_eventually (p : Formula S) (σ : Behavior S) (n : Nat) :
    p.eventually.Holds σ n ↔ ∃ j, n ≤ j ∧ p.Holds σ j :=
  Proofs.Logic.Temporal.TLA.holds_eventually p σ n

theorem holds_eventuallyAngle (A : Action S) (f : StateExpr S V) (σ : Behavior S) (n : Nat) :
    (eventuallyAngle A f).Holds σ n ↔ ∃ j, n ≤ j ∧ A.angle f (σ j) (σ (j + 1)) :=
  Proofs.Logic.Temporal.TLA.holds_eventuallyAngle A f σ n

theorem holds_leadsTo (p q : Formula S) (σ : Behavior S) (n : Nat) :
    (p.leadsTo q).Holds σ n ↔
      ∀ i, n ≤ i → p.Holds σ i → ∃ j, i ≤ j ∧ q.Holds σ j :=
  Proofs.Logic.Temporal.TLA.holds_leadsTo p q σ n

/-- Continuous enablement from some point forces recurrent angle steps. -/
theorem holds_weakFair (A : Action S) (f : StateExpr S V) (σ : Behavior S) (n : Nat) :
    (weakFair A f).Holds σ n ↔
      ((∃ i, n ≤ i ∧ ∀ j, i ≤ j → (A.angle f).enabled (σ j)) →
        ∀ i, n ≤ i → ∃ j, i ≤ j ∧ A.angle f (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.holds_weakFair A f σ n

/-- Recurrent enablement forces recurrent angle steps. -/
theorem holds_strongFair (A : Action S) (f : StateExpr S V) (σ : Behavior S) (n : Nat) :
    (strongFair A f).Holds σ n ↔
      ((∀ i, n ≤ i → ∃ j, i ≤ j ∧ (A.angle f).enabled (σ j)) →
        ∀ i, n ≤ i → ∃ j, i ≤ j ∧ A.angle f (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.holds_strongFair A f σ n

/-- `WF_f(A)` is `weakFairWhen` with the enabledness of `⟨A⟩_f` as its test. -/
theorem weakFair_eq_weakFairWhen (A : Action S) (f : StateExpr S V) :
    weakFair A f = weakFairWhen A f (A.angle f).enabled :=
  rfl

/-- Continuous success of the supplied test forces recurrent angle steps. -/
theorem holds_weakFairWhen (A : Action S) (f : StateExpr S V) (enabled : StatePred S)
    (σ : Behavior S) (n : Nat) :
    (weakFairWhen A f enabled).Holds σ n ↔
      ((∃ i, n ≤ i ∧ ∀ j, i ≤ j → enabled (σ j)) →
        ∀ i, n ≤ i → ∃ j, i ≤ j ∧ A.angle f (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.holds_weakFairWhen A f enabled σ n

/-- Through the identity map, the replayed weak fairness is `WF_f(A)` itself. -/
theorem weakFairFrom_id (A : Action S) (f : StateExpr S V) : weakFairFrom id A f = weakFair A f :=
  rfl

/-- The replayed weak fairness: continuous home-space enabledness at the image
forces recurrent host steps whose images are `⟨A⟩_f` steps. -/
theorem holds_weakFairFrom (g : S → W) (A : Action W) (f : StateExpr W V) (σ : Behavior S)
    (n : Nat) :
    (weakFairFrom g A f).Holds σ n ↔
      ((∃ i, n ≤ i ∧ ∀ j, i ≤ j → (A.angle f).enabled (g (σ j))) →
        ∀ i, n ≤ i → ∃ j, i ≤ j ∧ A.angle f (g (σ j)) (g (σ (j + 1)))) :=
  Proofs.Logic.Temporal.TLA.holds_weakFairFrom g A f σ n

/-- WF of the pulled-back action differs from `weakFairFrom` only in its test,
which chooses the successor among the images of `g`. -/
theorem weakFair_comap (g : S → W) (A : Action W) (f : StateExpr W V) :
    weakFair (A.comap g) (fun s => f (g s)) =
      weakFairWhen (A.comap g) (fun s => f (g s)) ((A.angle f).comap g).enabled :=
  rfl

/-- The replayed weak fairness implies WF of the pulled-back action: a
pulled-back successor is a home successor (`Action.enabled_of_enabled_comap`). -/
theorem weakFair_comap_of_weakFairFrom {g : S → W} {A : Action W} {f : StateExpr W V}
    {σ : Behavior S} {n : Nat} (h : (weakFairFrom g A f).Holds σ n) :
    (weakFair (A.comap g) fun s => f (g s)).Holds σ n :=
  Proofs.Logic.Temporal.TLA.weakFair_comap_of_weakFairFrom h

/-- The two readings agree when every image with an `⟨A⟩_f` successor also has
one that is an image: then the replayed WF *is* WF of the pulled-back action, as
the two enabledness tests agree pointwise. `strongFairFrom_eq_of_range` uses the
same pointwise law. -/
theorem weakFairFrom_eq_of_range {g : S → W} {A : Action W} {f : StateExpr W V}
    (range : ∀ s u, A.angle f (g s) u → ∃ t, A.angle f (g s) (g t)) :
    weakFairFrom g A f = weakFair (A.comap g) fun s => f (g s) :=
  Proofs.Logic.Temporal.TLA.weakFairFrom_eq_of_range range

theorem weakFairFrom_iff_of_range {g : S → W} {A : Action W} {f : StateExpr W V}
    (range : ∀ s u, A.angle f (g s) u → ∃ t, A.angle f (g s) (g t)) (σ : Behavior S) (n : Nat) :
    (weakFairFrom g A f).Holds σ n ↔ (weakFair (A.comap g) fun s => f (g s)).Holds σ n :=
  Proofs.Logic.Temporal.TLA.weakFairFrom_iff_of_range range σ n

theorem weakFairFrom_iff_of_surjective {g : S → W} (hg : Function.Surjective g) (A : Action W)
    (f : StateExpr W V) (σ : Behavior S) (n : Nat) :
    (weakFairFrom g A f).Holds σ n ↔ (weakFair (A.comap g) fun s => f (g s)).Holds σ n :=
  weakFairFrom_iff_of_range (fun _ u h => let ⟨t, ht⟩ := hg u; ⟨t, ht ▸ h⟩) σ n

/-- The range hypothesis cannot be dropped. Along the diagonal `c ↦ (c, c)`,
`⟨u' = (TRUE, FALSE)⟩_id` is enabled at every image but no host step takes it:
the replayed WF fails on every behavior, while WF of the pullback, never
enabled, holds on every behavior. -/
theorem weakFairFrom_diagonal (σ : Behavior Bool) :
    ¬ (weakFairFrom (fun c : Bool => (c, c)) (fun (_ u : Bool × Bool) => u = (true, false))
        id).Sat σ ∧
      (weakFair (Action.comap (fun c : Bool => (c, c))
        fun (_ u : Bool × Bool) => u = (true, false)) fun c => id (c, c)).Sat σ :=
  Proofs.Logic.Temporal.TLA.weakFairFrom_diagonal σ

/-- `SF_f(A)` is `strongFairWhen` with the enabledness of `⟨A⟩_f` as its test. -/
theorem strongFair_eq_strongFairWhen (A : Action S) (f : StateExpr S V) :
    strongFair A f = strongFairWhen A f (A.angle f).enabled :=
  rfl

/-- Recurrent success of the supplied test forces recurrent angle steps. -/
theorem holds_strongFairWhen (A : Action S) (f : StateExpr S V) (enabled : StatePred S)
    (σ : Behavior S) (n : Nat) :
    (strongFairWhen A f enabled).Holds σ n ↔
      ((∀ i, n ≤ i → ∃ j, i ≤ j ∧ enabled (σ j)) →
        ∀ i, n ≤ i → ∃ j, i ≤ j ∧ A.angle f (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.holds_strongFairWhen A f enabled σ n

/-- With the same steps and test, the SF cadence implies the WF cadence. -/
theorem strongFairWhen_implies_weakFairWhen {A : Action S} {f : StateExpr S V}
    {enabled : StatePred S} {σ : Behavior S} {n : Nat} (h : (strongFairWhen A f enabled).Holds σ n) :
    (weakFairWhen A f enabled).Holds σ n :=
  Proofs.Logic.Temporal.TLA.strongFairWhen_implies_weakFairWhen h

/-- Through the identity map, the replayed strong fairness is `SF_f(A)` itself. -/
theorem strongFairFrom_id (A : Action S) (f : StateExpr S V) :
    strongFairFrom id A f = strongFair A f :=
  rfl

/-- The replayed strong fairness: recurrent home-space enabledness at the image
forces recurrent host steps whose images are `⟨A⟩_f` steps. -/
theorem holds_strongFairFrom (g : S → W) (A : Action W) (f : StateExpr W V) (σ : Behavior S)
    (n : Nat) :
    (strongFairFrom g A f).Holds σ n ↔
      ((∀ i, n ≤ i → ∃ j, i ≤ j ∧ (A.angle f).enabled (g (σ j))) →
        ∀ i, n ≤ i → ∃ j, i ≤ j ∧ A.angle f (g (σ j)) (g (σ (j + 1)))) :=
  Proofs.Logic.Temporal.TLA.holds_strongFairFrom g A f σ n

/-- The replayed SF and WF share their steps and test (`weakFairFrom`). -/
theorem strongFairFrom_implies_weakFairFrom {g : S → W} {A : Action W} {f : StateExpr W V}
    {σ : Behavior S} {n : Nat} (h : (strongFairFrom g A f).Holds σ n) :
    (weakFairFrom g A f).Holds σ n :=
  strongFairWhen_implies_weakFairWhen h

/-- SF of the pulled-back action differs from `strongFairFrom` only in its test. -/
theorem strongFair_comap (g : S → W) (A : Action W) (f : StateExpr W V) :
    strongFair (A.comap g) (fun s => f (g s)) =
      strongFairWhen (A.comap g) (fun s => f (g s)) ((A.angle f).comap g).enabled :=
  rfl

/-- The replayed strong fairness implies SF of the pulled-back action. -/
theorem strongFair_comap_of_strongFairFrom {g : S → W} {A : Action W} {f : StateExpr W V}
    {σ : Behavior S} {n : Nat} (h : (strongFairFrom g A f).Holds σ n) :
    (strongFair (A.comap g) fun s => f (g s)).Holds σ n :=
  Proofs.Logic.Temporal.TLA.strongFair_comap_of_strongFairFrom h

/-- Under the range hypothesis of `weakFairFrom_eq_of_range`, the replayed SF is
SF of the pulled-back action. -/
theorem strongFairFrom_eq_of_range {g : S → W} {A : Action W} {f : StateExpr W V}
    (range : ∀ s u, A.angle f (g s) u → ∃ t, A.angle f (g s) (g t)) :
    strongFairFrom g A f = strongFair (A.comap g) fun s => f (g s) :=
  Proofs.Logic.Temporal.TLA.strongFairFrom_eq_of_range range

theorem strongFairFrom_iff_of_range {g : S → W} {A : Action W} {f : StateExpr W V}
    (range : ∀ s u, A.angle f (g s) u → ∃ t, A.angle f (g s) (g t)) (σ : Behavior S) (n : Nat) :
    (strongFairFrom g A f).Holds σ n ↔ (strongFair (A.comap g) fun s => f (g s)).Holds σ n := by
  rw [strongFairFrom_eq_of_range range]

theorem strongFairFrom_iff_of_surjective {g : S → W} (hg : Function.Surjective g) (A : Action W)
    (f : StateExpr W V) (σ : Behavior S) (n : Nat) :
    (strongFairFrom g A f).Holds σ n ↔ (strongFair (A.comap g) fun s => f (g s)).Holds σ n :=
  strongFairFrom_iff_of_range (fun _ u h => let ⟨t, ht⟩ := hg u; ⟨t, ht ▸ h⟩) σ n

theorem strongFair_implies_weakFair (A : Action S) (f : StateExpr S V) (σ : Behavior S) (n : Nat) :
    (strongFair A f).Holds σ n → (weakFair A f).Holds σ n :=
  Proofs.Logic.Temporal.TLA.strongFair_implies_weakFair A f σ n

/-- Induct on steps, including all steps preserving the observation `f`. -/
theorem spec_invariant {init p : StatePred S} {next : Action S} {f : StateExpr S V}
    (live : Formula S) (initial : ∀ s, init s → p s)
    (preserve : ∀ s t, p s → next.bracket f s t → p t) :
    (spec init next f live).Entails (.always (.state p)) :=
  Proofs.Logic.Temporal.TLA.spec_invariant live initial preserve

/-- A semantic weak-fairness progress rule. While waiting in `p`, allowed steps
maintain `p` or reach `q`, and the enabled fair angle action establishes `q`. -/
theorem weakFair_progress {p q : StatePred S} {next A : Action S}
    {f : StateExpr S V} {g : StateExpr S W}
    (waiting : ∀ s t, p s → next.bracket f s t → p t ∨ q t)
    (progress : ∀ s t, p s → A.angle g s t → q t)
    (enabled : ∀ s, p s → (A.angle g).enabled s) :
    (conj (.alwaysBracket next f) (weakFair A g)).Entails ((state p).leadsTo (.state q)) :=
  Proofs.Logic.Temporal.TLA.weakFair_progress waiting progress enabled

/-- Formula evaluation commutes with retiming at corresponding instants. -/
theorem holds_retime (p : Formula S) (σ : Behavior S) (r : Retiming) (i : Nat) :
    p.Holds (σ.retime r) i ↔ p.Holds σ (r.index i) :=
  Proofs.Logic.Temporal.TLA.holds_retime p σ r i

theorem sat_stutterInvariant (p : Formula S) : StutterInvariant p.Sat :=
  Proofs.Logic.Temporal.TLA.sat_stutterInvariant p

end Formula

namespace Retiming

/-- Every original edge at or after `r.index i` is reached by an advancing step. -/
theorem crosses (r : Retiming) {i j : Nat} (h : r.index i ≤ j) :
    ∃ k, i ≤ k ∧ r.index k = j ∧ r.index (k + 1) = j + 1 :=
  Proofs.Logic.Temporal.TLA.retiming_crosses r h

end Retiming

namespace StutterEquiv

theorem refl (σ : Behavior S) : StutterEquiv σ σ :=
  Proofs.Logic.Temporal.TLA.stutter_refl σ

theorem retime (σ : Behavior S) (r : Retiming) : StutterEquiv σ (σ.retime r) :=
  Proofs.Logic.Temporal.TLA.stutter_retime σ r

theorem symm {σ τ : Behavior S} (h : StutterEquiv σ τ) : StutterEquiv τ σ :=
  Proofs.Logic.Temporal.TLA.stutter_symm h

theorem trans {σ τ ρ : Behavior S} (h : StutterEquiv σ τ) (h' : StutterEquiv τ ρ) :
    StutterEquiv σ ρ :=
  Proofs.Logic.Temporal.TLA.stutter_trans h h'

theorem map {V : Type v} (f : S → V) {σ τ : Behavior S} (h : StutterEquiv σ τ) :
    StutterEquiv (σ.map f) (τ.map f) :=
  Proofs.Logic.Temporal.TLA.stutter_map f h

theorem suffix_retime (σ : Behavior S) (r : Retiming) (i : Nat) :
    StutterEquiv ((σ.retime r).suffix i) (σ.suffix (r.index i)) :=
  Proofs.Logic.Temporal.TLA.stutter_suffix_retime σ r i

end StutterEquiv

theorem hide_stutterInvariant {V : Type v} (p : Behavior (S × V) → Prop) :
    StutterInvariant (hide p) :=
  Proofs.Logic.Temporal.TLA.hide_stutterInvariant p

/-- Pulling a hiding operand back along a visible-state map commutes with hiding.
The reverse direction uses a common expansion and repeats the witness's hidden
values along its own clock. -/
theorem hide_map_iff {T : Type w} {V : Type v} (f : T → S) {p : Behavior (S × V) → Prop}
    (hp : StutterInvariant p) (σ : Behavior T) :
    hide (fun τ => p (τ.map fun z => (f z.1, z.2))) σ ↔ hide p (σ.map f) :=
  Proofs.Logic.Temporal.TLA.hide_map_iff f hp σ

/-- For stutter-invariant operands, visible hiding agrees with the full-state
clause in Lamport's paper (§8.2, equation 49), using product states. -/
theorem hide_iff_lamport {V : Type v} {p : Behavior (S × V) → Prop} (hp : StutterInvariant p)
    (σ : Behavior (S × V)) :
    hide p (σ.map Prod.fst) ↔
      ∃ ρ τ : Behavior (S × V), StutterEquiv σ ρ ∧ ρ.map Prod.fst = τ.map Prod.fst ∧ p τ :=
  Proofs.Logic.Temporal.TLA.hide_iff_lamport hp σ

/-- The universal dual of `hide_map_iff`: every stutter-equivalent extension of `σ`
satisfies the pulled-back operand iff every one of the image `σ.map f` satisfies it. -/
theorem forall_hide_map_iff {T : Type w} {V : Type v} (f : T → S) {p : Behavior (S × V) → Prop}
    (hp : StutterInvariant p) (σ : Behavior T) :
    (∀ τ : Behavior (T × V), StutterEquiv σ (τ.map Prod.fst) → p (τ.map fun z => (f z.1, z.2))) ↔
      ∀ τ : Behavior (S × V), StutterEquiv (σ.map f) (τ.map Prod.fst) → p τ :=
  Proofs.Logic.Temporal.TLA.forall_hide_map_iff f hp σ

namespace Formula

/-- `\EE` of a formula read through a visible-state map is `\EE` of the formula at
the image (book §§16.2.4, 17.8). The binder is explicit, so unlike ENABLED it
commutes with the map: substitution needs only to rename it apart. -/
theorem sat_existsFlex_map_iff {T : Type u} (f : T → S) (p : Formula (S × V)) (σ : Behavior T) :
    hide (fun τ => p.Sat (τ.map fun z => (f z.1, z.2))) σ ↔ p.existsFlex.Sat (σ.map f) := by
  rw [sat_existsFlex]; exact hide_map_iff f (sat_stutterInvariant p) σ

/-- The same law for `\AA`, defined as `¬\EE ¬` (book §16.2.4). -/
theorem sat_forallFlex_map_iff {T : Type u} (f : T → S) (p : Formula (S × V)) (σ : Behavior T) :
    (∀ τ : Behavior (T × V), StutterEquiv σ (τ.map Prod.fst) → p.Sat (τ.map fun z => (f z.1, z.2))) ↔
      p.forallFlex.Sat (σ.map f) := by
  rw [sat_forallFlex]; exact forall_hide_map_iff f (sat_stutterInvariant p) σ

/-- `\AA` checks in particular every extension with exactly the visible projection.
The converse fails: a witness may need an inserted stutter step for a hidden-only change. -/
theorem forallFlex_exact {p : Formula (S × V)} {σ : Behavior S} (h : p.forallFlex.Sat σ)
    (τ : Behavior (S × V)) (hτ : τ.map Prod.fst = σ) : p.Sat τ :=
  (sat_forallFlex p σ).1 h τ (by rw [hτ]; exact StutterEquiv.refl σ)

end Formula

end Silmaril.Logic.Temporal.TLA
