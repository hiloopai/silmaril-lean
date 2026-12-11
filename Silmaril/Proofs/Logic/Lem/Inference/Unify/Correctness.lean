module

public import Silmaril.Logic.Lem.Inference.Unify.Defs

/-! # Decomposition preserves solutions and elimination shrinks variable support -/

public section

namespace Silmaril.Logic.Lem.Inference.Unify.Proofs

variable {H : Type} {ar : H → Nat} {x : Nat} {t : Mono ar} {σ τ : Subst ar}

@[simp] theorem subst_id (t : Mono ar) : t.subst Mono.var = t := by
  induction t <;> simp [Mono.subst, *]

theorem subst_seq (t : Mono ar) (σ τ : Subst ar) :
    t.subst (σ.seq τ) = (t.subst σ).subst τ := by
  induction t <;> simp [Mono.subst, Subst.seq, *]

theorem mem_con {h : H} {ts : Fin (ar h) → Mono ar} :
    x ∈ (Mono.con h ts).vars ↔ ∃ i, x ∈ (ts i).vars := by
  simp [Mono.vars, List.mem_flatten, List.mem_ofFn]
  grind

theorem subst_congr (t : Mono ar) (h : ∀ x ∈ t.vars, σ x = τ x) :
    t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp [Mono.vars])
  | con k ts ih =>
    exact congrArg (Mono.con k) (funext fun i =>
      ih i fun x hx => h x (mem_con.mpr ⟨i, hx⟩))

private def nodes : Mono ar → Nat
  | .var _ => 1
  | .con _ ts => (List.ofFn fun i => nodes (ts i)).sum + 1

private theorem le_sum {k : Nat} {ks : List Nat} (h : k ∈ ks) : k ≤ ks.sum := by
  induction ks with
  | nil => simp at h
  | cons n ns ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

private theorem child_lt (k : H) (ts : Fin (ar k) → Mono ar) (i : Fin (ar k)) :
    nodes (ts i) < nodes (.con k ts) :=
  Nat.lt_succ_of_le (le_sum (List.mem_ofFn.mpr ⟨i, rfl⟩))

private theorem occurs_le (t : Mono ar) (hx : x ∈ t.vars) :
    nodes (σ x) ≤ nodes (t.subst σ) := by
  induction t with
  | var y => simp [Mono.subst, List.mem_singleton.mp hx]
  | con k ts ih =>
    obtain ⟨i, hi⟩ := mem_con.mp hx
    exact Nat.le_trans (ih i hi) (Nat.le_of_lt (child_lt k (fun j => (ts j).subst σ) i))

private theorem occurs_ne (k : H) (ts : Fin (ar k) → Mono ar)
    (hx : x ∈ (Mono.con k ts).vars) : σ x ≠ (Mono.con k ts).subst σ := by
  obtain ⟨i, hi⟩ := mem_con.mp hx
  have h := Nat.lt_of_le_of_lt (occurs_le (σ := σ) (ts i) hi)
    (child_lt k (fun j => (ts j).subst σ) i)
  exact fun e => Nat.ne_of_lt h (congrArg nodes e)

private def Fits (vs : List Nat) (t : Mono ar) : Prop := t.vars ⊆ vs

private def Holds (σ : Subst ar) (bs : Bindings ar) : Prop :=
  ∀ b ∈ bs, σ b.1 = b.2.subst σ

private def Valid (vs : List Nat) (bs : Bindings ar) : Prop :=
  ∀ b ∈ bs, b.1 ∈ vs ∧ Fits vs b.2 ∧ b.1 ∉ b.2.vars

private def Represents (vs : List Nat) (p : Subst ar → Prop) : Option (Bindings ar) → Prop
  | none => ∀ σ, ¬ p σ
  | some bs => Valid vs bs ∧ ∀ σ, p σ ↔ Holds σ bs

variable {vs : List Nat}

private theorem gather_spec {ι : Type} (is : List ι) (f : ι → Option (Bindings ar))
    (p : ι → Subst ar → Prop) (h : ∀ i ∈ is, Represents vs (p i) (f i)) :
    Represents vs (fun σ => ∀ i ∈ is, p i σ) (gather f is) := by
  induction is with
  | nil => simp [gather, Represents, Valid, Holds]
  | cons i is ih =>
    have hi := h i (by simp)
    have hs := ih (fun j hj => h j (by simp [hj]))
    cases ei : f i <;> cases es : gather f is <;>
      simp only [gather, ei, es, bind, Option.bind, pure, Represents, List.forall_mem_cons] at *
    · exact fun σ h => hi σ h.1
    · exact fun σ h => hi σ h.1
    · exact fun σ h => hs σ h.2
    · refine ⟨?_, fun σ => ?_⟩
      · simpa only [Valid, List.forall_mem_append] using And.intro hi.1 hs.1
      · rw [hi.2 σ, hs.2 σ]
        simp only [Holds, List.forall_mem_append]

private theorem orient_spec (hx : x ∈ vs) (ht : Fits vs t) :
    Represents vs (fun σ => σ x = t.subst σ) (orient x t) := by
  cases t with
  | var y =>
    by_cases h : x = y <;>
      simp [orient, h, Represents, Valid, Holds, Mono.subst, Mono.vars, ht, hx]
  | con k ts =>
    by_cases h : x ∈ (Mono.con k ts).vars
    · simp only [orient, h, ↓reduceIte, Represents]
      exact fun σ => occurs_ne k ts h
    · simp [orient, h, Represents, Valid, Holds, ht, hx]

private theorem decompose_spec [DecidableEq H] (a b : Mono ar)
    (ha : Fits vs a) (hb : Fits vs b) :
    Represents vs (fun σ => a.subst σ = b.subst σ) (decompose a b) := by
  induction a generalizing b with
  | var x => exact orient_spec (ha (by simp [Mono.vars])) hb
  | con k ts ih =>
    cases b with
    | var y =>
      simpa only [decompose, Mono.subst, eq_comm] using
        orient_spec (x := y) (hb (by simp [Mono.vars])) ha
    | con l us =>
      by_cases h : k = l
      · subst l
        have hs := gather_spec (List.finRange (ar k)) (fun i => decompose (ts i) (us i))
          (fun i σ => (ts i).subst σ = (us i).subst σ) fun i _ =>
            ih i (us i) (fun _ hm => ha (mem_con.mpr ⟨i, hm⟩))
              (fun _ hm => hb (mem_con.mpr ⟨i, hm⟩))
        simpa [decompose, Mono.subst, funext_iff] using hs
      · simp [decompose, h, Represents, Mono.subst]

private def Covers (vs : List Nat) (cs : Equations ar) : Prop :=
  ∀ e ∈ cs, Fits vs e.1 ∧ Fits vs e.2

private theorem fits_subst (u : Mono ar) (h : ∀ y ∈ u.vars, Fits vs (σ y)) :
    Fits vs (u.subst σ) := by
  induction u with
  | var y => exact h y (by simp [Mono.vars])
  | con k ts ih =>
    intro z hz
    obtain ⟨i, hi⟩ := mem_con.mp hz
    exact ih i (fun y hy => h y (mem_con.mpr ⟨i, hy⟩)) hi

private theorem shrink (ht : Fits vs t) (hx : x ∉ t.vars) {bs : Bindings ar}
    (hv : Valid vs bs) : Covers (vs.erase x) (rewriteRest (Subst.single x t) bs) := by
  have hs (y : Nat) (hy : y ∈ vs) : Fits (vs.erase x) (Subst.single x t y) := by
    unfold Subst.single
    split
    · intro z hz
      have hne : z ≠ x := fun e => hx (e ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (ht hz)
    · rename_i hne
      simpa [Fits, Mono.vars, List.mem_erase_of_ne hne] using hy
  intro e he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
  obtain ⟨hy, hu, _⟩ := hv b hb
  exact ⟨hs _ hy, fits_subst _ (fun z hz => hs z (hu hz))⟩

private theorem rewrite_iff (bs : Bindings ar) :
    Solves τ (rewriteRest σ bs) ↔ Holds (σ.seq τ) bs := by
  simp only [Solves, rewriteRest, List.forall_mem_map, Holds, subst_seq, Subst.seq]

private theorem absorbs (h : σ x = t.subst σ) : (Subst.single x t).seq σ = σ := by
  funext y
  by_cases e : y = x <;> simp [Subst.seq, Subst.single, e, Mono.subst, h]

private theorem eliminates (hx : x ∉ t.vars) :
    (Subst.single x t).seq σ x = t.subst ((Subst.single x t).seq σ) := by
  have h : t.subst (Subst.single x t) = t.subst Mono.var := by
    apply subst_congr
    intro y hy
    have he : y ≠ x := fun e => hx (e ▸ hy)
    simp [Subst.single, he]
  rw [subst_seq, h, subst_id]
  simp [Subst.seq, Subst.single]

private theorem seq_assoc (ρ σ τ : Subst ar) : (ρ.seq σ).seq τ = ρ.seq (σ.seq τ) :=
  funext fun x => (subst_seq (ρ x) σ τ).symm

private def Correct (cs : Equations ar) : Option (Subst ar) → Prop
  | some μ => Principal μ cs
  | none => ∀ σ, ¬ Solves σ cs

private theorem loop_spec [DecidableEq H] {vs : List Nat} (k : Nat) (cs : Equations ar)
    (hb : vs.length ≤ k) (hv : Covers vs cs) : Correct cs (loop k cs) := by
  have hg := gather_spec cs (fun e => decompose e.1 e.2)
    (fun e σ => e.1.subst σ = e.2.subst σ)
    (fun e he => decompose_spec _ _ (hv e he).1 (hv e he).2)
  rw [loop]
  cases eq : gather (fun e => decompose e.1 e.2) cs with
  | none =>
    rw [eq] at hg
    exact hg
  | some bs =>
    rw [eq] at hg
    obtain ⟨valid, iffH⟩ := hg
    cases bs with
    | nil => exact ⟨(iffH _).mpr (by simp [Holds]), fun _ _ => rfl⟩
    | cons b rest =>
      obtain ⟨x, t⟩ := b
      obtain ⟨hx, ht, ho⟩ := valid (x, t) (by simp)
      cases k with
      | zero => simp_all
      | succ n =>
        let s := Subst.single x t
        have hrest : Valid vs rest := fun b hm => valid b (by simp [hm])
        have hbound : (vs.erase x).length ≤ n := by
          rw [List.length_erase_of_mem hx]
          omega
        have recSpec := loop_spec n (rewriteRest s rest) hbound (shrink ht ho hrest)
        have fromSol (σ : Subst ar) (h : Solves σ cs) :
            s.seq σ = σ ∧ Solves σ (rewriteRest s rest) := by
          have hh := (iffH σ).mp h
          have he := absorbs (hh (x, t) (by simp))
          refine ⟨he, (rewrite_iff rest).mpr ?_⟩
          rw [he]
          exact fun b hm => hh b (by simp [hm])
        change Correct cs ((loop n (rewriteRest s rest)).bind fun μ => some (s.seq μ))
        cases er : loop n (rewriteRest s rest) with
        | none =>
          rw [er] at recSpec
          exact fun σ h => recSpec σ (fromSol σ h).2
        | some μ =>
          rw [er] at recSpec
          refine ⟨(iffH _).mpr ?_, fun σ h => ?_⟩
          · rw [Holds, List.forall_mem_cons]
            exact ⟨eliminates ho, (rewrite_iff rest).mp recSpec.1⟩
          · obtain ⟨he, hr⟩ := fromSol σ h
            rw [seq_assoc, recSpec.2 σ hr, he]

theorem substituteOne_eq (x : Nat) (t u : Mono ar) :
    substituteOne x t u = u.subst (Subst.single x t) := by
  unfold substituteOne
  split
  · rfl
  · rename_i absent
    symm
    apply Eq.trans (subst_congr u (τ := Mono.var) ?_) (subst_id u)
    intro y hy
    have : y ≠ x := fun e => absent (e ▸ hy)
    simp [Subst.single, this]

theorem composeOne_eq (x : Nat) (t : Mono ar) (μ : Subst ar) :
    composeOne x t μ = (Subst.single x t).seq μ := by
  funext y
  by_cases h : y = x <;> simp [composeOne, Subst.seq, Subst.single, Mono.subst, h]

theorem sharedLoop_eq [DecidableEq H] (budget : Nat) (cs : Equations ar) :
    sharedLoop budget cs = loop budget cs := by
  induction budget generalizing cs with
  | zero => rw [sharedLoop, loop]
  | succ n ih =>
    rw [sharedLoop, loop]
    generalize gather _ cs = bs
    rcases bs with _ | (_ | ⟨⟨x, t⟩, rest⟩) <;> try rfl
    simp only [bind, Option.bind, substituteOne_eq, composeOne_eq, ih, rewriteRest]

private theorem solve_spec [DecidableEq H] (cs : Equations ar) : Correct cs (solve cs) := by
  unfold solve
  simp only [sharedLoop_eq]
  apply loop_spec _ _ (Nat.le_refl _)
  intro e he
  constructor <;> intro x hx <;>
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e, he, by simp [hx]⟩)

theorem principal [DecidableEq H] {cs : Equations ar} (h : solve cs = some σ) :
    Principal σ cs := by
  simpa only [h, Correct] using solve_spec cs

theorem complete [DecidableEq H] {cs : Equations ar} (h : Solves σ cs) :
    ∃ μ, solve cs = some μ := by
  cases e : solve cs with
  | some μ => exact ⟨μ, rfl⟩
  | none =>
    have no := solve_spec cs
    rw [e] at no
    exact False.elim (no σ h)

end Silmaril.Logic.Lem.Inference.Unify.Proofs
