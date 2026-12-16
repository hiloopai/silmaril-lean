module

public import Silmaril.SSA.SSAClosure.Scope.Defs

/-! Name resolution at the literal, independent of any dynamic call path. -/

public section

namespace SSA.Closure.Scope.Proofs

open SSA.Ord

variable {S : Sig} {T : S.Ty → Type}

theorem name_mem (xs : List (Sigma T)) {A : S.Ty} (i : Var (ctx xs) A) :
    ⟨A, name xs i⟩ ∈ xs := by
  induction xs generalizing A with
  | nil => exact nomatch i
  | cons x xs ih =>
    cases i with
    | z => exact List.mem_cons_self
    | s j => exact List.mem_cons_of_mem _ (ih j)

theorem name_lookup [DecidableEq (Sigma T)] (x : Sigma T) (ys : List (Sigma T)) (h : x ∈ ys) :
    name ys (lookup x ys h) = x.2 := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    unfold lookup
    split
    · subst y; rfl
    · exact ih _

theorem name_inj {xs : List (Sigma T)} (h : xs.Nodup) : Inj (name xs) := by
  induction xs with
  | nil => exact fun _ i => nomatch i
  | cons x xs ih =>
    obtain ⟨hn, hs⟩ := List.nodup_cons.mp h
    have ne (i : Var (ctx xs) x.1) : name xs i ≠ x.2 := by
      intro e
      have hi := name_mem xs i
      rw [e] at hi
      exact hn hi
    intro A i j eq
    cases i <;> cases j
    · rfl
    · exact (ne _ eq.symm).elim
    · exact (ne _ eq).elim
    · exact congrArg Var.s (ih hs _ _ eq)

theorem subset_of_np [DecidableEq (Sigma T)] {xs ys : List (Sigma T)}
    (ρ : Ren (ctx xs) (ctx ys)) (h : NP (name xs) (name ys) ρ) : xs ⊆ ys := by
  intro x hx
  have hy := name_mem ys (ρ (lookup x xs hx))
  rw [h, name_lookup] at hy
  exact hy

variable {B X Y : Type} {F : Flow B X Y} {n p : Option B} {b : B}
  {D : B → Option B} {x : X}

theorem capture_owner (tree : F.IsDer D) (ref : F.edge n b)
    (live : x ∈ F.live (some b)) (owner : x ∈ F.bound p) :
    p = n ∨ Flow.SAnc D p n ∧ F.SDom p n := by
  by_cases h : x ∈ F.bound n
  · exact .inl (F.bound_disj owner h)
  rcases Flow.live_scope tree n (.back ref live h) with inp | ⟨q, hq, bound⟩
  · exact (F.inp_disj inp owner).elim
  · have eq := F.bound_disj owner bound
    subst q
    exact .inr ⟨hq, tree.sanc_sdom hq⟩

theorem capture_dominates (entry : F.live none ⊆ F.inp) (ref : F.edge n b)
    (live : x ∈ F.live (some b)) (owner : x ∈ F.bound p) : F.Dom p n := by
  by_cases h : n = p
  · subst n
    exact Flow.dom_refl _
  · have hn := Flow.nests_edge (.single ⟨x, owner, live⟩) ref h
    exact fun _ hl => List.mem_of_mem_tail (Flow.nests_mem_tail entry hn hl)

variable [Fintype B] [DecidableEq B]
  [∀ n x, Decidable (x ∈ F.use n)] [∀ n x, Decidable (x ∈ F.bound n)]
  [∀ n y, Decidable (y ∈ F.jump n)]

theorem mem_captures (xs : List X) : x ∈ captures F xs n ↔ x ∈ xs ∧ x ∈ F.live n := by
  simp only [captures, List.mem_filter, decide_eq_true_eq, Flow.mem_liveBlocks]

theorem captures_iff (ref : F.edge n b) (xs now : List X)
    (covers : ∀ x ∈ F.live (some b), x ∈ xs) (incoming : ∀ x ∈ F.live n, x ∈ now) :
    captures F xs (some b) ⊆ now ↔ ∀ x ∈ F.live (some b), x ∈ F.bound n → x ∈ now := by
  constructor
  · exact fun h x hv _ => h ((mem_captures xs).mpr ⟨covers x hv, hv⟩)
  · intro localOK x hx
    have hv := ((mem_captures xs).mp hx).2
    by_cases h : x ∈ F.bound n
    · exact localOK x hv h
    · exact incoming x (.back ref hv h)

end SSA.Closure.Scope.Proofs
