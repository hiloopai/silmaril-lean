module

public import Silmaril.Machine.BPF.Comparison.Defs
import Silmaril.Proofs.Machine.BPF.Comparison.Prune

public section
namespace Silmaril.Proofs.Machine.BPF.Comparison
open Silmaril.Machine.BPF.Comparison Silmaril.Machine.BPF.Verifier

universe u
variable {A : Type u} [DecidableEq A] {entry : A} {step : Transfer A} {cert pool : List A}

private theorem staysInside (ok : checkCert entry step cert) (n : Nat) (todo seen : List A)
    (ht : todo ⊆ cert) (hs : seen ⊆ cert) : explore step n todo seen ⊆ cert := by
  induction n generalizing todo seen with
  | zero => exact hs
  | succ n ih =>
    cases todo with
    | nil => exact hs
    | cons a rest =>
      have ha := ht (.head rest)
      have tail : rest ⊆ cert := fun _ h => ht (.tail a h)
      simp only [explore]
      split
      · exact ih _ _ tail hs
      · have next := (closedAt_iff.mp ((cert_iff.mp ok).2 a ha)).2
        exact ih _ _ (by simpa using And.intro next tail) (by simpa using And.intro ha hs)

theorem explored_subset (ok : checkCert entry step cert) (n : Nat) :
    explore step n [entry] [] ⊆ cert :=
  staysInside ok n _ _ (by simpa using (cert_iff.mp ok).1) (by simp)

private theorem extendsSeen (n : Nat) (todo seen : List A) :
    seen ⊆ explore step n todo seen := by
  induction n generalizing todo seen with
  | zero => exact fun _ h => h
  | succ n ih =>
    cases todo with
    | nil => exact fun _ h => h
    | cons a rest =>
      simp only [explore]
      split
      · exact ih _ _
      · exact fun _ h => ih _ _ (.tail a h)

private theorem explore_mono {m n : Nat} (le : m ≤ n) (todo seen : List A) :
    explore step m todo seen ⊆ explore step n todo seen := by
  induction m generalizing n todo seen with
  | zero => exact extendsSeen n todo seen
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases todo with
      | nil => exact fun _ h => h
      | cons a rest =>
        simp only [explore]
        split <;> exact ih (by omega) _ _

/-- If some closed certificate lies in the discovered nodes, it already contains them all. -/
theorem verify_iff_within (n : Nat) :
    verify entry step n = true ↔ Within entry step (explore step n [entry] []) := by
  constructor
  · intro ok
    exact ⟨_, fun _ h => h, ok⟩
  · rintro ⟨cert, sub, ok⟩
    obtain ⟨first, closed⟩ := cert_iff.mp ok
    exact cert_iff.mpr ⟨sub first, fun a ha =>
      closedAt_mono sub (closed a (explored_subset ok n ha))⟩

theorem verify_mono {m n : Nat} (le : m ≤ n) (ok : verify entry step m) :
    verify entry step n :=
  (verify_iff_within n).mpr ⟨_, explore_mono le _ _, ok⟩

/-- Every obligation generated so far has either been processed or is queued. -/
private def Frontier (entry : A) (step : Transfer A) (todo seen : List A) : Prop :=
  ∀ b, b = entry ∨ (∃ a ∈ seen, b ∈ (step a).getD []) → b ∈ seen ∨ b ∈ todo

private theorem finished (ok : checkCert entry step cert) {seen : List A}
    (hs : seen ⊆ cert) (front : Frontier entry step [] seen) :
    checkCert entry step seen := by
  have inside : ∀ b, b = entry ∨ (∃ a ∈ seen, b ∈ (step a).getD []) → b ∈ seen := by
    simpa [Frontier] using front
  refine cert_iff.mpr ⟨inside entry (.inl rfl), fun a ha => ?_⟩
  have valid := (closedAt_iff.mp ((cert_iff.mp ok).2 a (hs ha))).1
  exact closedAt_iff.mpr ⟨valid, fun b hb => inside b (.inr ⟨a, ha, hb⟩)⟩

/-- Each pop spends one unit of potential. On a first visit, removing one
occurrence from the reserve pays for all newly queued successors. -/
private theorem sufficient (ok : checkCert entry step cert) (n : Nat)
    (todo seen reserve : List A) (ht : todo ⊆ cert) (hs : seen ⊆ cert)
    (unseen : ∀ a ∈ cert, a ∈ seen ∨ a ∈ reserve)
    (front : Frontier entry step todo seen)
    (bound : todo.length + edges step reserve ≤ n) :
    checkCert entry step (explore step n todo seen) := by
  induction n generalizing todo seen reserve with
  | zero =>
    have : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst todo
    exact finished ok hs front
  | succ n ih =>
    cases todo with
    | nil => exact finished ok hs front
    | cons a rest =>
      have ha := ht (.head rest)
      have tail : rest ⊆ cert := fun _ h => ht (.tail a h)
      simp only [List.length_cons] at bound
      simp only [explore]
      split
      · rename_i visited
        apply ih rest seen reserve tail hs unseen _ (by omega)
        intro b obligation
        rcases front b obligation with done | queued
        · exact .inl done
        · rcases List.mem_cons.mp queued with rfl | later
          · exact .inl visited
          · exact .inr later
      · rename_i fresh
        obtain ⟨l, r, rfl⟩ := List.append_of_mem ((unseen a ha).resolve_left fresh)
        have next := (closedAt_iff.mp ((cert_iff.mp ok).2 a ha)).2
        apply ih _ _ (l ++ r) (by simpa using And.intro next tail) (by simpa using And.intro ha hs)
        · intro b hb
          have old := unseen b hb
          simp only [List.mem_cons, List.mem_append] at old ⊢
          grind
        · intro b obligation
          by_cases child : b ∈ (step a).getD []
          · exact .inr (List.mem_append_left _ child)
          have old : b = entry ∨ ∃ c ∈ seen, b ∈ (step c).getD [] := by
            rcases obligation with first | ⟨c, hc, edge⟩
            · exact .inl first
            · rcases List.mem_cons.mp hc with rfl | prev
              · contradiction
              · exact .inr ⟨c, prev, edge⟩
          have queued := front b old
          simp only [List.mem_cons, List.mem_append] at queued ⊢
          grind
        · simp only [edges, List.length_append, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons] at bound ⊢
          omega

theorem verify_of_within (ok : Within entry step pool) {n : Nat} (enough : budget step pool ≤ n) :
    verify entry step n := by
  obtain ⟨cert, sub, valid⟩ := ok
  apply sufficient valid n [entry] [] pool (by simpa using (cert_iff.mp valid).1) (by simp)
  · exact fun _ h => .inr (sub h)
  · simp [Frontier]
  · exact enough

theorem workCheck_iff : workCheck entry step pool = true ↔ Within entry step pool := by
  simp only [workCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨valid, sub⟩
    exact ⟨_, sub, valid⟩
  · intro inside
    refine ⟨verify_of_within inside (Nat.le_refl _), ?_⟩
    obtain ⟨cert, sub, ok⟩ := inside
    exact fun _ h => sub (explored_subset ok _ h)

end Silmaril.Proofs.Machine.BPF.Comparison
