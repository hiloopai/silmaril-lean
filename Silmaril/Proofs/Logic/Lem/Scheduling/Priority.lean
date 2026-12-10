module

public import Silmaril.Logic.Lem.Scheduling.Defs

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
open Surface (File)

variable {seen : List String} {xs ys : List File} {f : File} {x : String} {reg : Registry}

theorem lookup_none : reg.lookup x = none ↔ x ∉ reg.map Prod.fst := by
  rw [List.lookup_eq_none_iff]; simp only [List.mem_map, bne_iff_ne]; grind only

theorem ready : Ready reg f ↔ dependencies f ⊆ reg.map Prod.fst := by
  simp only [Ready, Option.isSome_iff_ne_none, ne_eq, lookup_none, Classical.not_not]
  rfl

theorem pick_of_first (h : First (reg.map Prod.fst) xs f ys) :
    ∃ p, pickReady reg xs = some p ∧ p.file = f ∧ p.rest = ys := by
  induction h with
  | here h => simp [pickReady, ready.mpr h]
  | skip hn _ ih =>
    obtain ⟨p, hp, eq, er⟩ := ih
    simp [pickReady, mt ready.mp hn, hp, eq, er]

theorem first_of_pick {p : Pick reg xs} (h : pickReady reg xs = some p) :
    First (reg.map Prod.fst) xs p.file p.rest := by
  induction xs with
  | nil => cases h
  | cons f fs ih =>
    by_cases hr : Ready reg f
    · simp [pickReady, hr] at h; subst p
      exact .here (ready.mp hr)
    · cases eq : pickReady reg fs with
      | none => simp [pickReady, hr, eq] at h
      | some q =>
        simp [pickReady, hr, eq] at h; subst p
        exact .skip (mt ready.mpr hr) (ih eq)

theorem missing_iff : missing reg f = some x ↔ Least (reg.map Prod.fst) f x := by
  simp only [missing, List.min?_eq_some_iff, List.mem_filter, Option.isNone_iff_eq_none, lookup_none, Least]
  grind only

theorem least_exists (h : ¬dependencies f ⊆ seen) : ∃ x, Least seen f x := by
  let names := (dependencies f).filter (fun x => !seen.contains x)
  have mem (x) : x ∈ names ↔ x ∈ dependencies f ∧ x ∉ seen := by simp [names]
  cases eq : names.min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp eq
    simp only [empty, List.not_mem_nil, false_iff] at mem
    exact (h (fun y hy => Classical.byContradiction fun hn => mem y ⟨hy, hn⟩)).elim
  | some x =>
    obtain ⟨hx, least⟩ := List.min?_eq_some_iff.mp eq
    exact ⟨x, (mem x).mp hx |>.1, (mem x).mp hx |>.2, fun y hy hn => least y ((mem y).mpr ⟨hy, hn⟩)⟩

theorem located (h : Located x xs f ys) : locate x xs = some ⟨(f, ys), h⟩ := by
  induction h with
  | here h => simp [locate, h]
  | skip hn _ ih => simp [locate, hn, ih]

theorem located_exists (mem : f ∈ xs) (hn : moduleName f = some x) (nd : (xs.map moduleName).Nodup) :
    ∃ rest, Located x xs f rest := by
  induction xs with
  | nil => simp at mem
  | cons g gs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨gs, .here hn⟩
    obtain ⟨notin, distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨rest, sub⟩ := ih mem distinct
    exact ⟨_, .skip (fun eq => notin (List.mem_map.mpr ⟨_, mem, hn.trans eq.symm⟩)) sub⟩

theorem pull_perm {n} (h : Pull seen n xs f ys) : xs.Perm (f :: ys) := by
  induction h with
  | here => exact .refl _
  | promote _ loc _ ih => exact (loc.perm.cons _).trans ((List.Perm.swap ..).trans ih)

theorem pull_ready {n} (h : Pull seen n xs f ys) : dependencies f ⊆ seen := by
  induction h <;> assumption

theorem pull_unique {n g zs} (h : Pull seen n xs f ys) (k : Pull seen n xs g zs) :
    f = g ∧ ys = zs := by
  induction h generalizing g zs with
  | here h => cases k with
    | here => exact ⟨rfl, rfl⟩
    | promote least => exact (least.2.1 (h least.1)).elim
  | promote least loc _ ih => cases k with
    | here h => exact (least.2.1 (h least.1)).elim
    | promote least' loc' tail =>
      have eq := Std.Antisymm.antisymm _ _ (least.2.2 _ least'.1 least'.2.1)
        (least'.2.2 _ least.1 least.2.1)
      cases eq
      have same := congrArg Subtype.val (Option.some.inj ((located loc).symm.trans (located loc')))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ih tail

theorem pull_of {n} (h : Pull (reg.map Prod.fst) n xs f ys) :
    ∃ p, pull reg n xs = some p ∧ p.file = f ∧ p.rest = ys := by
  induction h with
  | here hr => simp [pull, ready.mpr hr]
  | @promote n x g gs b tail a rest least loc _ ih =>
    have blocked : ¬Ready reg g := fun hr => least.2.1 (ready.mp hr least.1)
    obtain ⟨p, hp, ef, er⟩ := ih
    simp [pull, blocked, missing_iff.mpr least, located loc, hp, ef, er]

theorem of_pull {n} {p : Pick reg xs} (h : pull reg n xs = some p) :
    Pull (reg.map Prod.fst) n xs p.file p.rest := by
  induction n generalizing xs with
  | zero => cases h
  | succ n ih =>
    cases xs with
    | nil => cases h
    | cons f fs =>
      by_cases hr : Ready reg f
      · simp [pull, hr] at h; subst p
        exact .here (ready.mp hr)
      cases mx : missing reg f with
      | none => simp [pull, hr, mx] at h
      | some x =>
        cases eq : locate x fs with
        | none => simp [pull, hr, mx, eq] at h
        | some u =>
          cases he : pull reg n (u.val.1 :: f :: u.val.2) with
          | none => simp [pull, hr, mx, eq, he] at h
          | some p' =>
            simp [pull, hr, mx, eq, he] at h
            subst p
            exact .promote (missing_iff.mp mx) u.property (ih he)

/-- A missing dependency of a file in a legal order occurs strictly earlier. -/
private theorem prior {pre post : List File} (order : Ordered seen (pre ++ f :: post))
    (hx : x ∈ dependencies f) (hm : x ∉ seen) : ∃ a ∈ pre, moduleName a = some x := by
  induction pre generalizing seen with
  | nil =>
    cases order with
    | cons _ _ deps _ => exact (hm (deps _ hx)).elim
  | cons g gs ih =>
    cases order with
    | @cons _ name _ _ hn _ _ tail =>
      by_cases eq : x = name
      · exact ⟨g, .head _, eq.symm ▸ hn⟩
      obtain ⟨a, ha, he⟩ := ih tail (by simp [eq, hm])
      exact ⟨a, .tail _ ha, he⟩

/-- Bound the number of promotions by the head's index in any legal order. -/
theorem pull_bound {n : Nat} {pre post : List File} (order : Ordered seen (pre ++ f :: post))
    (perm : (f :: xs).Perm (pre ++ f :: post)) (nd : ((f :: xs).map moduleName).Nodup)
    (fuel : pre.length < n) : ∃ a rest, Pull seen n (f :: xs) a rest := by
  induction n generalizing f xs pre post with
  | zero => omega
  | succ n ih =>
    by_cases done : dependencies f ⊆ seen
    · exact ⟨_, _, .here done⟩
    obtain ⟨x, hm⟩ := least_exists done
    obtain ⟨g, hg, hn⟩ := prior order hm.1 hm.2.1
    have others : xs.Perm (pre ++ post) := (perm.trans List.perm_middle).cons_inv
    obtain ⟨tail, loc⟩ := located_exists (others.mem_iff.mpr (List.mem_append_left _ hg)) hn
      (List.nodup_cons.mp nd).2
    have move : (f :: xs).Perm (g :: f :: tail) := (loc.perm.cons _).trans (.swap ..)
    obtain ⟨earlier, later, rfl⟩ := List.append_of_mem hg
    simp only [List.append_assoc, List.cons_append] at order perm
    have lt : earlier.length < n := by simp only [List.length_append, List.length_cons] at fuel; omega
    obtain ⟨a, rest, take⟩ := ih order (move.symm.trans perm) ((move.map _).nodup_iff.mp nd) lt
    exact ⟨a, rest, .promote hm loc take⟩

theorem next_of_order (order : Ordered seen ys) (perm : xs.Perm ys)
    (nd : (xs.map moduleName).Nodup) (ne : xs ≠ []) : ∃ f rest, Next seen xs f rest := by
  cases xs with
  | nil => contradiction
  | cons f fs =>
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (perm.mem_iff.mp (List.mem_cons_self ..))
    have lt : pre.length < (f :: fs).length := by rw [perm.length_eq]; simp
    exact pull_bound order perm nd lt

theorem next_perm (h : Next seen xs f ys) : xs.Perm (f :: ys) := pull_perm h

theorem next_deps (h : Next seen xs f ys) : dependencies f ⊆ seen := pull_ready h

theorem pick_of_next (h : Next (reg.map Prod.fst) xs f ys) :
    ∃ p, pick reg xs = some p ∧ p.file = f ∧ p.rest = ys :=
  pull_of h

end Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
