module

public import Silmaril.Logic.Lem.Shallow.Checkpoint.Defs
public import Silmaril.Logic.Lem.Scheduling.Thms
public import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Elaboration.Thms
import all Silmaril.Logic.Lem.Elaboration.Code.Check
import all Silmaril.Logic.Lem.Elaboration.Defs

/-! # Equality of staged and ordinary linker results -/

public section
namespace Silmaril.Logic.Lem.Shallow.Checkpoint.Proofs
open Elaboration
section Batches
variable {α : Type 1}

private theorem assoc {A B C : Type _} (a : Check A) (b : A → Check B) (c : B → Check C) :
    (a.bind b).bind c = a.bind (fun x => (b x).bind c) := by cases a <;> rfl
private theorem left {A B : Type _} (a : A) (b : A → Check B) :
    (Except.ok a).bind b = b a := rfl
private theorem same {A B : Type _} {a : Check A} {l r : A → Check B}
    (h : ∀ x, l x = r x) : a.bind l = a.bind r := by rw [funext h]

theorem compile_append (f : Nat) (w : World) (h : Hooks w.rules w.types) (xs ys : List Job) :
    compileWith f w h (xs ++ ys) = (compileWith f w h xs).bind (resume h f ys) := by
  induction xs generalizing w with
  | nil =>
    change _ = resume h f ys ⟨w, .done w⟩
    change compileWith f w h ys = (compileWith f w h ys).bind (fun x => .ok x)
    cases compileWith f w h ys <;> rfl
  | cons j xs ih =>
    cases j <;> simp only [List.cons_append, compileWith, bind, pure, Except.pure]
    all_goals repeat' first | rfl | split | (rw [assoc]; apply same; intro x)
    all_goals erw [ih]
    all_goals simp only [resume, bind, pure, Except.pure, assoc, left]
    all_goals apply same; intro a; apply same; intro b; rfl

private theorem split_bind (fuel : Nat) (w : World) (h : Hooks w.rules w.types)
    (xs ys js : List Job) (e : xs ++ ys = js) (k : Out w js → Check α) :
    (compileWith fuel w h js).bind k =
      (compileWith fuel w h xs).bind fun a =>
        (compileWith fuel a.1 (h.forward a.2.extension) ys).bind fun b =>
          k (e ▸ (⟨b.1, joinCode a.2 b.2⟩ : Out w _)) := by
  subst js; rw [compile_append]; simp only [resume, bind, pure, Except.pure, assoc, left]

variable {w u v : World}

private theorem paste_ok (n : Nat) (js : List Job) (a : Code w (js.take n) v) (b : Code v (js.drop n) u) :
    paste n js a b ≍ joinCode a b := by
  induction n generalizing w js with
  | zero => cases a; rfl
  | succ n ih =>
    cases js with
    | nil => cases a; rfl
    | cons j js =>
      cases a <;> simp only [paste, rehead, joinCode] <;> congr 1 <;>
        first | exact ih _ _ _ | exact (List.take_append_drop ..).symm

private theorem mk_eq {j k : List Job} (e : j = k)
    (a : Code w j v) (b : Code w k v) (eq : b ≍ a) :
    (⟨v,b⟩ : Out w k) = e ▸ (⟨v,a⟩ : Out w j) := by cases e; cases eq; rfl

theorem run_jobs (size fuel n : Nat) (w : World) (h : Hooks w.rules w.types)
    (js : List Job) (k : Out w js → Steps α) :
    run (jobs size fuel n w h js k) = (compileWith fuel w h js).bind (fun a => run (k a)) := by
  induction n generalizing w js with
  | zero => rfl
  | succ n ih =>
    rw [split_bind fuel w h _ _ _ (List.take_append_drop size js)]
    simp only [jobs, run, ih]
    apply same; intro a; apply same; intro b
    exact congrArg (fun c => run (k c)) (mk_eq _ _ _ (paste_ok _ _ _ _))

variable (size : Nat) (t : Surface.Target) (reg : Registry) (w : World) (h : Hooks w.rules w.types)

theorem run_file (f : Surface.File) (ready : Ready reg f)
    (k : (Σ v, TypedFile t reg w f v) → Steps α) :
    run (file size t reg w h f ready k) =
      (elaborateFileWith t reg w h f ready).bind (fun a => run (k a)) := by
  unfold file; dsimp only
  split <;> try rfl
  split <;> try rfl
  rename_i name named fresh
  generalize hl : run _ = lhs
  unfold elaborateFileWith
  split
  · rename_i eq; cases eq.symm.trans named
  rename_i x eq
  cases Option.some.inj (eq.symm.trans named)
  split
  · rename_i _ eq; cases eq.symm.trans fresh
  rw [← hl]; clear hl
  dsimp only
  split <;> simp only [*, run_jobs, bind, assoc, left] <;> try rfl
  apply same; intro a; split <;> simp only [*] <;> rfl

theorem run_chain (n : Nat) (fs : List Surface.File) (k : Build t reg w fs → Check α) :
    run (chain size t reg w h n fs k) = (buildChain t reg w h n fs).bind k := by
  induction n generalizing reg w fs with
  | zero => cases fs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simp only [chain, buildChain]
      cases pick reg (f :: fs) <;> simp only [run, run_file, ih, bind, pure, Except.pure, assoc, left]

variable (r : Rules) (D : Core.TypeModel) (hooks : Hooks (some r) D) (fs : List Surface.File)
theorem run_after {prev} (imports : DevelopmentWith r D prev) :
    run (after size r D hooks fs imports) = linkAfter hooks imports fs := by
  unfold after; dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  erw [run_chain]
  rename_i nv yes _ _ eq
  simp only [linkAfter, buildWith, eq, bind, pure, Except.pure, assoc, left]
  erw [ite_eq_right nv, ite_eq_left yes]
  apply same; intro b; split <;> rfl

end Batches

-- A successful dependency promotion inside the prefix is unchanged
-- when the scheduler receives more files and a larger search budget.
open Elaboration.Scheduling
open Surface (File)

variable {seen : List String} {xs rest : List File} {f : File}

private theorem locate_append {x} (h : Located x xs f rest) (ys : List File) :
    Located x (xs ++ ys) f (rest ++ ys) := by
  induction h with
  | here named => exact .here named
  | skip ne _ ih => exact .skip ne ih

private theorem pull_append {n} (h : Pull seen n xs f rest) (ys : List File) :
    Pull seen (n + ys.length) (xs ++ ys) f (rest ++ ys) := by
  induction h with
  | here ready => rw [Nat.succ_add]; exact .here ready
  | promote least loc _ ih => rw [Nat.succ_add]; exact .promote least (locate_append loc ys) ih

variable {reg : Registry} {w : World} {t : Surface.Target} {h : Hooks w.rules w.types}

private theorem pick_append {p : Pick reg xs} (ep : pick reg xs = some p) (ys : List File) :
    pick reg (xs ++ ys) = some ⟨p.file, p.rest ++ ys, p.ready, p.perm.append_right ys⟩ := by
  apply (pick_iff _).mpr
  unfold Next
  rw [List.length_append]
  exact pull_append ((pick_iff p).mp ep) ys

private theorem chain_append {a : Build t reg w xs} {ys : List File}
    {b : Build t a.exports a.world ys} {n m}
    (head : buildChain t reg w h n xs = .ok a)
    (tail : buildChain t a.exports a.world (h.forward a.files.extension) m ys = .ok b)
    (len : n = xs.length) :
    buildChain t reg w h (n + m) (xs ++ ys) = .ok (a.append b) := by
  induction n generalizing reg w xs with
  | zero =>
    cases xs with
    | cons f fs => cases len
    | nil => cases head; rw [Nat.zero_add]; exact tail
  | succ n ih =>
    cases xs with
    | nil => cases len
    | cons f fs =>
      rw [buildChain] at head
      cases ep : pick reg (f :: fs) with
      | none => rw [ep] at head; cases head
      | some p =>
        rw [ep] at head
        have e := pick_append ep ys
        simp only [List.cons_append] at e
        rw [Nat.succ_add]
        simp only [List.cons_append, buildChain, e]
        simp only [bind, pure, Except.pure] at head ⊢
        cases ef : elaborateFileWith t reg w h p.file p.ready with
        | error err => rw [ef] at head; cases head
        | ok step =>
          obtain ⟨v, typed⟩ := step
          simp only [ef, Except.bind] at head ⊢
          cases er : buildChain t typed.register v (h.forward typed.code.extension) n p.rest with
          | error err => rw [er] at head; cases head
          | ok after =>
            rw [er] at head
            cases head
            have size : n = p.rest.length := Nat.succ.inj (len.trans p.perm.length_eq)
            rw [ih er tail size]; rfl

private theorem build_ok {a : Build t reg w xs} {n}
    (e : buildWith t reg w h n xs = .ok a) :
    buildChain t reg w h n xs = .ok a ∧ a.separated := by
  unfold buildWith at e
  cases eq : buildChain t reg w h n xs <;> simp only [eq, bind, Except.bind] at e
  · cases e
  · split at e
    · cases e; exact ⟨rfl, by assumption⟩
    · cases e

variable {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D}

theorem scheduled {a : DevelopmentWith r D xs} (e : linkFilesWith r D hooks xs = .ok a) :
    Schedule [] xs a.order := by
  obtain ⟨order, s⟩ := schedule_iff.mpr (ordered_permutation_iff.mp ⟨a.order, a.ordered⟩)
  have chosen : a.order = order := s.after_order (imports := empty r D) e
  exact chosen.symm ▸ s

theorem append_ok {a : DevelopmentWith r D xs} {ys : List File} {c : DevelopmentWith r D (xs ++ ys)}
    (pre : linkFilesWith r D hooks xs = .ok a) (post : linkAfter hooks a ys = .ok c) :
    linkFilesWith r D hooks (xs ++ ys) = .ok c := by
  have valid : validateAgainst [] (xs ++ ys) = .ok () :=
    validateAgainst_iff.mpr (ordered_permutation_iff.mp ⟨c.order, c.ordered⟩).1
  unfold linkFilesWith linkAfter at pre ⊢
  unfold linkAfter at post
  split_ifs at pre with ok supported
  · cases pre
  · simp only [ok, supported, ↓reduceIte, valid, bind, pure, Except.pure] at post ⊢
    cases e : validateAgainst [] xs <;> simp only [e, bind, pure, Except.pure, Except.bind] at pre
    · cases pre
    cases e' : validateAgainst a.exports ys <;> simp only [e', Except.bind] at post
    · cases post
    change (buildWith r.target [] (World.start r D) hooks xs.length xs).bind _ = _ at pre
    cases ha : buildWith r.target [] (World.start r D) hooks xs.length xs <;> rw [ha] at pre
    · cases pre
    cases pre
    rename_i a'
    cases hb : buildWith r.target a'.exports a'.world
        (Hooks.forward (w := World.start r D) hooks a'.files.extension) ys.length ys <;> erw [hb] at post
    · cases post
    cases post
    rename_i b
    have all := chain_append (build_ok ha).1 (build_ok hb).1 rfl
    change (buildWith r.target [] (World.start r D) hooks (xs ++ ys).length (xs ++ ys)).bind _ = _
    unfold buildWith
    rw [List.length_append, all]
    have sep : (a'.append b).separated := (build_ok hb).2
    simp only [bind, Except.bind, sep, ↓reduceIte]; rfl
  · cases pre

variable {ss more : Sources} {d : Standard.Linked t ss}
  {next : Standard.Linked t (ss ++ more)}
attribute [local irreducible] Standard.Prepared.rules Standard.prepare

theorem source_iff {full rr profile} :
    Standard.linkSources t ss full rr profile = .ok d ↔
    Standard.prepare t d.source.inputs full rr profile = .ok d.prepared ∧
    linkFilesWith d.prepared.rules d.prepared.types d.prepared.hooks d.source.inputs = .ok d.development := by
  rcases d with ⟨p, fs, parsed, b⟩
  unfold Standard.linkSources
  split
  · rename_i err eq; cases eq.symm.trans parsed
  rename_i xs eq; cases Except.ok.inj (eq.symm.trans parsed)
  change _ ↔ Standard.prepare t fs full rr profile = .ok p ∧ linkFilesWith _ _ _ fs = .ok b
  unfold Standard.linkFiles
  constructor
  · intro ok
    cases alloc : Standard.prepare t fs full rr profile <;>
      simp only [alloc, bind, Except.bind] at ok
    · cases ok
    rename_i q
    cases linked : linkFilesWith q.rules q.types q.hooks fs <;> rw [linked] at ok
    · cases ok
    cases ok
    exact ⟨rfl, linked⟩
  · rintro ⟨prep, ok⟩
    simp only [prep, ok, bind, Except.bind]; rfl

theorem after_link
    (pre : linkFilesWith d.prepared.rules d.prepared.types d.prepared.hooks d.source.inputs = .ok d.development)
    (post : Standard.linkAfter d more = .ok next) :
    linkFilesWith next.prepared.rules next.prepared.types next.prepared.hooks next.source.inputs =
      .ok next.development := by
  unfold Standard.linkAfter at post
  split at post
  · cases post
  rename_i fs _
  cases h : linkAfter d.prepared.hooks d.development fs <;> rw [h] at post
  · cases post
  cases post
  exact append_ok pre h

theorem start_iff :
    d.prepared.start ss = .ok d ↔
    linkFilesWith d.prepared.rules d.prepared.types d.prepared.hooks d.source.inputs = .ok d.development := by
  rcases d with ⟨p, fs, parsed, b⟩
  unfold Standard.Prepared.start linkSourcesWith
  split
  · rename_i err eq; cases eq.symm.trans parsed
  rename_i xs eq; cases Except.ok.inj (eq.symm.trans parsed)
  cases e : linkFilesWith p.rules p.types p.hooks fs <;>
    constructor <;> intro ok <;> cases ok <;> rfl

end Silmaril.Logic.Lem.Shallow.Checkpoint.Proofs
