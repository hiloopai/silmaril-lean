module

public import Silmaril.Logic.Lem.Scheduling.Defs
import Silmaril.Proofs.Logic.Lem.Scheduling.Graph
import Silmaril.Proofs.Logic.Lem.Scheduling.Priority
import Mathlib.Tactic.SplitIfs
import Silmaril.Proofs.Logic.Lem.Scheduling.Validation

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
open Surface (File)

variable {t : Surface.Target} {reg : Registry} {w : World} {hooks : Hooks w.rules w.types}
  {n : Nat} {xs ys order : List File} {f : File}

private def push {v} (h : xs.Perm (f :: ys)) (a : TypedFile t reg w f v)
    (b : Build t a.register v ys) : Build t reg w xs :=
  ⟨f :: b.order, h.trans (b.perm.cons _), b.exports, b.world, .cons a b.files⟩

private theorem step (h : Next (reg.map Prod.fst) xs f ys) :
    buildChain t reg w hooks (n+1) xs =
      (elaborateFileWith t reg w hooks f (ready.mpr (next_deps h))).bind fun a =>
        (buildChain t a.2.register a.1 (hooks.forward a.2.code.extension) n ys).map
          (push (next_perm h) a.2) := by
  obtain ⟨p, hp, rfl, rfl⟩ := pick_of_next h
  cases xs with
  | nil => cases h
  | cons g gs =>
    rw [buildChain, hp]
    simp only
    cases elaborateFileWith t reg w hooks p.file p.ready with
    | error => rfl
    | ok a =>
      obtain ⟨v, b⟩ := a
      simp only [bind, Except.bind]
      cases buildChain t b.register v (hooks.forward b.code.extension) n p.rest <;> rfl

private theorem tail_schedule {v name} (a : TypedFile t reg w f v)
    (h : moduleName f = some name) (s : Schedule (name :: reg.map Prod.fst) ys order) :
    Schedule (a.register.map Prod.fst) ys order := by
  simpa [TypedFile.register, Option.some.inj (a.named.symm.trans h)] using s

theorem chain_classify (s : Schedule (reg.map Prod.fst) xs order) (enough : order.length ≤ n) :
    match buildChain t reg w hooks n xs with
    | .ok b => b.order = order
    | .error err => FileError t reg w hooks order err := by
  induction order generalizing reg w xs n with
  | nil => cases s; simp [buildChain]
  | cons f fs ih =>
    cases s with
    | @cons _ _ _ rest name _ first hn _ tail =>
      cases n with
      | zero => simp at enough
      | succ n =>
        rw [step first]
        cases he : elaborateFileWith t reg w hooks f (ready.mpr (next_deps first)) with
        | error err => exact ⟨[], f, fs, rfl, reg, w, .nil .., _, he⟩
        | ok a =>
          obtain ⟨v, a⟩ := a
          have next := ih (hooks := hooks.forward a.code.extension) (tail_schedule a hn tail)
            (Nat.le_of_succ_le_succ enough)
          simp only [Except.bind]
          cases eq : buildChain t a.register v (hooks.forward a.code.extension) n rest with
          | ok b => rw [eq] at next; exact congrArg (List.cons f) next
          | error e =>
            rw [eq] at next
            obtain ⟨pre, bad, post, path, r, u, cert, hr, err⟩ := next
            exact ⟨f :: pre, bad, post, congrArg (List.cons f) path, r, u, .cons a cert, hr, err⟩

theorem chain_eq (s : Schedule (reg.map Prod.fst) xs order)
    (s' : Schedule (reg.map Prod.fst) ys order) (enough : order.length ≤ n) (p : xs.Perm ys) :
    buildChain t reg w hooks n xs = (buildChain t reg w hooks n ys).map (Build.reindex p) := by
  induction order generalizing reg w n xs ys with
  | nil => cases s; cases s'; simp [buildChain, Except.map, Build.reindex]
  | cons f fs ih =>
    cases s with
    | @cons _ _ _ rest name _ first hn _ tail =>
      cases s' with
      | @cons _ _ _ rest' _ _ first' hn' _ tail' =>
        cases n with
        | zero => simp at enough
        | succ n =>
          rw [step first, step first']
          cases elaborateFileWith t reg w hooks f (ready.mpr (next_deps first)) with
          | error => rfl
          | ok a =>
            obtain ⟨v, a⟩ := a
            simp only [Except.bind]
            have perm := ((next_perm first).symm.trans (p.trans (next_perm first'))).cons_inv
            rw [ih (tail_schedule a hn tail) (tail_schedule a hn' tail')
              (Nat.le_of_succ_le_succ enough) perm]
            cases buildChain t a.register v (hooks.forward a.code.extension) n rest' <;> rfl

theorem classify (s : Schedule (reg.map Prod.fst) xs order) (enough : order.length ≤ n) :
    match buildWith t reg w hooks n xs with
    | .ok b => b.order = order
    | .error err => LinkError t reg w hooks order err := by
  have c := chain_classify (t := t) (hooks := hooks) s enough
  unfold buildWith
  cases eq : buildChain t reg w hooks n xs <;> rw [eq] at c
  · exact .inl c
  · rename_i b
    change b.order = order at c
    simp only [bind, Except.bind]
    split_ifs
    · exact c
    · rename_i bad
      obtain ⟨⟨k, e⟩, mem, clash⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr bad)
      exact .inr ⟨_, _, ⟨c ▸ b.files⟩, (k, e), mem, Bool.eq_false_iff.mpr clash⟩

theorem build_eq (s : Schedule (reg.map Prod.fst) xs order)
    (s' : Schedule (reg.map Prod.fst) ys order) (enough : order.length ≤ n) (p : xs.Perm ys) :
    buildWith t reg w hooks n xs = (buildWith t reg w hooks n ys).map (Build.reindex p) := by
  unfold buildWith
  rw [chain_eq s s' enough p]
  cases buildChain t reg w hooks n ys with
  | error => rfl
  | ok b =>
    have eq : (Build.reindex p b).separated = b.separated := rfl
    simp only [bind, Except.bind, Except.map, eq]
    split_ifs <;> rfl

theorem validated (s : Schedule (reg.map Prod.fst) xs order) : validateAgainst reg xs = .ok () :=
  validate.mpr (permutation_iff.mp ⟨_, schedule_ordered s⟩).1

variable {r : Rules} {D : Core.TypeModel} {adapter : Hooks (some r) D}
  {prev : List File} {imports : DevelopmentWith r D prev}

theorem after_eq (s : Schedule (imports.exports.map Prod.fst) xs order)
    (s' : Schedule (imports.exports.map Prod.fst) ys order) (p : xs.Perm ys) :
    linkAfter adapter imports xs =
      (linkAfter adapter imports ys).map (Build.reindex (p.append_left prev)) := by
  unfold linkAfter
  split <;> try rfl
  split_ifs <;> try rfl
  rw [validated s, validated s', p.length_eq]
  simp only [Except.bind]
  rw [build_eq s s' (Nat.le_of_eq (schedule_ordered s').1.length_eq.symm) p]
  cases buildWith _ imports.exports imports.world _ ys.length ys <;> rfl

theorem files_eq (s : Schedule [] xs order) (s' : Schedule [] ys order) (p : xs.Perm ys) :
    linkFiles t xs = (linkFiles t ys).map (Build.reindex p) := by
  unfold linkFiles validateInputs build
  split_ifs <;> try rfl
  rw [validated (reg := []) s, validated (reg := []) s', p.length_eq]
  exact build_eq (reg := []) s s' (Nat.le_of_eq (schedule_ordered s').1.length_eq.symm) p

theorem after_classify (s : Schedule (imports.exports.map Prod.fst) xs order)
    (valid : r.validTypes) (target : r.target matches .hol | .isabelle | .ocaml | .coq | .lem) :
    match linkAfter adapter imports xs with
    | .ok b => b.order = imports.order ++ order
    | .error e => LinkError r.target imports.exports imports.world
        (Hooks.forward (w := World.start r D) adapter imports.files.extension) order e := by
  unfold linkAfter
  simp only [valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, validated s, Except.bind]
  split_ifs with hyp
  case neg => exact (hyp target).elim
  have c := classify (t := r.target) (w := imports.world)
    (hooks := Hooks.forward (w := World.start r D) adapter imports.files.extension) s
    (Nat.le_of_eq (schedule_ordered s).1.length_eq.symm)
  cases eq : buildWith _ imports.exports imports.world _ xs.length xs <;> rw [eq] at c
  · exact c
  · exact congrArg (imports.order ++ ·) c

theorem after_order (s : Schedule (imports.exports.map Prod.fst) xs order)
    {b : DevelopmentWith r D (prev ++ xs)} (h : linkAfter adapter imports xs = .ok b) :
    b.order = imports.order ++ order := by
  have ok := h
  unfold linkAfter at ok
  split_ifs at ok with bad target
  · cases ok
  · have c := after_classify (adapter := adapter) s (by simpa using bad) target
    rw [h] at c
    exact c
  · cases ok

end Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
