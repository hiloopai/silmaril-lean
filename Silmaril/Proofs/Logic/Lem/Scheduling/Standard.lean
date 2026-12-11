module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Scheduling.Defs
import Silmaril.Proofs.Logic.Lem.Scheduling.Build
import Silmaril.Proofs.Logic.Lem.Scheduling.Graph
import Silmaril.Proofs.Logic.Lem.Scheduling.Priority

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
open Surface (File)
open Datatype.Adapter

variable {t : Surface.Target} {reg : Registry} {I : Core.TypeModel} {heads builtins : List Core.TypeCtor}
  {n : Nat} {xs ys order : List File} {f : File} {name : String}

variable {α : Type 1} (scan : Scan I heads α)

private theorem prepare_step (P : α)
    (first : Next (reg.map Prod.fst) xs f ys) (hn : moduleName f = some name) :
    scanFiles scan t builtins (n+1) P reg xs =
      (scanScope scan t (4 * f.source.utf8ByteSize + 1) P (fileScope reg
        (World.start {target := t, builtins, typeBindings := (scan.get P).plan.mixedBuiltins} (scan.get P).plan.types)
        f name) f.decls).bind fun x =>
          scanFiles scan t builtins n x.1 ((name, ⟨x.2.exports, accessible reg x.2.requests, []⟩) :: reg) ys := by
  obtain ⟨p, hp, rfl, rfl⟩ := pick_of_next first
  cases xs with
  | nil => cases first
  | cons g gs =>
    rw [scanFiles, hp]
    simp only [hn]
    rfl

theorem scan_files_eq (P : α)
    (h : Schedule (reg.map Prod.fst) xs order) (h' : Schedule (reg.map Prod.fst) ys order)
    (enough : order.length ≤ n) :
    scanFiles scan t builtins n P reg xs = scanFiles scan t builtins n P reg ys := by
  induction order generalizing reg n xs ys P with
  | nil => cases h; cases h'; rfl
  | cons f fs ih =>
    cases h with
    | cons first hn _ tail =>
      cases h' with
      | cons first' hn' _ tail' =>
        cases Option.some.inj (hn.symm.trans hn')
        cases n with
        | zero => simp at enough
        | succ n =>
          rw [prepare_step scan P first hn, prepare_step scan P first' hn']
          congr 1
          funext x
          exact ih _ tail tail' (Nat.le_of_succ_le_succ enough)

theorem prepare_over_eq (h : Schedule [] xs order) (h' : Schedule [] ys order) (E : Datatype.Source.Env) :
    prepareOver t I xs heads builtins E = prepareOver t I ys heads builtins E := by
  unfold prepareOver validateInputs
  rw [validated (reg := []) h, validated (reg := []) h', (schedule_ordered h).1.length_eq,
    (schedule_ordered h').1.length_eq]
  simp only [Except.bind]
  cases initialEnv builtins E
  · rfl
  · exact scan_files_eq Scan.plain (reg := []) _ h h' (Nat.le_refl _)

theorem wordSize_perm (names : (xs.map moduleName).Nodup) (perm : xs.Perm ys) :
    Standard.wordSize xs = Standard.wordSize ys := by
  let machine (f : File) := moduleName f == some "Machine_word"
  have empty : xs.find? machine = none ↔ ys.find? machine = none := by
    simp only [List.find?_eq_none, perm.mem_iff]
  have same : xs.find? machine = ys.find? machine := by
    cases e : xs.find? machine with
    | none => exact (empty.mp e).symm
    | some a =>
      cases g : ys.find? machine with
      | none => cases e.symm.trans (empty.mpr g)
      | some b =>
        have na : moduleName a = some "Machine_word" := eq_of_beq (List.find?_some (p := machine) e)
        have nb : moduleName b = some "Machine_word" := eq_of_beq (List.find?_some (p := machine) g)
        exact congrArg some (List.inj_on_of_nodup_map names (List.mem_of_find?_eq_some e)
          (perm.mem_iff.mpr (List.mem_of_find?_eq_some g)) (na.trans nb.symm))
  unfold Standard.wordSize
  unfold machine at same
  rw [same]

private theorem map_plans {α : Type 1} {a b : List Core.TypeCtor}
    {E : Datatype.Source.Env} {J : Core.TypeModel} {u : Protected I a → α} {v : Protected J b → α}
    (tables : I = J) (eq : a = b) (same : ∀ x y, x.plan = y.plan → u x = v y) :
    (prepareOver t I ys a builtins E).map u = (prepareOver t J ys b builtins E).map v := by
  cases tables
  cases eq
  rw [show u = v from funext fun x => same x x rfl]

open Indreln.Source.Adapter (Layouts)

theorem layouts_eq (h : Schedule [] xs order) (h' : Schedule [] ys order) :
    Layouts.prepare t xs = Layouts.prepare t ys := by
  have perm := (schedule_ordered h).1.trans (schedule_ordered h').1.symm
  unfold Layouts.prepare validateInputs
  rw [perm.any_eq, validated (reg := []) h, validated (reg := []) h',
    (schedule_ordered h).1.length_eq, (schedule_ordered h').1.length_eq]
  simp only [scan_files_eq (reg := []) _ _ h h' (Nat.le_refl _)]

theorem prepare_eq (h : Schedule [] xs order) (h' : Schedule [] ys order)
    (witnesses : Layouts.prepare t xs = Layouts.prepare t ys) :
    Standard.prepare t xs = Standard.prepare t ys := by
  have perm := (schedule_ordered h).1.trans (schedule_ordered h').1.symm
  have hr : Standard.reservedHeads xs = Standard.reservedHeads ys := by
    unfold Standard.reservedHeads
    rw [perm.any_eq]
  have hw := wordSize_perm (permutation_iff.mp ⟨_, schedule_ordered h⟩).1.distinct perm
  unfold Standard.prepare
  rw [witnesses]
  simp only [prepare_over_eq h h', hr, hw]
  congr 1
  funext backend
  congr 1
  funext ls
  split <;> try rfl
  apply map_plans (by rw [hw]) (by rw [hw, hr])
  rintro ⟨a, ha⟩ ⟨b, hb⟩ eq
  cases eq
  rfl

theorem standard_eq (h : Schedule [] xs order) (h' : Schedule [] ys order)
    (witnesses : Layouts.prepare t xs = Layouts.prepare t ys) (p : xs.Perm ys) :
    Standard.linkFiles t xs = (Standard.linkFiles t ys).map
      (fun d => ⟨d.1, Build.reindex p d.2⟩) := by
  unfold Standard.linkFiles
  rw [prepare_eq h h' witnesses]
  cases Standard.prepare t ys with
  | error => rfl
  | ok plan =>
    have eq : linkFilesWith plan.rules plan.types plan.hooks xs =
        (linkFilesWith plan.rules plan.types plan.hooks ys).map (Build.reindex p) :=
      after_eq (imports := ⟨[], .refl [], [], World.start plan.rules plan.types, .nil ..⟩) h h' p
    simp only [bind, Except.bind]
    rw [eq]
    cases linkFilesWith plan.rules plan.types plan.hooks ys <;> rfl

private theorem with_classify {r : Rules} {D : Core.TypeModel} (hooks : Hooks (some r) D)
    (s : Schedule [] xs order) (hv : r.validTypes) (eq : r.target = t) (ht : t = .hol ∨ t = .isabelle)
    {res} (run : linkFilesWith r D hooks xs = res) :
    match res with
    | .ok b => b.order = order
    | .error e => LinkError t [] (World.start r D) hooks order e := by
  have target : r.target matches .hol | .isabelle | .ocaml | .coq | .lem := by
    rw [eq]
    rcases ht with rfl | rfl <;> rfl
  subst t
  have hc := after_classify (imports := ⟨[], .refl [], [], World.start r D, .nil ..⟩)
    (adapter := hooks) s hv target
  unfold linkFilesWith at run
  rw [run] at hc
  cases res <;> exact hc

private theorem target_eq (plan : Standard.Prepared t) : plan.rules.target = t := rfl

theorem standard_classify {plan : Standard.Prepared t} (s : Schedule [] xs order)
    (hp : Standard.prepare t xs = .ok plan) (hv : plan.rules.validTypes)
    (ht : t = .hol ∨ t = .isabelle) :
    match Standard.linkFiles t xs with
    | .ok b => b.2.order = order
    | .error err => LinkError t [] (World.start plan.rules plan.types) plan.hooks order err := by
  unfold Standard.linkFiles
  rw [hp]
  simp only [bind, Except.bind]
  cases eq : linkFilesWith plan.rules plan.types plan.hooks xs <;>
    exact with_classify plan.hooks s hv (target_eq plan) ht eq

theorem standard_order {full rr profile} {d : Σ p : Standard.Prepared t, DevelopmentWith p.rules p.types xs}
    (h : Standard.linkFiles t xs full rr profile = .ok d) : Schedule [] xs d.2.order := by
  obtain ⟨c, a⟩ := permutation_iff.mp ⟨_, d.2.ordered⟩
  obtain ⟨order, s⟩ := schedule_exists c a
  unfold Standard.linkFiles at h
  cases eq : Standard.prepare t xs full rr profile with
  | error => simp [eq, bind, Except.bind] at h
  | ok p =>
    cases hb : linkFilesWith p.rules p.types p.hooks xs with
    | error => simp [eq, hb, bind, Except.bind] at h
    | ok b =>
      simp only [eq, hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst d
      unfold linkFilesWith at hb
      have same := after_order (imports := ⟨[], .refl [], [], World.start p.rules p.types, .nil ..⟩) s hb
      change b.order = order at same
      exact same.symm ▸ s

theorem sources_order {full rr profile} {ss} {d : Standard.Linked t ss} (h : Standard.linkSources t ss full rr profile = .ok d) :
    Schedule [] d.source.inputs d.development.order := by
  unfold Standard.linkSources at h
  split at h
  · cases h
  · rename_i xs eq
    cases he : Standard.linkFiles t xs full rr profile with
    | error => simp [he, bind, Except.bind] at h
    | ok x =>
      obtain ⟨p, b⟩ := x
      simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst d
      exact standard_order he

end Silmaril.Logic.Lem.Elaboration.Scheduling.Proofs
