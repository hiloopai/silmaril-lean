module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Proofs
open Silmaril.Logic.Smt Packet

private def Keeps {α : Type} (a b : Option α) := ∀ v, a = some v → b = some v

private theorem same {α : Type} (a : Option α) : Keeps a a := fun _ h => h

private theorem bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (h : Keeps a b) (next : ∀ x, Keeps (f x) (g x)) : Keeps (a >>= f) (b >>= g) := by
  intro y hy
  obtain ⟨x,hx,eq⟩ := Option.bind_eq_some_iff.mp hy
  exact Option.bind_eq_some_iff.mpr ⟨x,h x hx,next x y eq⟩

private theorem traverse {α β : Type} {f g : α → Option β}
    (h : ∀ x, Keeps (f x) (g x)) (xs : List α) : Keeps (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact same _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact bind (h x) fun _ => bind ih fun _ => same _

variable {old new : Table} (h : Extends old new)
include h

private theorem apply_keeps (n : String) (args : List Packed) :
    Keeps (applyOp old n args) (applyOp new n args) := by
  unfold applyOp
  split <;> try exact same _
  split
  · exact same _
  exact bind (h.lookup n) fun _ => same _

private theorem atom_keeps (env : Locals) (n : String) :
    Keeps (atom old env n) (atom new env n) := by
  unfold atom
  by_cases eq : old.lookup n = new.lookup n
  · rw [eq]
    exact same _
  have absent : old.lookup n = none := by
    cases e : old.lookup n with
    | none => rfl
    | some f => exact (eq (e.trans (h.lookup n f e).symm)).elim
  have invalid : numeral (.atom n) = none := by
    cases e : numeral (.atom n) with
    | none => rfl
    | some i => exact (eq (absent.trans (h.numeralFree n (by simp [e])).symm)).elim
  rw [absent,invalid]
  split <;> try exact same _
  split <;> try exact same _
  split <;> try exact same _
  intro v hv
  contradiction

theorem weaken (env : Locals) (k : Nat) (r : SE) :
    ∀ t, reify old env k r = some t → reify new env k r = some t := by
  change Keeps (reify old env k r) (reify new env k r)
  induction k generalizing r env with
  | zero => exact same none
  | succ k ih =>
    unfold reify
    split <;> try exact same _
    · exact atom_keeps h _ _
    · rename_i eq
      cases Nat.succ.inj eq
      refine bind (traverse (fun x => ?_) _) fun locals => bind (same _) fun _ => ih _ _
      split
      · split
        · exact bind (same _) fun _ => bind (ih _ _) fun _ => same _
        · exact same _
      · exact same _
    · rename_i eq
      cases Nat.succ.inj eq
      exact bind (traverse (ih _) _) (apply_keeps h _)

theorem formula_keeps (r : SE) :
    ∀ t, formula old r = some t → formula new r = some t :=
  bind (weaken h [] 24 r) fun _ => same _

omit h

private theorem mem_insert {r d : Nat × SE} {ds : Rows} :
    r ∈ insertRow d ds ↔ r = d ∨ r ∈ ds := by
  induction ds with
  | nil => simp [insertRow]
  | cons x xs ih =>
    rw [insertRow]
    split
    · exact List.mem_cons
    · simp only [List.mem_cons,ih]
      exact or_left_comm

theorem mem_bodies {d : Nat × SE} : d ∈ bodies ↔ d ∈ additional ∨ d ∈ display := by
  unfold bodies
  generalize additional = ds
  induction ds with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons,mem_insert,ih,List.mem_cons,or_assoc]

private theorem origin {ds : Rows} {fs : Table} {entry : String × Binding}
    (parsed : ds.mapM (fun d => definition d.2) = some fs) (mem : entry ∈ fs) :
    ∃ d ∈ ds, definition d.2 = some entry := by
  induction ds generalizing fs with
  | nil => simp at parsed; subst fs; contradiction
  | cons r rs ih =>
    rw [List.mapM_cons] at parsed
    obtain ⟨x,hx,hx'⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨xs,hxs,ok⟩ := Option.bind_eq_some_iff.mp hx'
    change some (x :: xs) = some fs at ok
    cases ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨r,.head _,hx⟩
    obtain ⟨d,hd,eq⟩ := ih hxs tail
    exact ⟨d,.tail _ hd,eq⟩

/-- Both decoders insert the same single unprinted SC binding. Each
other lookup resolves to the body of the very same display row. -/
theorem extension {ds es : Rows} (small : interpret ds = some old)
    (big : interpret es = some new) (sub : ∀ d ∈ ds, d ∈ es)
    (fresh : new.all (fun p => (numeral (.atom p.1)).isNone) = true) : Extends old new := by
  constructor
  · have keep := Queue.preserves big
    obtain ⟨fs,parsed,ok⟩ := Option.bind_eq_some_iff.mp small
    obtain ⟨gs,_,ok'⟩ := Option.bind_eq_some_iff.mp big
    dsimp only at ok ok'
    split at ok <;> cases ok
    split at ok' <;> cases ok'
    intro n f lookup
    have mem : (n,f) ∈ scDecl :: fs := by
      obtain ⟨l,r,hl,_⟩ := List.lookup_eq_some_iff.mp lookup
      rw [hl]
      exact List.mem_append_right _ (.head _)
    rcases List.mem_cons.mp mem with eq | hm
    · cases eq
      rfl
    obtain ⟨d,hd,defn⟩ := origin parsed hm
    obtain ⟨k,g,defn',hit,_⟩ := keep d (sub d hd)
    rw [defn] at defn'
    cases defn'
    exact hit
  · intro n num
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have no := List.all_eq_true.mp fresh p hp
    by_cases eq : n = p.1
    · rw [eq] at num
      simp [Option.isNone_iff_eq_none.mp no] at num
    · exact bne_iff_ne.mpr eq

set_option maxRecDepth 4096 in
theorem interpreted : interpret bodies = some extended := by
  have ok : (interpret bodies).isSome = true := by decide +kernel
  unfold extended
  cases eq : interpret bodies with
  | none => simp [eq] at ok
  | some fs => rfl

set_option maxRecDepth 4096 in
theorem conservative : Extends table extended :=
  extension Queue.certified.2.1 interpreted (fun _ hd => mem_bodies.mpr (.inr hd)) (by decide +kernel)

theorem original (r) (hr : r ∈ roots) : formula extended r.2 = formula table r.2 := by
  obtain ⟨t,ok,_⟩ := Queue.certified.2.2.2 r hr
  exact (formula_keeps conservative _ t ok).trans ok.symm

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Relations.Proofs
