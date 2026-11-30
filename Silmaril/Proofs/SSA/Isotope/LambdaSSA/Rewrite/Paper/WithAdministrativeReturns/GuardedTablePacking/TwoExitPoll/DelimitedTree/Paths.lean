module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DelimitedTree.Defs
public import Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DelimitedTree

open Silmaril.Elgot (iter)
open Silmaril.Semantics.NondeterministicTrace (Tagged Finite)
open Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter (RoundWord CanFinish step_eq_of_iter_eq_at)
open Paper.WithCaseBind.BitQuery (Event Trace)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

private def Reads (parse : Parser) (run : Bool → Trace (Result ⊕ Bool)) : Prop :=
  ∀ g z (w : Word), (z, w) ∈ (run g).outcomes ↔
    ∃ out x, parse g w.toList = some (out, x) ∧ z = .ok (leaf out x)

private theorem followAsk_on (label g tag x : Bool) (l r : Parser) (tail : List Event) :
    followAsk label l r g (event label g (tag, x) :: tail) = (if tag then r else l) x tail := by
  cases tag <;> simp [followAsk, event]

set_option backward.isDefEq.respectTransparency false in
private theorem reads_request (l r : Parser) {fl fr : Bool → Trace (Result ⊕ Bool)}
    (hl : Reads l fl) (hr : Reads r fr) (label : Bool) :
    Reads (followAsk label l r) (requestThen label fl fr) := by
  intro g z w
  unfold requestThen
  rw [Paper.WithCaseBind.BitQuery.Execution.bind_request]
  have selected (tag x : Bool) (tail : Word) :
      (z, tail) ∈
        (match _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload.answer tag x with
          | .inl b => fl (Paper.WithCaseBind.BitQuery.queryBit b)
          | .inr b => fr (Paper.WithCaseBind.BitQuery.queryBit b)).outcomes ↔
      ∃ out y, (if tag then r else l) x tail.toList = some (out, y) ∧ z = .ok (leaf out y) := by
    cases tag <;> cases x
    · exact hl _ _ _
    · exact hl _ _ _
    · exact hr _ _ _
    · exact hr _ _ _
  constructor
  · rintro ⟨⟨tag, x⟩, tail, mem, eq⟩
    obtain ⟨out, y, path, result⟩ := (selected tag x tail).1 mem
    have word : w.toList = event label g (tag, x) :: tail.toList :=
      (congrArg FreeMonoid.toList eq).symm
    exact ⟨out, y, by rw [word, followAsk_on]; exact path, result⟩
  · rintro ⟨out, y, path, result⟩
    cases word : w.toList with
    | nil => simp [followAsk, word] at path
    | cons e tail =>
      rcases e with ⟨label', g', tag, x⟩
      by_cases matchHead : label' = label ∧ g' = g
      · obtain ⟨rfl, rfl⟩ := matchHead
        refine ⟨(tag, x), FreeMonoid.ofList tail, (selected tag x _).2 ⟨out, y, ?_, result⟩, ?_⟩
        · rw [word] at path
          simpa [followAsk] using path
        · exact (congrArg FreeMonoid.ofList word).symm
      · simp [word, followAsk, matchHead] at path

private theorem tree_reads (t : Tree) : Reads t.follow t.run := by
  induction t with
  | ret out =>
    intro g z w
    change (z, w) ∈ ({(.ok (leaf out g), 1)} : Set _) ↔ _
    cases word : w.toList with
    | nil =>
      have one : w = 1 := congrArg FreeMonoid.ofList word
      subst w
      cases g <;> simp [Tree.follow]
    | cons e tail =>
      have ne : w ≠ 1 := fun h => by simp [h] at word
      simp [Tree.follow, ne]
  | ask l r il ir => exact reads_request l.follow r.follow il ir false

private theorem body_reads (a : Body) : Reads a.follow a.round :=
  reads_request _ _ (tree_reads a.left) (tree_reads a.right) true

theorem step_mem_proof (a : Body) (g : Bool) (z : Except Bool Result ⊕ Bool) (w : Word) :
    (z, w) ∈ (Silmaril.Elgot.ExceptT.body a.round g).outcomes ↔
      ∃ out x, a.follow g w.toList = some (out, x) ∧
        z = Silmaril.Elgot.ExceptT.distribute (.ok (leaf out x)) := by
  rw [Silmaril.Elgot.ExceptT.body, Finite.outcomes_bind_pure]
  constructor
  · rintro ⟨⟨y, u⟩, mem, eq⟩
    have ⟨hz, hw⟩ := Prod.mk.inj eq
    subst w
    obtain ⟨out, x, path, rfl⟩ := (body_reads a g y u).1 mem
    exact ⟨out, x, path, hz.symm⟩
  · rintro ⟨out, x, path, rfl⟩
    exact ⟨_, (body_reads a g _ w).2 ⟨out, x, path, rfl⟩, rfl⟩

private theorem tree_unmarked (t : Tree) {g : Bool} {w : List Event} {out : Fin 3} {x : Bool}
    (path : t.follow g w = some (out, x)) : ∀ e ∈ w, decode e = none := by
  induction t generalizing g w with
  | ret n =>
    cases w with
    | nil => simp
    | cons e tail => simp [Tree.follow] at path
  | ask l r il ir =>
    cases w with
    | nil => simp [Tree.follow, followAsk] at path
    | cons e tail =>
      rcases e with ⟨label, q, tag, payload⟩
      by_cases h : label = false ∧ q = g
      · obtain ⟨rfl, rfl⟩ := h
        intro e he
        rcases List.mem_cons.mp he with rfl | member
        · rfl
        · cases tag
          · apply il (g := payload) (w := tail) _ e member
            simpa [Tree.follow, followAsk] using path
          · apply ir (g := payload) (w := tail) _ e member
            simpa [Tree.follow, followAsk] using path
      · simp [Tree.follow, followAsk, h] at path

private theorem body_marked (a : Body) (g : Bool) (z : Except Bool Result ⊕ Bool) (w : Word)
    (h : (z, w) ∈ (Silmaril.Elgot.ExceptT.body a.round g).outcomes) : RoundWord decode g w := by
  obtain ⟨out, x, path, _⟩ := (step_mem_proof a g z w).1 h
  cases word : w.toList with
  | nil => simp [Body.follow, followAsk, word] at path
  | cons e tail =>
    rcases e with ⟨label, q, tag, payload⟩
    by_cases h : label = true ∧ q = g
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, tail, word, rfl, ?_⟩
      cases tag
      · apply tree_unmarked a.left (g := payload) (out := out) (x := x)
        simpa [Body.follow, followAsk, word] using path
      · apply tree_unmarked a.right (g := payload) (out := out) (x := x)
        simpa [Body.follow, followAsk, word] using path
    · simp [Body.follow, followAsk, word, h] at path

private theorem tree_hasExit (t : Tree) (h : t.hasExit = true) (g : Bool) :
    ∃ out x w, out ≠ 0 ∧ t.follow g w = some (out, x) := by
  induction t generalizing g with
  | ret out => exact ⟨out, g, [], of_decide_eq_true h, rfl⟩
  | ask l r il ir =>
    rcases Bool.or_eq_true_iff.mp h with hl | hr
    · obtain ⟨out, x, w, hn, path⟩ := il hl false
      exact ⟨out, x, event false g (false, false) :: w, hn, by
        simpa only [Tree.follow, followAsk_on, Bool.false_eq_true, ↓reduceIte] using path⟩
    · obtain ⟨out, x, w, hn, path⟩ := ir hr false
      exact ⟨out, x, event false g (true, false) :: w, hn, by
        simpa only [Tree.follow, followAsk_on, ↓reduceIte] using path⟩

private theorem body_finishes (a : Body) : CanFinish (Silmaril.Elgot.ExceptT.body a.round) := by
  intro g
  have build (tag : Bool) {out : Fin 3} {x : Bool} {tail : List Event} (hn : out ≠ 0)
      (path : (if tag then a.right.follow else a.left.follow) false tail = some (out, x)) :
      ∃ r w, (r, w) ∈ (iter (Silmaril.Elgot.ExceptT.body a.round) g).outcomes := by
    let w := FreeMonoid.ofList (event true g (tag, false) :: tail)
    refine ⟨.ok (out.val - 1, encodeBit (bit x)), w, (Finite.mem_iter _ _ _ _).2 (.done ?_)⟩
    apply (step_mem_proof a _ _ _).2
    exact ⟨out, x, by simpa only [Body.follow, w, FreeMonoid.toList_ofList, followAsk_on] using path,
      by simp [leaf, hn, Silmaril.Elgot.ExceptT.distribute]⟩
  rcases Bool.or_eq_true_iff.mp a.hasExit with hl | hr
  · obtain ⟨_, _, _, hn, path⟩ := tree_hasExit a.left hl false
    exact build false hn path
  · obtain ⟨_, _, _, hn, path⟩ := tree_hasExit a.right hr false
    exact build true hn path

private theorem leaf_injective {out out' : Fin 3} {x x' : Bool}
    (h : Silmaril.Elgot.ExceptT.distribute (ε := Bool) (.ok (leaf out x)) =
      Silmaril.Elgot.ExceptT.distribute (.ok (leaf out' x'))) : (out, x) = (out', x') := by
  by_cases h0 : out = 0 <;> by_cases h0' : out' = 0
  · simp [leaf, h0, h0', Silmaril.Elgot.ExceptT.distribute] at h ⊢
    exact h
  · simp [leaf, h0, h0', Silmaril.Elgot.ExceptT.distribute] at h
  · simp [leaf, h0, h0', Silmaril.Elgot.ExceptT.distribute] at h
  · have eq := Except.ok.inj (Sum.inl.inj (show
        (Sum.inl (Except.ok (out.val - 1, encodeBit (bit x))) : Except Bool Result ⊕ Bool) =
          Sum.inl (Except.ok (out'.val - 1, encodeBit (bit x'))) from
      by simpa only [leaf, ite_eq_right h0, ite_eq_right h0', Silmaril.Elgot.ExceptT.distribute] using h))
    obtain ⟨label, data⟩ := Prod.mk.inj eq
    have pos : out.val ≠ 0 := fun hn => h0 (Fin.ext hn)
    have pos' : out'.val ≠ 0 := fun hn => h0' (Fin.ext hn)
    have dst : out = out' := Fin.ext (by omega)
    have payload : x = x' := by cases x <;> cases x' <;> first | rfl | cases data
    exact Prod.ext dst payload

private theorem tree_eq_of_paths {a b : Tree} {g : Bool}
    (h : ∀ w, a.follow g w = b.follow g w) : a = b := by
  induction a generalizing b g with
  | ret label =>
    cases b with
    | ret other => simpa [Tree.follow] using h []
    | ask l r =>
      have empty := h []
      simp [Tree.follow, followAsk] at empty
  | ask l r il ir =>
    cases b with
    | ret label =>
      have empty := h []
      simp [Tree.follow, followAsk] at empty
    | ask l' r' =>
      have left := il (g := false) (b := l') (fun w => by
        simpa only [Tree.follow, followAsk_on, Bool.false_eq_true, ↓reduceIte] using
          h (event false g (false, false) :: w))
      have right := ir (g := false) (b := r') (fun w => by
        simpa only [Tree.follow, followAsk_on, ↓reduceIte] using h (event false g (true, false) :: w))
      rw [left, right]

private theorem body_eq_of_step {a b : Body} {g : Bool}
    (h : Silmaril.Elgot.ExceptT.body a.round g = Silmaril.Elgot.ExceptT.body b.round g) : a = b := by
  have forward {a b : Body}
      (eq : Silmaril.Elgot.ExceptT.body a.round g = Silmaril.Elgot.ExceptT.body b.round g)
      {w : List Event} {p : Fin 3 × Bool} (path : a.follow g w = some p) : b.follow g w = some p := by
    let z := Silmaril.Elgot.ExceptT.distribute (ε := Bool) (.ok (leaf p.1 p.2))
    let log := FreeMonoid.ofList w
    have observed := (step_mem_proof a g z log).2 ⟨p.1, p.2, path, rfl⟩
    rw [eq] at observed
    obtain ⟨out, x, result, code⟩ := (step_mem_proof b g z log).1 observed
    have same : (out, x) = p := (leaf_injective code).symm
    rw [same] at result
    exact result
  have paths (w : List Event) : a.follow g w = b.follow g w := by
    cases ha : a.follow g w with
    | some p => rw [forward h ha]
    | none =>
      cases hb : b.follow g w with
      | none => rfl
      | some p => rw [forward h.symm hb] at ha; cases ha
  have left := tree_eq_of_paths (g := false) (a := a.left) (b := b.left) (fun w => by
    simpa only [Body.follow, followAsk_on, Bool.false_eq_true, ↓reduceIte] using
      paths (event true g (false, false) :: w))
  have right := tree_eq_of_paths (g := false) (a := a.right) (b := b.right) (fun w => by
    simpa only [Body.follow, followAsk_on, ↓reduceIte] using paths (event true g (true, false) :: w))
  cases a
  cases b
  simp_all

theorem body_eq_of_iter_proof {a b : Body} {g : Bool} (h : iter a.round g = iter b.round g) : a = b :=
  body_eq_of_step (step_eq_of_iter_eq_at (decode := decode) (body_marked a) (body_marked b)
    (body_finishes a) (body_finishes b) (congrArg ExceptT.run h))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll.DelimitedTree
