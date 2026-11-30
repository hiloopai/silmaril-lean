module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
import Std.Sat.AIG.CachedGatesLemmas

public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Proofs

open Std.Sat (AIG)
open Build

variable {U : Type} {A : Uflia.Signature U}

/-- The interpretation of the table at the atom nodes available in the graph. -/
private def Matches (s : Skeleton A) (M : Uflia.Model A) (v : Nat → Bool) : Prop :=
  ∀ i (hi : i < s.atoms.formulas.size), i ∈ s.entry.aig → v i = M.eval s.atoms.formulas[i]

private theorem restrict {s t : Skeleton A} {M : Uflia.Model A} {v : Nat → Bool}
    (ht : Matches t M v) (ha : Prefix s.atoms.formulas t.atoms.formulas)
    (hg : AIG.IsPrefix s.entry.aig.decls t.entry.aig.decls) : Matches s M v := by
  intro i hi hmem
  rw [AIG.mem_def, Array.mem_iff_getElem] at hmem
  obtain ⟨j, hj, hjd⟩ := hmem
  rw [← ha.get_eq i hi]
  apply ht i (Nat.lt_of_lt_of_le hi ha.size_le)
  rw [AIG.mem_def, Array.mem_iff_getElem]
  exact ⟨j, Nat.lt_of_lt_of_le hj hg.size_le, (hg.idx_eq j hj).trans hjd⟩

private theorem denote_cast {a b : AIG Nat} (r : a.Ref)
    (h : AIG.IsPrefix a.decls b.decls) (v : Nat → Bool) :
    AIG.denote v ⟨b, r.cast h.size_le⟩ = AIG.denote v ⟨a, r⟩ :=
  AIG.denote.eq_of_isPrefix ⟨a, r⟩ b h

private theorem mem_mkAtomCached (aig : AIG Nat) (i : Nat) :
    i ∈ (aig.mkAtomCached i).aig := by
  rw [AIG.mem_def]
  cases h : aig.cache.get? (.atom i) with
  | none => simp [AIG.mkAtomCached_miss_aig aig h]
  | some hit =>
    rw [AIG.mkAtomCached_hit_aig aig h, Array.mem_iff_getElem]
    exact ⟨hit.idx, hit.hbound, hit.hvalid⟩

private theorem atom_eval (test : Option (AtomTest A)) (xs : Array (Uflia.Formula A))
    (aig : AIG Nat) (p : Uflia.Formula A) (M : Uflia.Model A) (v : Nat → Bool)
    (h : Matches (atom test xs aig p).toSkeleton M v) :
    AIG.denote v (atom test xs aig p).entry = M.eval p := by
  unfold atom at h ⊢
  split
  next i hi =>
    rw [hi] at h
    have hEq : xs[i] = p := by
      cases test with
      | none => simp at hi
      | some t =>
        have ht := (Array.findFinIdx?_eq_some_iff.mp (show xs.findFinIdx? (t.compare p) = some i from hi)).1
        exact (t.sound (show t.compare p xs[i] = true from ht)).symm
    change AIG.denote v (aig.mkAtomCached i.val) = M.eval p
    rw [AIG.denote_mkAtomCached, h i.val i.isLt (mem_mkAtomCached aig i.val)]
    exact congrArg M.eval hEq
  next hi =>
    rw [hi] at h
    have hBound : xs.size < (xs.push p).size := by simp
    change AIG.denote v (aig.mkAtomCached xs.size) = M.eval p
    rw [AIG.denote_mkAtomCached, h xs.size hBound (mem_mkAtomCached aig xs.size)]
    change M.eval (xs.push p)[xs.size] = M.eval p
    rw [Array.getElem_push_eq]

private theorem unary_eval {xs : Array (Uflia.Formula A)} {aig : AIG Nat}
    (p : Step xs aig) (M : Uflia.Model A) (v : Nat → Bool) (b : Bool)
    (hp : Matches p.toSkeleton M v → AIG.denote v p.entry = b)
    (h : Matches (unary p).toSkeleton M v) :
    AIG.denote v (unary p).entry = !b := by
  change AIG.denote v (p.entry.aig.mkNotCached p.entry.ref) = !b
  rw [AIG.denote_mkNotCached, hp (restrict h (.refl _) (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkNotCached) _ _))]

private theorem binary_eval {xs : Array (Uflia.Formula A)} {aig : AIG Nat}
    (gate : (g : AIG Nat) → AIG.BinaryInput g → AIG.Entrypoint Nat)
    [AIG.LawfulOperator Nat AIG.BinaryInput gate] (f : Bool → Bool → Bool)
    (semantics : ∀ (g : AIG Nat) (input : AIG.BinaryInput g) (v : Nat → Bool),
      AIG.denote v (gate g input) =
        f (AIG.denote v ⟨g, input.lhs⟩) (AIG.denote v ⟨g, input.rhs⟩))
    (p : Step xs aig) (q : Step p.atoms.formulas p.entry.aig)
    (M : Uflia.Model A) (v : Nat → Bool) (b c : Bool)
    (hp : Matches p.toSkeleton M v → AIG.denote v p.entry = b)
    (hq : Matches q.toSkeleton M v → AIG.denote v q.entry = c)
    (h : Matches (binary gate p q).toSkeleton M v) :
    AIG.denote v (binary gate p q).entry = f b c := by
  let input : AIG.BinaryInput q.entry.aig :=
    ⟨p.entry.ref.cast q.graphPrefix.size_le, q.entry.ref⟩
  have hq' := restrict (s := q.toSkeleton) h (.refl _)
    (AIG.LawfulOperator.isPrefix_aig (f := gate) q.entry.aig input)
  change AIG.denote v (gate q.entry.aig input) = f b c
  rw [semantics, denote_cast p.entry.ref q.graphPrefix, hq hq',
    hp (restrict hq' q.atomsPrefix q.graphPrefix)]

private theorem ternary_eval {xs : Array (Uflia.Formula A)} {aig : AIG Nat}
    (p : Step xs aig) (q : Step p.atoms.formulas p.entry.aig)
    (r : Step q.atoms.formulas q.entry.aig) (M : Uflia.Model A) (v : Nat → Bool) (a b c : Bool)
    (hp : Matches p.toSkeleton M v → AIG.denote v p.entry = a)
    (hq : Matches q.toSkeleton M v → AIG.denote v q.entry = b)
    (hr : Matches r.toSkeleton M v → AIG.denote v r.entry = c)
    (h : Matches (ternary p q r).toSkeleton M v) :
    AIG.denote v (ternary p q r).entry = (if a then b else c) := by
  let input : AIG.TernaryInput r.entry.aig :=
    ⟨p.entry.ref.cast (Nat.le_trans q.graphPrefix.size_le r.graphPrefix.size_le),
      q.entry.ref.cast r.graphPrefix.size_le, r.entry.ref⟩
  have hr' := restrict (s := r.toSkeleton) h (.refl _)
    (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkIfCached) r.entry.aig input)
  have hq' := restrict (s := q.toSkeleton) hr' r.atomsPrefix r.graphPrefix
  change AIG.denote v (r.entry.aig.mkIfCached input) = _
  rw [AIG.denote_mkIfCached]
  change (if AIG.denote v ⟨r.entry.aig, input.discr⟩ then
      AIG.denote v ⟨r.entry.aig, input.lhs⟩ else AIG.denote v r.entry) = _
  rw [denote_cast p.entry.ref (graphTrans q.graphPrefix r.graphPrefix),
    denote_cast q.entry.ref r.graphPrefix, hr hr', hq hq',
    hp (restrict hq' q.atomsPrefix q.graphPrefix)]

private theorem bool_eq (M : Uflia.Model A) (args : Fin 2 → Uflia.Formula A) :
    M.eval (.app (.eq .bool) args) = (M.eval (args 0) == M.eval (args 1)) := by
  change @decide (M.eval (args 0) = M.eval (args 1)) (Classical.propDecidable _) = _
  cases M.eval (args 0) <;> cases M.eval (args 1) <;> simp

private theorem bool_ite (M : Uflia.Model A)
    (args : (i : Fin 3) → Uflia.Term A (Fin.cases .bool (fun _ => .bool) i)) :
    M.eval (.app (.ite .bool) args) =
      (if (M.eval (args 0) : Bool) = true then (M.eval (args 1) : Bool) else (M.eval (args 2) : Bool)) := by
  change @ite Bool ((M.eval (args 0) : Bool) = true) (Classical.propDecidable _)
    (M.eval (args 1)) (M.eval (args 2)) = _
  exact congrArg (fun d : Decidable ((M.eval (args 0) : Bool) = true) =>
    @ite Bool _ d (M.eval (args 1)) (M.eval (args 2))) (Subsingleton.elim _ _)

private theorem formula_eval (test : Option (AtomTest A)) (M : Uflia.Model A) (v : Nat → Bool)
    {sort : Uflia.SortCode U} (p : Uflia.Term A sort)
    (xs : Array (Uflia.Formula A)) (aig : AIG Nat) (hs : sort = .bool)
    (h : Matches (formula test p xs aig hs).toSkeleton M v) :
    AIG.denote v (formula test p xs aig hs).entry = M.eval (cast (congrArg (Uflia.Term A) hs) p) := by
  induction p generalizing xs aig with
  | var i => exact i.elim0
  | app op args ih =>
    change Uflia.Operation A _ _ _ at op
    cases op with
    | boolean b =>
      change AIG.denote v ⟨aig, aig.mkConstCached b⟩ = b
      exact AIG.denote_mkConstCached
    | not => exact unary_eval _ M v _ (ih 0 _ _ rfl) h
    | and =>
      exact binary_eval AIG.mkAndCached (· && ·) (fun _ _ _ => AIG.denote_mkAndCached)
        _ _ M v _ _ (ih 0 _ _ rfl) (ih 1 _ _ rfl) h
    | or =>
      exact binary_eval AIG.mkOrCached (· || ·) (fun _ _ _ => AIG.denote_mkOrCached)
        _ _ M v _ _ (ih 0 _ _ rfl) (ih 1 _ _ rfl) h
    | eq s =>
      cases s with
      | bool =>
        change _ = M.eval (.app (.eq .bool) args)
        rw [bool_eq]
        exact binary_eval AIG.mkBEqCached (· == ·) (fun _ _ _ => AIG.denote_mkBEqCached)
          _ _ M v _ _ (ih 0 _ _ rfl) (ih 1 _ _ rfl) h
      | int => exact atom_eval _ _ _ _ M v h
      | user => exact atom_eval _ _ _ _ M v h
    | ite =>
      cases hs
      change _ = M.eval (.app (.ite .bool) args)
      rw [bool_ite]
      exact ternary_eval _ _ _ M v _ _ _ (ih 0 _ _ rfl) (ih 1 _ _ rfl) (ih 2 _ _ rfl) h
    | uf => exact atom_eval _ _ _ _ M v h
    | le => exact atom_eval _ _ _ _ M v h
    | lt => exact atom_eval _ _ _ _ M v h
    | integer | add | sub | scale => cases hs

private theorem problem_eval (test : Option (AtomTest A)) (M : Uflia.Model A) (v : Nat → Bool)
    (Γ : Uflia.Problem A) (xs : Array (Uflia.Formula A)) (aig : AIG Nat)
    (h : Matches (problem test Γ xs aig).toSkeleton M v) :
    AIG.denote v (problem test Γ xs aig).entry = true ↔ Γ.Holds M := by
  induction Γ generalizing xs aig with
  | nil => simp [problem, constant, Uflia.Problem.Holds]
  | cons p ps ih =>
    simp only [problem] at h ⊢
    let l := formula test p xs aig rfl
    let r := problem test ps l.atoms.formulas l.entry.aig
    have hl := formula_eval test M v p xs aig rfl
    have hr := restrict (s := r.toSkeleton) h (.refl _)
      (AIG.LawfulOperator.isPrefix_aig (f := AIG.mkAndCached) r.entry.aig
        ⟨l.entry.ref.cast r.graphPrefix.size_le, r.entry.ref⟩)
    rw [binary_eval AIG.mkAndCached (· && ·) (fun _ _ _ => AIG.denote_mkAndCached)
      l r M v (M.eval p) (AIG.denote v r.entry) hl (fun _ => rfl) h,
      Bool.and_eq_true, ih _ _ hr]
    simp [Uflia.Problem.Holds, Uflia.Model.Holds]

theorem holds_iff_denote (Γ : Uflia.Problem A) (test : Option (AtomTest A))
    (M : Uflia.Model A) (v : Nat → Bool)
    (h : ∀ i (hi : i < (skeleton Γ test).atoms.formulas.size), i ∈ (skeleton Γ test).entry.aig →
      v i = M.eval (skeleton Γ test).atoms.formulas[i]) :
    Γ.Holds M ↔ AIG.denote v (skeleton Γ test).entry = true :=
  (problem_eval test M v Γ #[] AIG.empty h).symm

end Silmaril.Logic.Smt.DPLLT.Clausification.Proofs
