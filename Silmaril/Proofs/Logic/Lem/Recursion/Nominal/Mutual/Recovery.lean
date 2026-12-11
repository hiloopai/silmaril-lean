module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Recovery
public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Proofs
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {r q : Elaboration.Rules}

theorem owns_union (l : Owns P r) (h : Owns P q) (eq : r.target = q.target) : Owns P (r.union q eq) := by
  intro w s loc ts bs p v ne
  obtain ⟨dl, sl⟩ := l w s loc ts bs p v ne
  obtain ⟨dh, sh⟩ := h w s loc ts bs p v ne
  exact ⟨fun a => a.elim dl dh, fun cs a => a.elim (sl cs) (eq.symm ▸ sh cs)⟩

private theorem qualified (s : Scope) (src : Source.Binding) :
    (Spine.Ordered.Qualified.publication s src).schemeKeys = [] := by
  unfold Spine.Ordered.Qualified.publication
  split <;> rfl

theorem standard_excludes {t} (p : Lem.Standard.Prepared t) (w s loc ts bs) (u : Publication)
    (v) (ne : u.schemeKeys ≠ []) :
    let d := ⟨loc, .value (.recursive ts bs)⟩
    ¬p.rules.declaration w s d u v ∧ ∀ cs, ¬p.rules.declarationStep w s d u v cs := by
  obtain ⟨direct, step⟩ := p.governsRecursion ts bs
  constructor
  · intro e
    rcases direct _ _ _ _ _ e with ⟨_, _, _, _, _, _, _, _, hp, _⟩ |
      ⟨_, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, bad, _⟩
    · exact ne (congrArg Publication.schemeKeys hp)
    · cases bad
    · cases bad
  · intro cs e
    apply ne
    rcases step _ _ _ _ _ _ e with h | h | h | h | h | h | h
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, a, _, _, _, hp, _⟩ := h
      rw [hp, Spine.Ordered.Plan.publication]
      split
      · exact qualified ..
      · rfl
    · obtain ⟨_, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact congrArg Publication.schemeKeys hp
    · obtain ⟨_, _, _, _, _, hp, _⟩ := h
      exact (congrArg Publication.schemeKeys hp).trans (qualified ..)

theorem standard {t} (p : Lem.Standard.Prepared t) : Owns p.groups p.rules := by
  intro w s loc ts bs u v ne
  obtain ⟨dir, st⟩ := standard_excludes p w s loc ts bs u v ne
  exact ⟨dir, fun cs h => (st cs h).elim⟩

theorem linked {D fs k} {b : DevelopmentWith r D fs} (l : Site b k) (ok : Owns P r) : Nonempty (Linked l P) := by
  obtain ⟨w, job, ext, _⟩ := b.installed l.job
  obtain ⟨u, hu, rules⟩ := job.justified
  have same := Option.some.inj (hu.symm.trans ((job.extension.comp ext).rules_eq.symm.trans b.files.extension.rules_eq))
  subst u
  obtain ⟨no, step⟩ := ok w.frame l.scope l.loc l.ts l.bs l.pub job.world.frame l.keys
  obtain ⟨cs, proof, lowered⟩ := rules.resolve_left no
  obtain ⟨x, terms, h, pub, rfl, _, imp, lib, ⟨exports⟩⟩ := step _ proof
  have mem := l.member
  rw [pub] at mem
  obtain ⟨name, nameIn, key⟩ := List.mem_map.mp mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp nameIn
  exact ⟨⟨x, i, key, pub, w, job.extension.comp ext, terms, (x.all_iff terms).mp lowered, h, imp, lib, exports.after ext⟩⟩

theorem inductionOn
    {a : Family} {s : Scope} {w v : Elaboration.Frame} {b : Code w.frag a}
    {h : a.G.Realizes w.types}
    (u : Exports w v s b h) (δ : TyEnv 0)
    (P : (i : a.Id) → @Val _ w.types δ (a.self i) → a.R (I := w.types) δ i → Prop)
    (step : ∀ i c xs (f : a.Table (I := w.types) δ),
      (∀ j, Datatype.Field.All Fin.elim0 δ (fun k y => P k y (f k y)) (a.G.field i c j) (xs j)) →
      P i (h.make Fin.elim0 δ i c xs)
        (fun vs => (b i c).eval δ w.runtime xs vs (fun j r => r.value δ Collect.standard f (xs j)))) :
    ∀ i x, P i x (table δ (v.runtimeAt u.same) u.symbol i x) := by
  let f := table δ (v.runtimeAt u.same) u.symbol
  apply h.inductionOn Fin.elim0 δ (fun i x => P i x (f i x))
  intro i c xs ih
  rw [show f i (h.make Fin.elim0 δ i c xs) = _ from funext (u.equations δ i c xs)]
  exact step i c xs f ih

theorem annotated {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (u : Rows a s bs) (k : Fin bs.length) (ann : (bs.get k).annotation ≠ none) :
    ∃ m covers i, u = .matched m covers ∧ (m i).index = k := by
  have mem := List.mem_finRange k
  cases u with
  | matched m covers =>
    obtain ⟨i, key⟩ := List.mem_ofFn.mp (covers.mem_iff.mpr mem)
    exact ⟨m, covers, i, rfl, key⟩
  | split post rows distinct covers =>
    obtain ⟨i, _, atSort⟩ := List.mem_flatMap.mp (covers.mem_iff.mpr mem)
    obtain ⟨c, index⟩ := List.mem_ofFn.mp atSort
    rw [← index, (rows i c).written] at ann
    exact (ann rfl).elim

theorem unsigned {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (u : Rows a s bs) (k : Fin bs.length) (bare : (bs.get k).annotation = none) :
    ∃ post i c, ∃ e : Equation a i c s bs post,
      e.index = k ∧ u.env i c = e.env ∧ u.residual i c = e.residual := by
  have mem := List.mem_finRange k
  cases u with
  | matched m covers =>
    obtain ⟨i, key⟩ := List.mem_ofFn.mp (covers.mem_iff.mpr mem)
    obtain ⟨_, _, written, _⟩ := (m i).form.written
    rw [← key, written] at bare
    cases bare
  | split post rows distinct covers =>
    obtain ⟨i, _, atSort⟩ := List.mem_flatMap.mp (covers.mem_iff.mpr mem)
    obtain ⟨c, index⟩ := List.mem_ofFn.mp atSort
    exact ⟨post, i, c, rows i c, index, rfl, rfl⟩

open Split (labeledType?)

private theorem ground {n} (a : Ty 0) (σ : Fin 1 → Ty n) :
    (a.subst Fin.elim0).subst σ = a.subst Fin.elim0 := by
  rw [Ty.subst_comp]
  exact congrArg a.subst (funext fun j => j.elim0)

theorem labeledType_subst {n k} (xs : Fin k → Ty 0) (σ : Fin 1 → Ty n)
    (c d : TypeCtor) (s : Fin c.numArity → Nat) (t : Fin d.numArity → Nat)
    (u : Fin c.arity → Ty 0) (v : Fin d.arity → Ty 0) :
    let a := Ty.named c s u
    let b := Ty.named d t v
    (labeledType? k (Ty.arrows xs (.arr a b))).map (·.subst σ) =
      some (Ty.arrows (fun j => (xs j).subst Fin.elim0)
        (.arr (.list (.prod (σ 0) (a.subst Fin.elim0))) (.list (.prod (σ 0) (b.subst Fin.elim0))))) := by
  induction k with
  | zero => simp only [Ty.arrows, labeledType?, Option.map_some, Ty.subst, mappedArgs_eq, ground]
  | succ k ih =>
    specialize ih (fun j => xs j.succ)
    dsimp only at ih ⊢
    rw [Ty.arrows, labeledType?, Ty.arrows]
    cases hs : labeledType? k (Ty.arrows (fun j => xs j.succ) (.arr (.named c s u) (.named d t v))) <;>
      simp only [hs, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at ih
    simp only [Option.map_some, Ty.subst, ground, ih]

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Proofs
