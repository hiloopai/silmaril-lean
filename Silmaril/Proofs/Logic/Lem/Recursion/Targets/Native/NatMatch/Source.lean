module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Standard
public import Silmaril.Logic.Lem.Shallow.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
open Core
open Elaboration (Scope World Extension Frame)

private theorem noList (k : Kind) {sig : Elaboration.Signature} {x : String}
    (eq : sig = ⟨[x], k.type⟩) {a : Ty sig.params.length} (p : Spine.Focus a sig.result) : False := by
  subst sig
  cases k <;> repeat' cases ‹Spine.Focus _ _›

private theorem noIteration (k : Kind) (j : Iteration.Kind) {ps : List String}
    {a d : Ty ps.length} {x : String}
    (eq : (⟨ps, .arr d (j.type a)⟩ : Elaboration.Signature) = ⟨[x], k.type⟩) : False := by
  have hp : ps = [x] := congrArg Elaboration.Signature.params eq
  subst ps
  cases k <;> cases j <;> cases eq

private theorem kind_eq {x y : String} {k k' : Kind}
    (h : (⟨[x], k.type⟩ : Elaboration.Signature) = ⟨[y], k'.type⟩) : k = k' := by
  have eq := congrArg Elaboration.Signature.scheme h
  cases k <;> cases k' <;> cases eq <;> rfl

variable {w : World} {s : Scope} {k : Kind} {x : String} {b : Source.Binding}

private theorem classify {span ts p t after}
    (pending : s.pending.lookup (Source.name b) = some ⟨[x], k.type⟩)
    (decl : Source.Declares t w s ⟨span, .value (.recursive ts [b])⟩ p after) :
    ∃ (o : Origin w s b), o.kind = k ∧ o.Admitted after := by
  rcases decl with hg | hc | ho | hr | hn | hs
  · obtain ⟨_, _, _, ⟨ps, _, h⟩, _, _, eq, _, _, inputs, _⟩ := hg
    cases eq
    obtain ⟨i, hi⟩ := List.get_of_mem (h.covers b (.head _))
    have bad := (h.member i).spec
    rw [hi, inputs.pending pending] at bad
    cases inputs with
    | naturals => cases bad
    | lists _ hl | unsigned _ _ _ _ _ hl =>
      let listInput (sig : Elaboration.Signature) :=
        match sig.result with | .arr d _ => Source.isList d | _ => false
      have list := (congrArg listInput (Option.some.inj bad)).trans (hl i)
      cases k <;> cases list
  · obtain ⟨_, _, a, o, _, eq, form, _⟩ := hc
    cases eq
    have same : b = a := (List.cons.inj form).1
    subst a
    exact (noList k (o.specification.pending pending) o.pos).elim
  · obtain ⟨_, ⟨_, _, o, _, eq, _⟩, _⟩ := ho
    cases eq
    exact (noList k (o.specification.pending pending) o.code.arms.pos).elim
  · obtain ⟨_, _, o, eq, _⟩ := hr
    cases eq
    cases o.spec.symm.trans pending
  · obtain ⟨_, _, o, eq, _, _, ok⟩ := hn
    cases eq
    exact ⟨o, kind_eq (Option.some.inj (o.spec.symm.trans pending)), ok⟩
  · rcases hs with ⟨_, _, o, eq, _⟩ | ⟨_, _, o, eq, _⟩ | ⟨_, ⟨_, _, o, eq, _⟩, _⟩ <;> cases eq
    · cases o.specification.pending pending
    · cases o.specification.pending pending
    · exact (noIteration k o.kind (o.slot.basis.pending pending)).elim

theorem follow {v z : World} (tail : Extension v z)
    (h : NativeAt w s b k v.frame) : NativeAt w s b k z.frame := by
  obtain ⟨o, kind, q, hd, c, ok, lookup, values⟩ := h
  refine ⟨o, kind, q, tail.types_eq.trans hd, tail.hom _ c, ok, tail.lookup lookup, ?_⟩
  intro δ
  have eq : z.frame.runtimeAt (tail.types_eq.trans hd) _ (tail.hom _ c) δ = v.frame.runtimeAt hd _ c δ :=
    congrFun (congrFun (congrFun (tail.runtimeAt_reduct hd) _) c) δ
  rw [eq]
  exact values δ

theorem nativeAt {span ts p t after} (std : Source.Standard w.frame)
    (pending : s.pending.lookup (Source.name b) = some ⟨[x], k.type⟩)
    (decl : Source.Declares t w s ⟨span, .value (.recursive ts [b])⟩ p after) :
    NativeAt w s b k after := by
  obtain ⟨o, rfl, q, ok, rfl⟩ := classify pending decl
  exact ⟨o, rfl, q, rfl, .inr .fresh, ok, o.lookup q, fun δ => ⟨rfl, o.arms.determines std.1 δ q ok⟩⟩

theorem installed {inputs rules D span ts pub} (d : Elaboration.DevelopmentWith rules D inputs)
    (only : Source.Governed rules (.value (.recursive ts [b])))
    (job : Elaboration.Job.install s ⟨span, .value (.recursive ts [b])⟩ pub ∈ d.files.jobs)
    (pending : s.pending.lookup (Source.name b) = some ⟨[x], k.type⟩) :
    ∃ w, w.rules = some rules ∧ NativeAt w s b k d.world.frame := by
  obtain ⟨w, v, f, hr, std, hd⟩ := Source.declaredAt d only (d.installed job)
  rw [f.reductFrame_eq] at hd
  exact ⟨w, hr, follow f (nativeAt std pending hd)⟩

private theorem same {D E : TypeModel} {v : World} (d : v.types = D) (e : v.types = E)
    {sch : Scheme} (c : v.frag.Const sch) (δ : TyEnv sch.arity) :
    HEq (v.runtimeAt d _ c δ) (v.runtimeAt e _ c δ) := by cases d; cases e; rfl

theorem shallow {t reg u fs path} {d : Elaboration.Build t reg u fs}
    (h : NativeAt w s b k d.world.frame) (v : Shallow.Value d path ⟨1, k.type⟩)
    (key : v.key = s.key (Source.name b)) :
    letI := w.types
    ∃ (o : Origin w s b) (eq : o.kind = k) (q : Program w.frag k),
      let e : Arms w.frag k := eq ▸ o.arms
      q.Validates w.runtime e ∧
      ∀ δ, HEq (v.apply δ) (q.value w.runtime δ) ∧
        Native.Determines (e.operator w.data) (w.runtime.sum Pattern.Primitives.model) δ (q.value w.runtime δ) := by
  obtain ⟨o, eq, q, hd, c, ok, lookup, vals⟩ := h
  rw [← key] at lookup
  have hc := eq_of_heq (Sigma.mk.inj (Option.some.inj (v.found.symm.trans lookup))).2
  subst c
  refine ⟨o, eq, q, ok, fun δ => ?_⟩
  obtain ⟨hv, hu⟩ := vals δ
  exact ⟨(same d.files.extension.types_eq hd v.symbol δ).trans (heq_of_eq hv), hv ▸ hu⟩

end Silmaril.Logic.Lem.Recursion.NatMatch.Proofs
