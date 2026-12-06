module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain

open Core CoreAdapter Continuation ActionCache

variable {p loc marker ci source raw budget rows}

theorem readerVisitsProof (c : Spine p loc marker ci source raw budget rows) (s : Scope)
    (n : Nat) (root : Path) (vs : List Visit)
    (h : visits s (n+c.stores.length) root source = some vs) :
    ∃ rs, visits s n (root ++ c.readerPath) c.reader.source = some rs ∧ rs ⊆ vs := by
  induction c generalizing root vs with
  | ending e =>
    exact ⟨vs, by simpa [Spine.stores, Spine.readerPath, Spine.reader, e.source_eq] using h, fun _ hy => hy⟩
  | store ann pat _ _ _ _ _ _ _ _ _ tail ih =>
    simp only [Spine.stores, List.length_cons, List.length_map, Nat.add_succ] at h
    obtain ⟨xs,hx,sub⟩ := visits_strong_right s _ root ann pat _ _ vs h
    obtain ⟨rs,hr,inc⟩ := ih (child root 1) xs hx
    refine ⟨rs, ?_, fun _ hm => sub (inc hm)⟩
    simpa only [Spine.reader, Spine.readerPath, child, List.append_assoc, List.cons_append,
      List.nil_append] using hr

theorem readerReplayProof (c : Spine p loc marker ci source raw budget rows) (s : Scope)
    (n : Nat) (root : Path) (vs : List Visit) (cache : Table) (e : Eval) (t : Order.Tree)
    (hv : visits s (n+c.stores.length) root source = some vs)
    (hc : derive s (n+c.stores.length) root source = some cache)
    (he : eval s n (root ++ c.readerPath) c.reader.source = some e)
    (ht : Order.resolve s n (root ++ c.readerPath) c.reader.source = some t) (nd : t.plan.ids.Nodup) :
    e.actions.map Prod.fst = t.plan.ids ∧ t.replay cache.cache = some t.plan := by
  obtain ⟨rs,hr,sub⟩ := readerVisitsProof c s n root vs hv
  obtain ⟨_,hv',a⟩ := align s n _ _ e t he ht
  rw [hr] at hv'; cases Option.some.inj hv'
  exact ⟨a.ids,replay_of_origins s _ root _ vs cache hv hc t nd (a.lift sub).origins⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
