module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Registration.Generated.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Alignment.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

open Core Core.Dynamics CoreAdapter Preexec PreexecCat WitnessSmt RankedReplay Producer GuardJoin
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {z : Choices (ids (preexec a l tid)).length} {n : Nat}
  {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source}
  {u : Upstream} {es : List Emission} {e : Emission}

theorem readerWitnessProof (h : Occurrence.Origin g z n o) (r : Rank a.rows.length)
    (path : Path) (hp : a.path r = (.reader,path)) :
    o.scope.uid path = some (Occurrence.pathCode path) ∧
      o.scope.leaf path = some (rankId r) ∧ o.reader.actions = GuardJoin.inventory a tid := by
  obtain ⟨s,hs,origin⟩ := h
  obtain ⟨cond,derivation⟩ := run_origin g s _ o origin.produced
  obtain ⟨inl,scopeEq⟩ := derivation.registered
  refine ⟨?_, ?_, (run_alignment g s origin.unique n o origin.produced origin.cut).1⟩
  · rw [scopeEq]
    exact congrFun hs path
  · rw [scopeEq]
    exact leaf_lookup a s origin.unique inl cond r path hp

def generatedReaderProof (h : Occurrence.Origin g z n o) (r : Rank a.rows.length)
    (path : Path) (hp : a.path r = (.reader,path))
    (t : {t : Skeleton.TypedSite // (t.identity.root,t.identity.path) = g.inventory.path (g.rankVertex r) ∧
      t.aid = actionId (preexec a l tid) (g.rankVertex r)})
    (resolved : rootedSiteAt g (g.rankVertex r) = some t) (pin : PinLeaf p u es t.val e) :
    GeneratedReader g u es n o r path e := by
  let leaf : Leaf g u es (g.rankVertex r) :=
    ⟨(e,t.val),by simp [siteAt,resolved],pin.observed,pin.identity,pin.reader,
      pin.actionRow,pin.rowUnique,pin.unique⟩
  have rooted := t.property.1.trans ((g.inventory.rankPath r).trans hp)
  have normal := congrArg (fun k : Branch.PathRoot × Path => (k.1,Occurrence.pathCode k.2)) rooted
  have generated := readerWitnessProof h r path hp
  exact ⟨leaf,rfl,normal,t.property.2.trans (g.inventory.rankId r),generated.1,generated.2.1,generated.2.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration
