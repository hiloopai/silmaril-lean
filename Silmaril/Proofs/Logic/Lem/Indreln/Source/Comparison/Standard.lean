module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Defs
import Silmaril.Logic.Lem.Elaboration.Shape.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison.Proofs

private theorem decline {α : Type 1} (x y : Option α) : (x <|> y) = none ↔ x = none ∧ y = none := by
  cases x <;> simp
private theorem left {α : Type 1} (x : Option α) : (none <|> x) = x := rfl
private theorem right {α : Type 1} (x : Option α) : (x <|> none) = x := by cases x <;> rfl
private theorem dispatch {t r} (p : Standard.Prepared t)
  (i : Elaboration.Component p.rules r p.types) (hp : (Adapter.policy t).Included r)
  (w : Elaboration.World) (hr : w.rules = some r) (hd : w.types = p.types) (s : Elaboration.Scope)
  (pub : Elaboration.Publication) (d : Surface.Decl) go (ts rs rules) (node : d.val = .relations ts rs rules)
  (alt : (p.adapterWith (fun _ _ => {}) r i).runInstallKeys w hr hd s d pub go = none) :
  (p.adapterWith (Adapter.logical t p.types p.realizer) r i).runInstallKeys w hr hd s d pub go =
    some ((Adapter.logicalInstall hp hr (hd.symm ▸ p.realizer) s d pub
      (some fun ps => (go ps).plain)).map Elaboration.Installation.checked) := by
  have px {r D} (h : Elaboration.Hooks (some r) D) (hr : w.rules = some r) (hd : w.types = D) :
      (Standard.protectSites h).runInstallKeys w hr hd s d pub go = h.runInstallKeys w hr hd s d pub go := rfl
  simp only [Standard.Prepared.adapterWith,
    Standard.Prepared.declarationHooks, px, Elaboration.Hooks.runInstallKeys_orElse, decline] at alt ⊢
  simp only [alt, left, right]
  simp only [Elaboration.Hooks.runInstallKeys, Elaboration.Hooks.runInstall, Adapter.logical,
    Adapter.logicalHooksIn, node, ↓reduceIte]
  rfl

private theorem selected {t} (p : Setup t) (on : p.prepared.predicates?.isSome)
    (w : Elaboration.World) (hr : w.rules = some p.rules) (hd : w.types = p.prepared.types)
    (s : Elaboration.Scope) (pub : Elaboration.Publication) (d : Surface.Decl) go {ts rs rules}
    (node : d.val = .relations ts rs rules)
    (alt : (p.usingAdapter (p.prepared.adapterWith (fun _ _ => {}))).runInstallKeys w hr hd s d pub go = none) :
    p.hooks.runInstallKeys w hr hd s d pub go =
      some ((Adapter.logicalInstall (included p) hr (hd.symm ▸ p.prepared.realizer) s d pub
        (some fun ps => (go ps).plain)).map Elaboration.Installation.checked) := by
  obtain ⟨Q, hq⟩ := Option.isSome_iff_exists.mp on
  rw [p.onRelations w hr hd s d pub go ts rs rules node]
  unfold Standard.Prepared.adapter
  rw [hq, Adapter.withPredicates_some]
  have h := dispatch p.prepared p.incl (included p) w hr hd s pub d go ts rs rules node
  cases prev : p.prior? with
  | none =>
    simp only [Setup.usingAdapter, withPrior, prev] at alt ⊢
    exact h alt
  | some first =>
    simp only [Setup.usingAdapter, withPrior, prev, Elaboration.Hooks.runInstallKeys_orElse, decline] at alt ⊢
    rw [alt.1, left, h alt.2]

theorem full {t} (p : Standard.Prepared t) (h : p.predicates?.isSome) : p.hooks = p.logicalHooks := by
  obtain ⟨Q, hq⟩ := Option.isSome_iff_exists.mp h
  unfold Standard.Prepared.hooks Standard.Prepared.adapter Standard.Prepared.logicalHooks
  rw [hq, Adapter.withPredicates_some]

open Elaboration (Scope World Publication compileWith)
variable {t : Surface.Target} {p : Setup t} {w v : World}
  {F : Core.Fragment} {n m} {σ : Signature n m} {B : Block F σ} {f : Core.Hom F w.frag}
  {D} (Q : Adapter.Full D) {s : Scope} {d : Surface.Decl} {pub : Publication}
  (c : Reconstructed t w s d pub f B) (plain : ¬ generates c.batch.group.members)

theorem prepend (ext : Prefix (w := w) p) (fuel : Nat)
    (supply : p.prepared.predicates?.isSome) (first : uncontested p ext fuel s d pub)
    {jobs : List Elaboration.Job}
    (tail : ∃ code, compileWith fuel (c.world Q plain) (p.hooks.forward (c.advance p Q plain ext)) jobs =
      .ok ⟨v, code⟩) :
    ∃ code, compileWith fuel w (p.hooks.forward ext) (.install s d pub :: jobs) = .ok ⟨v, code⟩ := by
  let g := c.batch
  let i := g.withFull Q (included p) ext.rules_eq plain
  let go := fun ps => Elaboration.synthGroup w ((p.hooks.forward ext).runGroup w rfl rfl) s.visible ps fuel
  have ran : (p.hooks.forward ext).runInstallKeys w rfl rfl s d pub go = some (.ok i.checked) := by
    change p.hooks.runInstallKeys w ext.rules_eq ext.types_eq s d pub go = _
    have h := selected p supply w ext.rules_eq ext.types_eq s pub d go g.group.original
      (Option.isNone_iff_eq_none.mp first)
    erw [h, Adapter.logicalInstall_preserved _ _ _ c.checked, ← Adapter.installWithFull_eq Q, c.install Q plain]
    rfl
  have provided : pub.provided s w i.world := by
    unfold i
    erw [Adapter.Batch.withFull_eq]
    exact g.logical_provided _ _ _
  obtain ⟨more, hm⟩ := tail
  refine ⟨.install i.checked provided more, ?_⟩
  simp only [compileWith, go, ran, bind, Except.bind]
  erw [dite_eq_left provided, hm]
  rfl

end Silmaril.Logic.Lem.Indreln.Source.Comparison.Proofs
