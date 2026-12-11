module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Supply

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs

open Core
open Elaboration (Scope World Publication Rules)

variable {t : Surface.Target} {r : Rules} {w : World} {s : Scope} {d : Surface.Decl} {pub : Publication}

theorem package_eq_logical {rs rules} {b : Linked (environment s) w s rs rules}
    (p : Program b) (ha : Advertised b) (plain : ¬ generates rs) :
    p.package ha = logicalPackage b plain ha := by
  have runtime := logical_unique b plain p.interprets
  have generic : (fun [T : TypeModel] => p.abstractModel T) =
      (fun [T : TypeModel] => logicalModel b plain (@w.model T)) := by
    funext T ty c δ
    cases c with
    | rel i =>
      unfold Program.abstractModel
      rw [p.predicates_eq]
      rfl
    | extra hg _ => exact (plain hg).elim
  unfold Program.package logicalPackage
  simp only [runtime, generic, least_eq_logical]

theorem logical_provided (g : Batch t w s d pub) (hp : (policy t).Included r)
    (hr : w.rules = some r) (plain : ¬ generates g.group.members) :
    pub.provided s w (g.logical hp hr plain).world := by
  let b := g.group.linked
  have ha : Advertised b := g.advertised
  have hn : pub.values = (symbols b).map (spelling b) :=
    (congrArg Publication.values g.published).trans ha.1.symm
  have he : pub.aliases = [] := congrArg Publication.aliases g.published
  have hf : pub.families = [] := congrArg Publication.families g.published
  have valid : (g.logical hp hr plain).world.validFamilies :=
    World.batch_validFamilies _ (logicalPackage b plain ha).implementation
      (logicalPackage b plain ha).abstractModel g.compatible
  simp only [Publication.provided, Publication.providedFamilies, valid, he, hf, List.all_nil, Bool.and_true,
    Publication.providedValues, hn, List.all_eq_true]
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  have hl : (g.logical hp hr plain).world.lookup (s.key (spelling b c)) = some (c.map Hom.right) := by
    simp only [Batch.logical, World.install, World.batch, logicalPackage, b, lookup_exact _ g.advertised]
  rw [hl, ha.2.2 _ hx, Bool.true_and]
  cases c with | mk _ sym =>
    cases sym with
    | extra hg _ => exact (plain hg).elim
    | rel i =>
      have hs := (b.fresh.2.2.2.1 i).2.2.2
      change ((s.pending.lookup (b.block.names i)).map _).getD _ = _ at hs
      change (s.pending.lookup (b.block.names i)).all _ = true
      cases left : s.pending.lookup (b.block.names i) with
      | none => rfl
      | some sig =>
        simp only [left, Option.map_some, Option.getD_some] at hs
        exact decide_eq_true hs

theorem logical_generated (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) {ts rs rules} (hd : d.val = .relations ts rs rules) (hg : generates rs)
    (strict : ¬ NoModes rs ∨ (install hp hr realize s d pub).isOk) :
    logicalInstall hp hr realize s d pub = install hp hr realize s d pub := by
  unfold logicalInstall install
  unfold install at strict
  cases checked : checkBatch t w s d pub with
  | error e => rfl
  | ok g =>
    have he := Surface.DeclNode.relations.inj (g.group.original.symm.trans hd)
    have h : generates g.group.members := he.2.1.symm ▸ hg
    rw [checked] at strict
    change ¬ NoModes rs ∨ (g.executable hp hr realize).isOk at strict
    change (if _ : generates g.group.members then _ else _) = g.executable hp hr realize
    rw [dite_eq_left h]
    unfold Batch.generated
    cases run : g.executable hp hr realize with
    | ok => rfl
    | error e =>
      have requested : ¬ NoModes g.group.members := by
        rw [he.2.1]; exact strict.resolve_right (by rw [run]; exact Bool.false_ne_true)
      exact dite_eq_right requested

private theorem single {hooks : Elaboration.Hooks w.rules w.types} (i : Elaboration.CheckedInstallation w s d pub)
    (ok : pub.provided s w i.world) (run : ∀ go, hooks.runInstallKeys w rfl rfl s d pub go = some (.ok i))
    (fuel : Nat) : ∃ code, Elaboration.compileWith fuel w hooks [.install s d pub] = .ok code := by
  refine ⟨⟨i.world, .install i ok (.done _)⟩, ?_⟩
  simp only [Elaboration.compileWith, run]
  exact dite_eq_left ok

theorem plain_job {D : TypeModel} (hp : (policy t).Included r) (realize : Realizer D)
    (ext : Elaboration.Extension (World.start r D) w) (g : Batch t w s d pub)
    (plain : ¬ generates g.group.members) (checked : checkBatch t w s d pub = .ok g) (fuel : Nat) :
    ∃ code, Elaboration.compileWith fuel w (Elaboration.Hooks.forward (logicalHooksIn hp D realize) ext)
      [.install s d pub] = .ok code := by
  have hr : w.rules = some r := ext.rules_eq
  have hd : w.types = D := ext.types_eq
  have ran : logicalInstall hp hr (hd.symm ▸ realize) s d pub = .ok (g.logical hp hr plain) := by
    unfold logicalInstall; rw [checked]; exact dite_eq_right plain
  have ok := logical_provided g hp hr plain
  refine single (g.logical hp hr plain).checked ok ?_ fuel
  intro go
  simp only [Elaboration.Hooks.runInstallKeys, Elaboration.Hooks.runInstall, Elaboration.Hooks.forward, logicalHooksIn,
    g.group.original, ↓reduceIte]
  erw [logicalInstall_preserved hp hr (hd.symm ▸ realize) checked, ran]
  rfl

variable {D : TypeModel} (Q : Full D) (hp : (policy t).Included r) (hr : w.rules = some r)

theorem withFull_eq (g : Batch t w s d pub) (h : ¬generates g.group.members) :
    g.withFull Q hp hr h = g.logical hp hr h := by
  unfold Batch.withFull Batch.logical
  congr 2 <;> first | exact proof_irrel_heq _ _ | exact fullPackage_eq Q g.group.linked h g.advertised

private theorem install_eq (g : Batch t w s d pub) (h : ¬generates g.group.members)
    (p : Program g.group.linked) :
    installation hp hr g.group g.advertised g.published p = g.logical hp hr h := by
  unfold installation Batch.logical
  congr 2 <;> first | exact proof_irrel_heq _ _ | exact package_eq_logical p g.advertised h

theorem installWithFull_eq (realize : Realizer w.types) {go? : Option (Reader w s.visible)} :
    installWithFull Q hp hr realize s d pub go? = logicalInstall hp hr realize s d pub go? := by
  unfold installWithFull logicalInstall
  cases checkBatch t w s d pub go? with
  | error _ => rfl
  | ok g =>
    change (if h : generates g.group.members then _ else _) =
      if h : generates g.group.members then _ else _
    split
    · rw [show (⟨Q.specialize w.types, Q.specialize_eq _⟩ : Full _) =
        ⟨Compile.quantifierModel, rfl⟩ from Subtype.ext (Q.specialize_eq w.types)]
    · rename_i h
      unfold Batch.executable
      dsimp only
      cases compile g.group.linked realize d.span (heights g.group.linked g.group.members.length).get with
      | error e => simp only [withFull_eq]; rfl
      | ok p => simp only [install_eq hp hr g h]; rfl

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Proofs
