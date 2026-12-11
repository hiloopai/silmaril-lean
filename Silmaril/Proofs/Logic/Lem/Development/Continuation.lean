module

public import Silmaril.Logic.Lem.Development.Continuation.Defs

public section

namespace Silmaril.Logic.Lem.Development.Proofs
open Core
open Elaboration (World Extension Files Build Claim Key DevelopmentWith)

variable {t : Surface.Target} {fs gs : List Surface.File} {reg mid out : Elaboration.Registry}
  {u v w : World}

private theorem files_hom (a : Files t reg u fs mid v) (b : Files t mid v gs out w) :
    (a.append b).extension.hom = a.extension.hom.comp b.extension.hom := by
  induction a with
  | nil => rfl
  | cons x more ih => exact congrArg (x.code.extension.hom.comp ·) (ih b)

private def read (k : Key) (cs : List (Claim u)) :=
  (cs.find? fun c => c.key == k).map assertion

private theorem read_append (k : Key) (cs ds : List (Claim u)) :
    read k (cs ++ ds) = (read k cs).or (read k ds) := by
  simp only [read, List.find?_append, Option.map_or]

private theorem read_map (k : Key) (f : Extension u v) (cs : List (Claim u)) :
    read k (cs.map (Claim.map f)) = (read k cs).map (Sentence.map f.hom) := by
  simp only [read, List.find?_map, Option.map_map]
  have eq : assertion ∘ Claim.map f = Sentence.map f.hom ∘ assertion :=
    funext fun p => congrArg Term.close (Term.map_comp _ _ _)
  rw [eq]
  rfl

private theorem read_files (k : Key) (a : Files t reg u fs mid v) (b : Files t mid v gs out w) :
    read k (a.append b).claims =
      ((read k a.claims).map (Sentence.map b.extension.hom)).or (read k b.claims) := by
  induction a with
  | nil => rfl
  | cons x more ih =>
    simp only [Files.append, Files.claims, read_append, read_map, files_hom, ih, Option.map_or,
      Option.map_map, Option.or_assoc]
    have eq : Sentence.map (more.extension.hom.comp b.extension.hom) =
        Sentence.map b.extension.hom ∘ Sentence.map more.extension.hom :=
      funext (Core.plain.map_comp more.extension.hom b.extension.hom)
    rw [eq]

theorem named_append (a : Build t reg u fs) (b : Build t a.exports a.world gs) (k : Key) :
    named (a.append b) k = ((named a k).map (Sentence.map b.files.extension.hom)).or (named b k) :=
  read_files k a.files b.files

theorem append_value_eq (a : Build t reg u fs) (b : Build t a.exports a.world gs)
    {s : Scheme} {x y : Key} (old : Shallow.Value a x s)
    (now : Shallow.Value (a.append b) y s) (eq : old.key = now.key) (δ : TyEnv s.arity) :
    old.apply δ = now.apply δ := by
  have h := b.files.extension.lookup old.found
  rw [eq] at h
  have sym : b.files.extension.hom s old.symbol = now.symbol :=
    eq_of_heq (Sigma.mk.inj (Option.some.inj (h.symm.trans now.found))).2
  rw [Shallow.Value.apply, Shallow.Value.apply, ← sym]
  exact congrFun (congrFun (congrFun
    (b.files.extension.runtimeAt_reduct a.files.extension.types_eq).symm s) old.symbol) δ

variable {r : Elaboration.Rules} {I : TypeModel}

theorem linkAfter_append {hooks : Elaboration.Hooks (some r) I}
    {d : DevelopmentWith r I fs} {next : DevelopmentWith r I (fs ++ gs)}
    (ok : Elaboration.linkAfter hooks d gs = .ok next) :
    ∃ more : Build r.target d.exports d.world gs, next = d.append more := by
  unfold Elaboration.linkAfter at ok
  split_ifs at ok with h h'
  · contradiction
  · cases hv : Elaboration.validateAgainst d.exports gs
    · rw [hv] at ok; contradiction
    · cases hb : Elaboration.buildWith r.target d.exports d.world
          (hooks.forward d.files.extension) gs.length gs with
      | error e => rw [hv, hb] at ok; contradiction
      | ok more => rw [hv, hb] at ok; exact ⟨more, (Except.ok.inj ok).symm⟩
  · contradiction

theorem native_after {s : Elaboration.Rules} {J : TypeModel}
    {d : DevelopmentWith r I fs} {next : DevelopmentWith s J gs}
    (h : Continues d next) {k : Key} (old : Shallow.NamedClaim d k) (now : Shallow.NamedClaim next k) :
    old.Holds ↔ now.Holds := by
  obtain ⟨f, hf, keys⟩ := h
  have eq := Option.some.inj ((keys k _ (native_iff old).1).symm.trans (native_iff now).1)
  erw [(native_iff old).2, (native_iff now).2, ← eq]
  have h := f.conservative hf.2 ∅ (assertion old.claim)
  erw [Set.image_empty] at h
  exact h

end Silmaril.Logic.Lem.Development.Proofs
