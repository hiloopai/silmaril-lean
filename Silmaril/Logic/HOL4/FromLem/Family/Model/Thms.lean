module

public import Silmaril.Logic.HOL4.FromLem.Family.Model.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Family.Model

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Family

open Lem CategoryTheory

variable {n : Nat} {F G : Core.Fragment} {T : Core.TypeModel} {l : Layout n}

theorem model_map (b : Binding F l) (f : Core.Hom F G) (M : Core.Model G) (δ : Core.TyEnv n) :
    model (l := l) (b.map f) M δ = model b (M.reduct f) δ :=
  Proofs.Logic.HOL4.FromLem.Family.model_map b f M δ

theorem eval_at (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n)
    {j : Nat} {r : Core.Ref F n} (h : b.refs[j]? = some r)
    (fit : l.table.slots[j]? = some r.type)
    {Δ : List (Ty l.vocab.ops 0)} (η : Env (l.vocab.model T δ) Δ) :
    HEq ((l.at fit).denote (model b M δ) η) (r.eval M δ) :=
  Proofs.Logic.HOL4.FromLem.Family.eval_at b M δ h fit η

/-- Component sentences are unrestricted HOL4 sentences. One Lem
interpretation induces all models of a family, across layouts. -/
noncomputable def family : Targets.Family.{1, 1} where
  Layout := Layout
  room l := room l.sig
  Bind := Binding
  rename f b := b.map f
  rename_id b := b.map_id
  rename_comp f g b := b.map_comp f g
  induce b M δ := letI := M.types; Discrete.mk (model b M.terms δ)
  induce_rename f b M δ := letI := M.types; congrArg Discrete.mk (model_map b f M.terms δ)

abbrev Supply := ∀ n, Vocabulary n

noncomputable def supply : Supply := fun n => Classical.choice (vocabulary_exists n)

def sentence (V : Supply) (p : Core.Sentence F) : family.Assertion F :=
  ⟨p.params, automatic (V _) p.body, Lem.ToHOL.binding p.body,
    sentenceAt (automatic (V _) p.body) 0 p.body (Segment.whole _)⟩

end Silmaril.Logic.HOL4.FromLem.Family
