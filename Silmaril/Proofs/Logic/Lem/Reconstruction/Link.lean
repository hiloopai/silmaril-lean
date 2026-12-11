module

public import Silmaril.Logic.Lem.Reconstruction.Link

/-! # Agreement of the two ways of transporting all claim bodies -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Proofs
open Core Elaboration
variable {w u v : World} {ns : Namespace} {e : Surface.ExprNode} {jobs : List Job}

variable {F G H K : Fragment}

private theorem linked_comp {n d} (b : Linked F n d) (f : Hom F G) (g : Hom G H) :
    b.map (f.comp g) = (b.map f).map g := by
  induction b with
  | var | bool | global => rfl
  | lam _ _ ih => simp only [Linked.map, ih]
  | app _ _ ih jh => simp only [Linked.map, ih, jh]

private theorem matrix_comp (b : Matrix F) (f : Hom F G) (g : Hom G H) :
    b.map (f.comp g) = (b.map f).map g := by
  cases b <;> simp only [Matrix.map, linked_comp]

private theorem assoc (f : Projection F G) (g : Projection G H) (h : Projection H K) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  simp only [Projection.comp, List.map_append, List.map_map, Function.comp_def, List.append_assoc,
    Goal.map, ← matrix_comp]
  rfl

theorem goal_map (q : Obligation u) (f : Extension u v) : goal (q.map f) = (goal q).map f.hom :=
  congrArg (Prod.mk q.job) (matrix_comp (eraseMatrix q.body) q.extension.hom f.hom)

private theorem check_natural {n d} (Γ : Ctx n d) (b : Linked F n d) (f : Hom F G) :
    ((b.map f).check Γ .bool).map Term.close =
      ((b.check Γ .bool).map Term.close).map (Sentence.map f) := by
  cases h : b.check Γ .bool with
  | some t =>
    rw [← (Linked.check_eq_some_iff t).mp h, ← Term.erase_map,
      (Linked.check_eq_some_iff (t.map f)).mpr rfl]
    rfl
  | none =>
    cases hg : (b.map f).check Γ .bool with
    | none => rfl
    | some _ =>
      have ht := (hasType_map_iff f).mp (check_isSome_iff.mp (show ((b.map f).check Γ .bool).isSome by rw [hg]; rfl))
      have ok := check_isSome_iff.mpr ht
      rw [h] at ok
      cases ok

theorem sentence_map (b : Matrix F) (f : Hom F G) :
    (b.map f).sentence? = b.sentence?.map (Sentence.map f) := by
  cases b with
  | concrete x => exact check_natural Fin.elim0 x f
  | schema _ ds _ x => exact check_natural ds.ctx x f

private theorem check_map {n d} {Γ : Ctx n d} (b : Term w.frag Γ .bool) (f : Hom w.frag v.frag) :
    ((b.erase.map f).check Γ .bool).map Term.close = some (b.close.map f) := by
  rw [← Term.erase_map, (Linked.check_eq_some_iff (b.map f)).mpr rfl]
  rfl

theorem goal_sentence (q : Obligation v) : (goal q).2.sentence? = some q.sentence := by
  obtain ⟨_, _, _, _, _, b, f⟩ := q
  cases b with
  | concrete t | schema _ _ _ _ t => exact check_map t.term f.hom

theorem code_link (c : Code w jobs v) :
    (eraseCode c).link (code_typed c) = ⟨c.extension.hom, c.obligations.map goal⟩ := by
  induction c with
  | done => rfl
  | install i hp rest ih | defn _ _ _ _ rest ih | claim _ rest ih =>
    simp only [eraseCode, Script.link, ih]
    rfl

theorem files_link {t reg fs out} (s : Files t reg w fs out v) :
    (eraseFiles s).link (files_typed s) = ⟨s.extension.hom, s.obligations.map goal⟩ := by
  induction s with
  | nil => rfl
  | cons a tail ih =>
    change ((eraseCode a.code).link _).comp ((eraseFiles tail).link _) = _
    rw [code_link, ih]
    simp only [Projection.comp, Files.extension, Extension.hom, Files.obligations, List.map_append,
      List.map_map, Function.comp_def, goal_map]

theorem link_append {reg mid out xs ys t}
    (a : Chain reg w xs mid u) (b : Chain mid u ys out v)
    (ha : a.Typed t) (hb : b.Typed t) (hab : (a.append b).Typed t) :
    (a.append b).link hab = (a.link ha).comp (b.link hb) := by
  induction a with
  | nil => rfl
  | cons first tail ih =>
    change (first.script.link ha.1.typed).comp ((tail.append b).link hab.2) = _
    rw [ih b ha.2 hb, ← assoc]
    rfl

end Silmaril.Logic.Lem.Reconstruction.Proofs
