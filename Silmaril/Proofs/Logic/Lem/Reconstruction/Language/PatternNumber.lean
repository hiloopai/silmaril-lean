module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternEmit
public import Silmaril.Logic.Lem.Pattern.Number.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Number.Proofs

open Core Elaboration
variable {F G : Fragment} {n k : Nat} {a b : Ty n} {notes : Notes}
    {path key : Key} {v : Valid notes} {ns : Namespace}

private theorem map_cast (f : Hom F G) (e : a = b) (t : Pattern.Closed F a) :
    (e ▸ t : Pattern.Closed F b).map f = e ▸ t.map f := by cases e; rfl

private theorem apps (f : Hom F G) {ts : Fin k → Ty n} (t : Pattern.Closed F (Ty.arrows ts a))
    (xs : ∀ i, Pattern.Closed F (ts i)) :
    (Term.apps t xs).map f = Term.apps (t.map f) (fun i => (xs i).map f) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (.app t (xs 0)) (fun i => xs i.succ)

private theorem build {u : Classes.Goal n} {p : Classes.Evidence F u} {t : Pattern.Closed F u.dict}
    (f : Hom F G) (h : Classes.Builds (fun _ => none) p t) :
    Classes.Builds (fun _ => none) (p.map f) (t.map f) := by
  induction h with
  | need _ e => cases e
  | use r σ eq cs xs _ ih =>
    have id : (r.call σ eq xs).map f = (r.map f).call σ eq (fun i => (xs i).map f) := by
      unfold Classes.Entry.call Classes.Qualified.apply Ref.term
      erw [map_cast, apps, map_cast]
      rfl
    rw [id]
    exact .use _ _ _ _ _ ih

variable {w : World} {g : Store} (s : Symbols g w)

private theorem installed (v : Valid g.ordinary) :
    Classes.Adapter.Installed w (context g.ordinary).factories
      ((entries v).map (Classes.Entry.map ((slots g).comp s.qualified))) := by
  let table := (context g.ordinary).factories
  let item (x : {e // e ∈ table}) : Classes.Entry w.frag :=
    ⟨x.val.2, v x.val x.property, s.qualified _ (.factory x.val.1 x.val.2 x.property)⟩
  have each (xs : List {e // e ∈ table}) : Classes.Adapter.Installed w (xs.map Subtype.val) (xs.map item) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons x.val.1 (item x) (s.fits _ (.factory x.val.1 x.val.2 x.property)) ih
  have h := each table.attach
  change Classes.Adapter.Installed w table.attach.unattach _ at h
  rw [List.unattach_attach] at h
  rw [entries, List.map_map]
  exact h

private theorem projected {v : Valid g.ordinary} (u : Method v path key a b) :
    Pattern.Number.Projected w (context g.ordinary)
      ((entries v).map (Classes.Entry.map ((slots g).comp s.qualified))) path key a
      (u.code ((slots g).comp s.qualified) w.data) := by
  rcases u with ⟨cls, index, hp, found, rfl, ho, rfl, dict⟩
  let x := Qualified.Slot.method (g := g) cls index found
  exact .intro hp (.method cls index (s.qualified _ x) found rfl ho (s.fits _ x))
    (dict.selected.map _) (build _ dict.builds)

theorem selected {base : TypeModel} {hd : w.types = Library.Scalar.types base}
    (u : Methods g.ordinary ns a) (lib : Library.Adapter.Imports base w hd) (k : Nat) :
    letI := Library.Scalar.types base
    Pattern.Number.Selected lib (context g.ordinary) ns k
      (u.code ((slots g).comp s.qualified) w.data ((Library.Scalar.payload k).map lib.scalar.hom)) := by
  refine ⟨⟨u.visible, ?_, ?_⟩, u.clear, u.concrete, _, _, installed s u.valid, projected s u.convert,
      projected s u.le, projected s u.sub, rfl⟩
  · simp [u.convert.found, u.numeral]
  · obtain ⟨v, _, _, _, ⟨c, i, _, hc, hk, _, _, _⟩, he, _, _⟩ := u
    change c = Classes.Adapter.numeralClass at he
    subst c
    have hi : i = Classes.Adapter.conversion := @Subsingleton.elim (Fin 1) _ i 0
    subst i
    have h := s.fits _ (.method _ _ hc)
    exact congrArg (Option.map Sigma.fst) h

variable {D : TypeModel} {δ : TyEnv n} {M : @Model D F} {f : Hom (fragment notes) F} {A : @Model D names}
    {data : Hom Data.fragment F}

theorem eval (u : Method v path key a b) (hf : M.reduct f = A.reduct keys) (hd : M.reduct data = Data.model) :
    (u.code f data).value M δ = u.value A δ := by
  rcases u with ⟨c, i, hp, h, hk, original, rfl, dict⟩
  change (Classes.Dictionary.project data (dict.val.map f) i).value M δ =
    Classes.Dictionary.get δ (dict.value (A.reduct keys) δ (fun i => i.elim0)) i
  erw [Term.value, Classes.Dictionary.project_eval _ _ _ _ hd, Term.eval_map, hf, dict.eval]

variable {O : @Pattern.Observations D} {ops : @Ops D n δ} {k : Nat} (u : Methods notes ns a)

theorem shifted (P : Pattern.Includes M Pattern.Primitives.model) (t : Pattern.Number.Ops F a) (x : String)
    (val : t.numeral.value M δ = u.threshold ops k)
    (le : t.le.value M δ = u.le.value ops.factories δ)
    (sub : t.sub.value M δ = u.sub.value ops.factories δ) :
    Implements ops (.shifted u k x) (if k = 0 then .bind x else t.offset.pat P x) := by
  unfold Tree.shifted
  split
  · exact .bind _
  · refine .both (.via ?_ (.literal rfl)) (.via ?_ (.bind _))
    · intro y z
      change _ ↔ t.le.value M δ (t.numeral.value M δ) y = z
      rw [val, le]; rfl
    · intro y z
      change _ ↔ (t.offset (M := M)).subtract.get.value M δ y = z
      rw [Pattern.Number.Ops.subtract_value, val, sub]; rfl

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Number.Proofs
