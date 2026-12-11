module

public import Silmaril.Logic.Lem.NameRestriction.Defs
public import Silmaril.Logic.Lem.Numeric.Vector.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Thms

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Elaboration
variable {rs : Table}
section
variable {F : Core.Fragment} {n : Nat} {ns : Namespace} {ls : List String} {Γ : Core.Ctx n ls.length}

theorem access_iff {src : Surface.Expr} {lo hi} {op : Core.Ref F n} {u : Core.Linked F n ls.length} :
    Safe rs ns ls Γ (.access src lo hi) (.app (.global op) u) ↔ Safe rs ns ls Γ src.val u := by
  constructor
  · rintro ⟨_, h, valid⟩
    cases h with | access sub => exact ⟨_, sub, valid⟩
  · rintro ⟨_, h, valid⟩
    exact ⟨_, .access h, valid⟩

private theorem cons_iff {x : Surface.Expr} {xs} {op : Core.Ref F n} {u v : Core.Linked F n ls.length} :
    Safe rs ns ls Γ (.vector (x :: xs)) (.app (.app (.global op) u) v) ↔
      Safe rs ns ls Γ x.val u ∧ Safe rs ns ls Γ (.vector xs) v := by
  constructor
  · rintro ⟨_, h, ok⟩
    cases h with
    | vector l r =>
      exact ⟨⟨_, l, fun site mem => ok site (List.mem_append_left _ mem)⟩,
        ⟨_, r, fun site mem => ok site (List.mem_append_right _ mem)⟩⟩
  · rintro ⟨⟨_, l, hl⟩, ⟨_, r, hr⟩⟩
    exact ⟨_, .vector l r, fun site mem => (List.mem_append.mp mem).elim (hl site) (hr site)⟩

theorem vector_iff (f : Core.Hom Numeric.Vector.fragment F) (a : Core.Ty n) (xs : List Surface.Expr)
    (us : Fin xs.length → Core.Term F Γ a) :
    Safe rs ns ls Γ (.vector xs) (Numeric.Vector.build f a xs.length us).erase ↔
      ∀ i, Safe rs ns ls Γ (xs.get i).val (us i).erase := by
  induction xs with
  | nil =>
    exact ⟨fun _ i => i.elim0, fun _ => ⟨[], .emptyVector, by simp⟩⟩
  | cons x xs ih =>
    apply Iff.trans cons_iff
    rw [ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩
end

variable {w v z : World} {s : Scope} {sp : Surface.Span} {ts : Surface.Targets}
    {b : Surface.Binding Surface.Expr} {pub : Publication} {x : Surface.Name} {rhs : Surface.Expr}

theorem family {jobs} {code : Code w jobs v} (ok : CodeOK rs code)
    (after : Extension v z) (job : Job.install s ⟨sp, .value (.plain ts b)⟩ pub ∈ jobs)
    (shape : bindingRhs b = some (x, rhs)) :
    pub = {families := [x.val]} ∧
    ∃ f, z.familyAt (s.key x.val) = some f ∧ FamilyOK rs s.visible rhs f.profile := by
  induction code with
  | done => cases job
  | defn _ _ _ _ _ ih | claim _ _ ih =>
    exact ih ok.2 after ((List.mem_cons.mp job).resolve_left (by simp))
  | install i _ rest ih =>
    rcases List.mem_cons.mp job with eq | mem
    · cases eq
      rcases ok.1 with (no | ⟨_, _, eq, bare, _⟩) | ⟨_, _, _, _, f, node, spell, hp, _, found, _, safe⟩
      · cases no
      · cases eq; rw [shape] at bare; cases bare
      cases node
      cases Option.some.inj (shape.symm.trans spell)
      exact ⟨hp, _, (rest.extension.comp after).family found, safe⟩
    · exact ih ok.2 after mem

end Silmaril.Logic.Lem.NameRestriction.Proofs
