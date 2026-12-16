module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Extension.Proofs

open CategoryTheory Control Visible Cslib Relation

variable {I A : Interface.{0, 0}} {T E F Q R : Type}

private theorem events_append (zs ws : List (Tick T E)) :
    events (zs ++ ws) = events zs ++ events ws := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases z <;> simp [events, ih]

private theorem join {K : LTS R (Tick T E)} {x y z : R} {us vs : List E}
    (h : Runs K x us y) (k : Runs K y vs z) :
    Runs K x (us ++ vs) z := by
  obtain ⟨zs, hz, rfl⟩ := h
  obtain ⟨ws, hw, rfl⟩ := k
  exact ⟨zs ++ ws, LTS.MTr.comp K hz hw, events_append zs ws⟩

theorem project_iff (L : LTS Q (Tick T (E ⊕ F))) (K : LTS R (Tick T E))
    (π : Q → R) (emit : F → List E) :
    (∀ x z y, L.Tr x z y → Runs K (π x) (expand emit (events [z])) (π y)) ↔
    (∀ x es y, Runs L x es y → Runs K (π x) (expand emit es) (π y)) := by
  constructor
  · rintro sim x _ y ⟨zs, run, rfl⟩
    induction run with
    | refl => exact ⟨[], .refl, rfl⟩
    | @stepL x z u zs y hz _ ih =>
      change Runs K (π x) (expand emit (events ([z] ++ zs))) (π y)
      rw [events_append, expand, List.flatMap_append]
      exact join (sim x z u hz) ih
  · intro proj x z y hz
    exact proj x (events [z]) y ⟨[z], .stepL hz .refl, rfl⟩

private theorem propagation (M : Model I T E) (P : Program I T Q) (q : Q)
    {s s' : M.State} (h : ReflTransGen M.env s s') :
    Runs (P.run M.handle M.env) (q, s) [] (q, s') := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .refl, rfl⟩
  | @head _ c h _ ih =>
    obtain ⟨zs, run, eq⟩ := ih
    exact ⟨.env :: zs, .stepL (s2 := (q, c)) ⟨rfl, h⟩ run, eq⟩

theorem erase_visible (X : Extended I A T E F) (P : Program (sum I A) T Q)
    {M : Model I T E} (π : X.base ⟶ M)
    (api : ∀ {t a r f s s'}, X.extra t a r f s s' → ReflTransGen M.env (π.fn s) (π.fn s'))
    {x y : Q × X.base.State} {es : List (E ⊕ F)}
    (h : Runs (P.run X.handle X.base.env) x es y) :
    Runs ((hide P).run M.handle M.env) (x.1, π.fn x.2) (expand (fun _ => []) es)
      (y.1, π.fn y.2) := by
  refine (project_iff (P.run X.handle X.base.env) ((hide P).run M.handle M.env)
    (fun u => (u.1, π.fn u.2)) (fun _ => [])).mp ?_ x es y h
  rintro ⟨q, s⟩ z ⟨q', s'⟩ hz
  cases z with
  | silent t => exact ⟨[.silent t], .stepL ⟨.inl hz.1, congrArg π.fn hz.2⟩ .refl, rfl⟩
  | env => exact ⟨[.env], .stepL ⟨hz.1, π.steps hz.2⟩ .refl, rfl⟩
  | effect t e =>
    obtain ⟨c, r, hi, hh⟩ := hz
    cases c <;> cases e
    case inl.inl c e =>
      exact ⟨[.effect t e], .single _ ⟨c, r, hi, π.handles hh⟩, rfl⟩
    case inl.inr | inr.inl => exact hh.elim
    case inr.inr a f =>
      obtain ⟨zs, run, eq⟩ := propagation M (hide P) q' (api hh)
      exact ⟨.silent t :: zs, .stepL (s2 := (q', π.fn s)) ⟨.inr ⟨a, r, hi⟩, rfl⟩ run, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.Extension.Proofs
