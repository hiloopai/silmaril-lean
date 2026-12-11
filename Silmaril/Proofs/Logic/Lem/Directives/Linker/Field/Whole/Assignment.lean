module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
open Core Elaboration Reconstruction
section Installation

variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {r : Rules}
  {w : World} {s : Scope}
  (inc : Component (rules P t) r P.types) (data : Component (P.rules t) r P.types)
  (hr : w.rules = some r) (hd : w.types = P.types)
  (go : (ps : List String) → RecurKeys w s.visible ps)

private theorem result {α β : Type 1} {x : Check α} {f : α → Check β} {y}
    (ok : x.bind f = .ok y) : ∃ a, f a = .ok y := by
  cases x with
  | error _ => cases ok
  | ok a => exact ⟨a, ok⟩

private theorem internal {l dst p xs rep on q lem i}
    (ok : installRep inc data hr hd l dst p xs go on rep q lem = .ok i) :
    (⟨i.world, i.extension⟩ : Σ v, Extension w v) = ⟨w, .id w⟩ := by
  cases rep <;> try contradiction
  case replacement rhs =>
    simp only [installRep] at ok
    obtain ⟨⟨u⟩, answer⟩ := result ok
    split at answer
    · cases answer
    · cases answer; rfl

theorem identity {d pub} {i : CheckedInstallation w s d pub}
    (ok : install inc data hr hd pub go d = some (.ok i)) :
    (⟨i.world, i.extension⟩ : Σ v, Extension w v) = ⟨w, .id w⟩ := by
  unfold install at ok
  split at ok
  · obtain ⟨⟨⟨k, hk⟩⟩, answer⟩ := result (Option.some.inj ok)
    dsimp only at answer
    split at answer
    · rename_i test
      cases test.2.2; cases answer; rfl
    · cases answer
  · obtain ⟨⟨q⟩, answer⟩ := result (Option.some.inj ok)
    dsimp only at answer
    split at answer
    · rename_i test
      cases test.2
      split at answer
      · cases answer; rfl
      · simp only [bind_pure] at answer
        exact internal inc data hr hd go answer
    · cases answer
  · cases ok

theorem assignment {d pub} {i : CheckedInstallation w s d pub}
    (ok : install inc data hr hd pub go d = some (.ok i))
    (A : Assignment) (dst : Surface.Target) (text : String) (n : Nat) :
    A i.world dst text n = (A w dst text n).map (Ref.map i.extension.hom) := by
  have h := congrArg (fun (x : Σ v, Extension w v) =>
    A x.1 dst text n = (A w dst text n).map (Ref.map x.2.hom)) (identity inc data hr hd go ok)
  apply h.mpr
  change A w dst text n = (A w dst text n).map id
  simp

end Installation

variable {A : Assignment} {w : World} {t : Surface.Target} {text : String} {n : Nat} {a : Ty n}

theorem available : (assign? A w t text a).isSome ↔ Nonempty (Assigned A w t text a) := by
  constructor
  · intro h; exact ⟨(assign? A w t text a).get h⟩
  · rintro ⟨⟨r, h, eq⟩⟩
    unfold assign?
    split <;> simp_all

theorem unique (x y : Assigned A w t text a) : x = y := by
  obtain ⟨r, h, _⟩ := x
  obtain ⟨u, g, _⟩ := y
  cases Option.some.inj (h.symm.trans g)
  rfl

variable {ps : List String} {D : TypeModel}

theorem realizes (M : @Model D w.frag) (δ : TyEnv ps.length) :
    letI := D
    Expression.Realizes (X := Quoted A w t ps) M δ Quoted.code (fun _ _ => True) (Quoted.meaning M δ) := by
  intro q n qs op cs _
  cases op with
  | token b =>
    obtain ⟨r, _, eq⟩ := b
    cases eq
    rfl

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
