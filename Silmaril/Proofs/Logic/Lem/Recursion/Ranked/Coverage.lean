module

public import Silmaril.Logic.Lem.Recursion.Ranked.Targets
public import Silmaril.Logic.Lem.Development.Recursive.Total

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Proofs
open Core
variable {n : Nat} {F : Fragment} {a c b : Ty n} {I : TypeModel}
  (e : Arms F a c b) (M : Model F) (δ : TyEnv n)

private theorem next_some (x : Val δ a) (go : e.stops M δ x = false) (d : Nat) :
    (e.group.eval M δ (d + 1) ⟨0, x⟩).isSome →
    (e.group.eval M δ d ⟨0, e.key M δ x⟩).isSome := by
  change (if e.stops M δ x then some (e.answer M δ x) else
    (e.group.eval M δ d ⟨0, e.key M δ x⟩).bind _).isSome → _
  simp only [go, Bool.false_eq_true, ↓reduceIte]
  cases e.group.eval M δ d ⟨0, e.key M δ x⟩ with
  | none => exact id
  | some _ => exact fun _ => rfl

theorem rank_of_total (h : e.group.Total M δ) : Nonempty (e.Rank M δ) := by
  have ends (x : Val δ a) : ∃ d, (e.group.eval M δ d ⟨0, x⟩).isSome := by
    obtain ⟨v, d, hv⟩ := (e.group.total_iff M δ).mp h ⟨0, x⟩
    exact ⟨d, by rw [hv]; rfl⟩
  refine ⟨⟨fun x => Nat.find (ends x), fun x go => ?_⟩⟩
  have atMin := Nat.find_spec (ends x)
  cases eq : Nat.find (ends x) with
  | zero => rw [eq] at atMin; cases atMin
  | succ d =>
    rw [eq] at atMin
    exact Nat.lt_succ_of_le (Nat.find_min' _ (next_some e M δ x go d atMin))

variable {M δ} {J : TypeModel} {N : @Model J F} {ε : TyEnv n}

theorem related (r : e.Rank M δ)
    (A : @Val _ I δ a → @Val _ J ε a → Prop)
    (C : @Val _ I δ c → @Val _ J ε c → Prop)
    (B : @Val _ I δ b → @Val _ J ε b → Prop)
    (guard : ∀ x y, A x y → e.stops M δ x = e.stops N ε y)
    (base : ∀ x y u v, A x y → C u v → e.stops M δ x = true → B (e.answer M δ x u) (e.answer N ε y v))
    (next : ∀ x y, A x y → e.stops M δ x = false → A (e.key M δ x) (e.key N ε y))
    (update : ∀ x y u v, A x y → C u v → e.stops M δ x = false → C (e.accum M δ x u) (e.accum N ε y v))
    {f : @Val _ I δ a → @Val _ I δ c → @Val _ I δ b} {g : @Val _ J ε a → @Val _ J ε c → @Val _ J ε b}
    (hf : e.Equation M δ f) (hg : e.Equation N ε g) :
    ∀ x y u v, A x y → C u v → B (f x u) (g y v) := by
  intro x
  induction x using (measure r.size).wf.induction with
  | h x ih =>
    intro y u v xy uv
    rw [hf x u, hg y v, ← guard _ _ xy]
    cases test : e.stops M δ x
    · exact ih _ (r.decreases _ test) _ _ _ (next _ _ xy test) (update _ _ _ _ xy uv test)
    · exact base _ _ _ _ xy uv test

open Development (Contract totalSolutions)
variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
  (o : Origin w s b) (r : o.Ranks) (C : Contract w.frag)

theorem total_portable {v : Elaboration.World} (P : Development.InstallPolicy)
    (tail : Elaboration.Extension (o.world r) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (totalSolutions o.arms.group))))).Model) :
    v.lookup (s.key (Source.name b)) = some (o.entry.map tail.hom) ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      ∃ tot : ∀ δ, o.arms.group.Total (N.reduct Hom.left) δ,
        N = o.arms.group.extend (N.reduct Hom.left) tot ∧ o.arms.Equations N ∧ Source.GroupTargets o.arms.group N := by
  let _ := A.val.types
  let D := C.extend Hom.left (Development.primitives (totalSolutions o.arms.group))
  have adm := ((Development.inclusion P tail D).reduct A).property
  change A.val.reduct (Development.inclusion P tail D).hom ∈ D.admitted at adm
  erw [Development.inclusion_hom P tail D, Development.Contract.admitted_extend] at adm
  let M := A.val.reduct tail.hom
  obtain ⟨tot, eq⟩ := Development.admitted_totalSolutions o.arms.group M adm.2
  have ok : o.arms.group.Valid M.terms := eq.symm ▸ o.arms.group.extend_valid _ tot
  exact ⟨tail.lookup (o.lookup r), tot, eq, (o.arms.valid_iff _).mp ok, Source.groupTargets_iff.mpr ok⟩

end Silmaril.Logic.Lem.Recursion.Ranked.Proofs
