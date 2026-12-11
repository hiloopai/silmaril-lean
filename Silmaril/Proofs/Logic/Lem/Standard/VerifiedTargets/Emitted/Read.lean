module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Check

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs

open Core
variable {F : Fragment} {I : ImportsTable F} {n d : Nat} {xs ys : Fields} {A : Ty 0}

private theorem type_exact (ok : readType n xs = some (A, ys)) : xs = typeFields A ++ ys := by
  induction n generalizing xs A ys with
  | zero => cases xs <;> cases ok
  | succ n ih =>
    unfold readType at ok
    split at ok <;> try {cases ok; rfl}
    · cases Nat.succ.inj ‹n + 1 = _›
      obtain ⟨⟨a, mid⟩, h, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨b, rest⟩, g, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq; rw [ih h, ih g]
      change "sum" :: (_ ++ (_ ++ _)) = ("sum" :: typeFields a ++ typeFields b) ++ ys
      simp
    · cases Nat.succ.inj ‹n + 1 = _›
      obtain ⟨⟨a, rest⟩, h, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq; rw [ih h]; rfl
    · cases Nat.succ.inj ‹n + 1 = _›
      obtain ⟨⟨a, rest⟩, h, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq; rw [ih h]; rfl
    · rename_i op zs _ _ _ _ _ _ _ _ _ _ _ eqN
      cases Nat.succ.inj eqN
      obtain ⟨_, test, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨a, mid⟩, h, more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨b, rest⟩, g, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      have either : op = "arr" ∨ op = "prod" := by
        by_cases h : op = "arr"
        · exact .inl h
        · exact .inr (by simpa [guard, h] using test)
      rw [ih h, ih g]
      rcases either with rfl | rfl <;> simp [typeFields]
    · cases ok

private def resolved (I : ImportsTable F) : {d : Nat} → Core.Linked F 0 d → Prop
  | _, .global r => I.find (I.name r) r.type = some r
  | _, .var _ | _, .bool _ => True
  | _, .lam _ b => resolved I b
  | _, .app f x => resolved I f ∧ resolved I x

private theorem resolved_erase {Γ : Ctx 0 d} (x : Term F Γ A) :
    resolved I x.erase ↔ ∀ r ∈ Lem.ToHOL.refs x, I.find (I.name r) r.type = some r := by
  induction x <;> simp_all [Term.erase, Lem.ToHOL.refs, resolved, or_imp, forall_and]

private theorem body_exact {x : Core.Linked F 0 d} (ok : readBody I n d xs = some (x, ys)) :
    xs = bodyFields I x ++ ys ∧ resolved I x := by
  induction n generalizing xs d ys with
  | zero => cases xs <;> cases ok
  | succ n ih =>
    unfold readBody at ok
    split at ok
    · cases ok; exact ⟨rfl, trivial⟩
    · cases ok; exact ⟨rfl, trivial⟩
    · obtain ⟨i, h, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      have test := List.find?_some h
      exact ⟨by rw [bodyFields, of_decide_eq_true test]; rfl, trivial⟩
    · obtain ⟨⟨a, rest⟩, h, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r, found, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      have mem := (I.find_iff _ _).mp found
      have test := (List.mem_filter.mp (mem.symm ▸ List.mem_singleton_self r)).2
      have both := of_decide_eq_true test
      refine ⟨?_, ?_⟩
      · rw [type_exact h, bodyFields, both.1, both.2]; rfl
      · rw [resolved, both.1, both.2]; exact found
    · cases Nat.succ.inj ‹n + 1 = _›
      obtain ⟨⟨a, mid⟩, h, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨b, rest⟩, g, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq; refine ⟨?_, (ih g).2⟩
      rw [type_exact h, (ih g).1]; simp [bodyFields]
    · cases Nat.succ.inj ‹n + 1 = _›
      obtain ⟨⟨f, mid⟩, h, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨y, rest⟩, g, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq; refine ⟨?_, (ih h).2, (ih g).2⟩
      rw [(ih h).1, (ih g).1]; simp [bodyFields]
    · cases ok

theorem read_exact {header : Fields} {x : Term F Fin.elim0 A} (ok : read I header A xs = some x) :
    xs.take 4 = header ∧ xs = header ++ typeFields A ++ bodyFields I x.erase ∧
    ∀ r ∈ Lem.ToHOL.refs x, I.find (I.name r) r.type = some r := by
  obtain ⟨_, head, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨B, mid⟩, h, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_, ty, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨b, rest⟩, g, eq⟩ := Option.bind_eq_some_iff.mp more
  cases rest with
  | cons => cases eq
  | nil =>
    have name : xs.take 4 = header := by simpa [guard] using head
    have same : A = B := by simpa [guard] using ty
    have raw := (Core.Linked.check_eq_some_iff x).mp eq
    refine ⟨name, ?_, (resolved_erase x).mp (raw ▸ (body_exact g).2)⟩
    rw [← List.take_append_drop 4 xs, name, type_exact h, (body_exact g).1,
      raw, same, List.append_nil, List.append_assoc]

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Proofs
