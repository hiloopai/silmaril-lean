module

public import Silmaril.Semantics.CallSpec.Defs
public import Silmaril.Semantics.Resource.Thms
import Silmaril.Proofs.Semantics.CallSpec.Laws

/-! # Composition, exact observations, readback and frames -/

public section

namespace Silmaril.Semantics.CallSpec

variable {A B C D E : Type _} {s : Spec A B} {t : Spec B C} {f : A → B} {g : B → C}

theorem Spec.graph_holds (f : A → B) : (Spec.graph f).Holds f := fun _ _ => rfl

theorem Spec.Holds.consequence (h : s.Holds f) {u : Spec A B}
    (pre : ∀ a, u.pre a → s.pre a)
    (post : ∀ a b, u.pre a → s.post a b → u.post a b) : u.Holds f :=
  fun a p => post a _ p (h a (pre a p))

theorem Spec.Holds.seq (h : s.Holds f) (j : t.Holds g) : (s.seq t).Holds (g ∘ f) :=
  fun a p => ⟨f a, h a p.1, j _ (p.2 _ (h a p.1))⟩

theorem Spec.seq_assoc (s : Spec A B) (t : Spec B C) (u : Spec C D) :
    (s.seq t).seq u = s.seq (t.seq u) :=
  Proofs.Semantics.CallSpec.seq_assoc s t u

theorem Spec.Holds.record (h : s.Holds f) (events : A → B → List E) :
    (s.record events).Holds (CallSpec.record events f) :=
  fun a p => ⟨h a p, rfl⟩

theorem Spec.Holds.seqEvents {s : Spec A (List E × B)} {t : Spec B (List E × C)}
    {f : A → List E × B} {g : B → List E × C} (h : s.Holds f) (j : t.Holds g) :
    (s.seqEvents t).Holds (CallSpec.seqEvents f g) :=
  fun a p => ⟨f a, h a p.1, (g (f a).2).1, j _ (p.2 _ (h a p.1)), rfl⟩

theorem seqEvents_assoc (f : A → List E × B) (g : B → List E × C) (h : C → List E × D) :
    seqEvents (seqEvents f g) h = seqEvents f (seqEvents g h) := by
  funext a
  simp [seqEvents, List.append_assoc]

variable {I L V R : Type _} [DecidableEq L] (m : Store L V)

theorem commit_append (xs ys : List (L × V)) :
    commit m (xs ++ ys) = commit (commit m xs) ys :=
  List.foldl_append

theorem commit_frame (ws : List (L × V)) {k : L} (h : k ∉ ws.map Prod.fst) :
    commit m ws k = m k :=
  Proofs.Semantics.CallSpec.commit_frame m ws h

/-- The prefix can alias arbitrarily. Only subsequent writes can destroy readback. -/
theorem commit_last (xs ys : List (L × V)) (k : L) (v : V) (h : k ∉ ys.map Prod.fst) :
    commit m (xs ++ [(k, v)] ++ ys) k = v := by
  rw [commit_append, commit_frame _ _ h, commit_append]
  simp [commit]

/-- Exactly when two outparameters both contain their requested values. -/
theorem commit_two_iff (i j : L) (v w : V) :
    (commit m [(i, v), (j, w)] i = v ∧ commit m [(i, v), (j, w)] j = w) ↔
      (i = j → v = w) := by
  by_cases h : i = j <;> simp [commit, h, eq_comm]

variable {K : Sort _} (key : K) [layout : OutParams key I L V A B R]

theorem Spec.Holds.out (h : s.Holds f) : (s.out key).Holds (runOut key f) :=
  fun x p => ⟨f (layout.read x.1 x.2), ⟨p, h _ p, rfl⟩, rfl⟩

/-- Compose these proofs with `Resource.Contract.seq_frames`. -/
theorem Spec.resource_frames (s : Spec A B) : (s.resource key).Frames (fun store k => store k) :=
  fun ⟨_, _, e⟩ k hk => by rw [e]; exact commit_frame _ _ hk

end Silmaril.Semantics.CallSpec
