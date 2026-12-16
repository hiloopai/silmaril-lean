module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Step
public import Silmaril.Proofs.SSA.RAHistoryCompression.Fault

public section

namespace SSA.RAF.Proofs

variable {I A : Type} {J K : Archive A} {T S T' S' : Table I A}
  {i : I} {U V : RA.View A}

theorem lookup_left (k : Tables J T S) (hs : S.val i = some V) :
    ∃ U, T.val i = some U ∧ Views J U V := by
  cases he : T.val i with
  | none => cases hs.symm.trans ((k.absent i).mp he)
  | some U => exact ⟨U, rfl, k.present he hs⟩

theorem lookup_right (k : Tables J T S) (ht : T.val i = some U) :
    ∃ V, S.val i = some V ∧ Views J U V := by
  cases he : S.val i with
  | none => cases ht.symm.trans ((k.absent i).mpr he)
  | some V => exact ⟨V, rfl, k.present ht he⟩

variable [DecidableEq I]

theorem initial_tables (i : I) :
    Tables (fun (_ : A) => .empty) (FMap.single i .zero) (FMap.single i .zero) := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro j U V hu hv
  by_cases he : j = i
  · subst j
    simp only [FMap.val_single_self, Option.some.injEq] at hu hv
    subst U; subst V
    exact ⟨fun _ h => (h rfl).elim, fun _ _ => rfl⟩
  · rw [FMap.val_single_of_ne he] at hu
    cases hu

theorem tables_insert (k : Tables J T S) (g : Extends J K) (hv : Views K U V) (i : I) :
    Tables K (T.insert i U) (S.insert i V) := by
  constructor
  · intro j
    by_cases he : j = i
    · subst j; simp
    · rw [FMap.val_insert_of_ne _ he, FMap.val_insert_of_ne _ he]; exact k.absent j
  · intro j W Z hw hz
    by_cases he : j = i
    · subst j
      simp only [FMap.val_insert_self, Option.some.injEq] at hw hz
      rwa [← hw, ← hz]
    · rw [FMap.val_insert_of_ne _ he] at hw hz
      exact views_mono g (k.present hw hz)

variable [DecidableEq A] [Infinite A] {D E : Finset A} {m n : RAV.Mem A}
  {es : List (Label I A)}

theorem expand_trace (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E)
    (run : Trace CompactStep m S es n S') :
    ∃ K T', Trace FullStep J T es K T' ∧ Extends J K ∧ Related E K n ∧ Tables K T' S' := by
  induction run generalizing D J T with
  | nil =>
    cases ok
    exact ⟨_, _, .nil, extends_refl _, h, k⟩
  | act hs step _ ih =>
    cases ok with
    | act allowed rest =>
      obtain ⟨_, ht, huv⟩ := lookup_left k hs
      obtain ⟨_, _, move, g, rel, hwz⟩ := expand h huv allowed step
      obtain ⟨_, _, tail, g', rel', hk⟩ := ih rel (tables_insert k g hwz _) rest
      exact ⟨_, _, .act ht move tail, extends_trans g g', rel', hk⟩
  | fork hs hf _ ih =>
    cases ok with
    | fork rest =>
      obtain ⟨_, ht, huv⟩ := lookup_left k hs
      obtain ⟨_, _, tail, g, rel, hk⟩ := ih h (tables_insert k (extends_refl _) huv _) rest
      exact ⟨_, _, .fork ht ((k.absent _).mpr hf) tail, g, rel, hk⟩

theorem compress_trace (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E)
    (run : Trace FullStep J T es K T') :
    ∃ n S', Trace CompactStep m S es n S' ∧ Extends J K ∧ Related E K n ∧ Tables K T' S' := by
  induction run generalizing D m S with
  | nil =>
    cases ok
    exact ⟨_, _, .nil, extends_refl _, h, k⟩
  | act ht step _ ih =>
    cases ok with
    | act allowed rest =>
      obtain ⟨_, hs, huv⟩ := lookup_right k ht
      obtain ⟨_, _, move, g, rel, hwz⟩ := compress h huv allowed step
      obtain ⟨_, _, tail, g', rel', hk⟩ := ih rel (tables_insert k g hwz _) rest
      exact ⟨_, _, .act hs move tail, extends_trans g g', rel', hk⟩
  | fork ht hf _ ih =>
    cases ok with
    | fork rest =>
      obtain ⟨_, hs, huv⟩ := lookup_right k ht
      obtain ⟨_, _, tail, g, rel, hk⟩ := ih h (tables_insert k (extends_refl _) huv _) rest
      exact ⟨_, _, .fork hs ((k.absent _).mp hf) tail, g, rel, hk⟩

theorem trace_iff (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E) :
    (∃ n S', Trace CompactStep m S es n S') ↔ (∃ K T', Trace FullStep J T es K T') := by
  constructor
  · rintro ⟨_, _, run⟩
    obtain ⟨K, T', run', _⟩ := expand_trace h k ok run
    exact ⟨K, T', run'⟩
  · rintro ⟨_, _, run⟩
    obtain ⟨n, S', run', _⟩ := compress_trace h k ok run
    exact ⟨n, S', run'⟩

theorem reachesFault_iff (h : Related D J m) (k : Tables J T S) (ok : FreshTrace D es E)
    (i : I) (e : Event A) :
    ReachesFault CompactStep CompactFault m S es i e ↔ ReachesFault FullStep FullFault J T es i e := by
  constructor
  · rintro ⟨_, _, _, run, hs, fault⟩
    obtain ⟨_, _, run', _, h', k'⟩ := expand_trace h k ok run
    obtain ⟨_, ht, huv⟩ := lookup_left k' hs
    exact ⟨_, _, _, run', ht, (fault_iff h' huv e).mp fault⟩
  · rintro ⟨_, _, _, run, ht, fault⟩
    obtain ⟨_, _, run', _, h', k'⟩ := compress_trace h k ok run
    obtain ⟨_, hs, huv⟩ := lookup_right k' ht
    exact ⟨_, _, _, run', hs, (fault_iff h' huv e).mpr fault⟩

end SSA.RAF.Proofs
