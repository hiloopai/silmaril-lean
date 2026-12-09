module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Compose

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {N : Type} [DecidableEq N]

theorem ofTotal_set (t : TotalStore N) (n : N) (p : String) (b : Silmaril.Machine.SqliteVfs.Bytes) :
    Store.ofTotal (t.set n p b) = (Store.ofTotal t).set n p (some b) := by
  funext n' p'
  simp only [Store.ofTotal, TotalStore.set, Store.set]
  split <;> rfl

theorem storeStep_ofTotal (t : TotalStore N) (o : Op N) :
    storeStep (Store.ofTotal t) o = ((totalStep t o).1, Store.ofTotal (totalStep t o).2) := by
  cases o <;> simp [storeStep, totalStep, Store.ofTotal, ofTotal_set]

theorem replay_ofTotal (t : TotalStore N) (tr : Trace N) (s' : Store N) :
    Replay storeRel (Store.ofTotal t) tr s' ↔
      ∃ t', Replay totalRel t tr t' ∧ s' = Store.ofTotal t' :=
  replay_map Store.ofTotal (ofFun_map totalStep storeStep Store.ofTotal storeStep_ofTotal) t tr s'

theorem storeStep_present (s : Store N) (o : Op N) {n : N} {p : String}
    (h : s n p ≠ none) : (storeStep s o).2 n p ≠ none := by
  cases o <;> simp only [storeStep] <;> split <;> try exact h
  simp only [Store.set]
  split
  · simp
  · exact h

theorem storeStep_presentAgree {s : Store N} {t : TotalStore N} (h : PresentAgree s t)
    (o : Op N) (ho : s o.vfsName o.path ≠ none) :
    (storeStep s o).1 = (totalStep t o).1 ∧ PresentAgree (storeStep s o).2 (totalStep t o).2 := by
  cases o with
  | read n p off c =>
    simp only [Op.vfsName, Op.path] at ho
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ho
    simp only [storeStep, totalStep, hb, h n p b hb]
    exact ⟨rfl, h⟩
  | fileSize n p =>
    simp only [Op.vfsName, Op.path] at ho
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ho
    simp only [storeStep, totalStep, hb, h n p b hb]
    exact ⟨rfl, h⟩
  | write n p off d =>
    simp only [Op.vfsName, Op.path] at ho
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ho
    simp only [storeStep, totalStep, hb, h n p b hb]
    refine ⟨rfl, ?_⟩
    intro n' p' b' hb'
    simp only [Store.set, TotalStore.set] at hb' ⊢
    split
    · rename_i hnp
      simp only [hnp, and_self, ↓reduceIte, Option.some.injEq] at hb'
      exact hb'
    · rename_i hnp
      simp only [hnp, ↓reduceIte] at hb'
      exact h n' p' b' hb'

theorem replay_presentAgree {s : Store N} {t : TotalStore N} (h : PresentAgree s t)
    {tr : Trace N} (hp : ∀ e ∈ tr, s e.op.vfsName e.op.path ≠ none) {s' : Store N}
    (hr : Replay storeRel s tr s') : ∃ t', Replay totalRel t tr t' ∧ PresentAgree s' t' := by
  induction tr generalizing s t with
  | nil => exact ⟨t, rfl, hr ▸ h⟩
  | cons e es ih =>
    obtain ⟨m, hm, hr⟩ := hr
    have he := hp e (List.mem_cons_self ..)
    obtain ⟨hresp, hagree⟩ := storeStep_presentAgree h e.op he
    have hmeq : m = (storeStep s e.op).2 := (congrArg Prod.snd hm).symm
    have hresp' : (totalStep t e.op).1 = e.response := hresp ▸ congrArg Prod.fst hm
    subst hmeq
    obtain ⟨t', ht', ha'⟩ := ih hagree
      (fun e' he' => storeStep_present s e.op (hp e' (List.mem_cons_of_mem _ he'))) hr
    exact ⟨t', ⟨(totalStep t e.op).2, Prod.ext hresp' rfl, ht'⟩, ha'⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
