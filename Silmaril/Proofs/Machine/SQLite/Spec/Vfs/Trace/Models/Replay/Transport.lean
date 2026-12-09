module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Replay.Defs
import Silmaril.Machine.SQLite.Spec.Vfs.Thms

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {N N' : Type} [DecidableEq N] [DecidableEq N']

theorem storeRel_mapName (f : N → N') (hf : Function.Injective f) {s : Store N} {s' : Store N'}
    (hc : Store.Corresponds f s s') {e : Event N} {t : Store N} (h : storeRel s e t) :
    ∃ t', storeRel s' (e.mapName f) t' ∧ Store.Corresponds f t t' := by
  obtain ⟨o, r⟩ := e
  have ht : t = (storeStep s o).2 := (congrArg Prod.snd h).symm
  have hr : (storeStep s o).1 = r := congrArg Prod.fst h
  subst ht hr
  cases o with
  | read n p off c =>
    obtain ⟨h1, h2⟩ := storeStep_read_sim f hf n p off c s s' hc
    exact ⟨_, Prod.ext h1 rfl, h2⟩
  | write n p off d =>
    obtain ⟨h1, h2⟩ := storeStep_write_sim f hf n p off d s s' hc
    exact ⟨_, Prod.ext h1 rfl, h2⟩
  | fileSize n p =>
    obtain ⟨h1, h2⟩ := storeStep_fileSize_sim f hf n p s s' hc
    exact ⟨_, Prod.ext h1 rfl, h2⟩

theorem replay_storeRel_mapName (f : N → N') (hf : Function.Injective f) {s : Store N}
    {s' : Store N'} (hc : Store.Corresponds f s s') {tr : Trace N} {t : Store N}
    (h : Replay storeRel s tr t) :
    ∃ t', Replay storeRel s' (Trace.mapName f tr) t' ∧ Store.Corresponds f t t' := by
  induction tr generalizing s s' with
  | nil => exact ⟨s', rfl, h ▸ hc⟩
  | cons e es ih =>
    obtain ⟨m, hm, hr⟩ := h
    obtain ⟨m', hm', hc'⟩ := storeRel_mapName f hf hc hm
    obtain ⟨t', ht', hct⟩ := ih hc' hr
    exact ⟨t', ⟨m', hm', ht'⟩, hct⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
