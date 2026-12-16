module

public import Silmaril.Dwarf.Types.Signatures.Defs
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Types.Signatures.Links
import Silmaril.Proofs.Dwarf.Types.Signatures.Stream
import Silmaril.Proofs.Dwarf.Types.Signatures.Digest

public section
namespace Silmaril.Proofs.Dwarf.Types.Signatures

open Silmaril.Dwarf Silmaril.Dwarf.Types.Signatures

variable {c : Context} {u : Info.DebugUnit} {t : Info.Target} {fuel : Nat}

theorem unit (h : c.verifyUnit u fuel = .ok t) : Primary c u t := by
  unfold Context.verifyUnit at h
  split at h
  next sig off hu =>
    obtain ⟨d, hd, h⟩ := extract h
    split at h
    next hp =>
      obtain ⟨actual, hc, h⟩ := extract h
      split at h
      next heq =>
        cases Except.ok.inj h
        obtain ⟨bs, hf, hs⟩ := extract hc
        have hs' : MD5.signature c.info.endian bs = sig := (Except.ok.inj hs).trans heq
        exact ⟨sig, off, bs, hu, Info.resolve_iff.mp hd, hp.1, hp.2, emitted hf,
          hs' ▸ signature_bytes c.info.endian bs⟩
      next => cases h
    next => cases h
  next => cases h

theorem units {us : List Info.DebugUnit} {ts : List Info.Target}
    (h : us.mapM (fun u => c.verifyUnit u fuel) = .ok ts) : Primaries c us ts := by
  induction us generalizing ts with
  | nil => cases Except.ok.inj h; exact .nil
  | cons u us ih =>
    rw [List.mapM_cons] at h
    obtain ⟨t, ht, rest⟩ := extract h
    obtain ⟨tail, hs, he⟩ := extract rest
    cases Except.ok.inj he
    exact .cons (unit ht) (ih hs)

theorem catalog {ts : List Info.Target} (h : c.verifyCatalog fuel = .ok ts) : Checked c ts := by
  unfold Context.verifyCatalog at h
  split at h
  next check =>
    obtain ⟨_, links, hs⟩ := extract h
    exact ⟨fun u hu => Info.check_iff.mp (check u hu), Info.checkLinks_sound links, units hs⟩
  next => cases h

theorem primaryOfMem {us : List Info.DebugUnit} {ts : List Info.Target}
    (ok : Primaries c us ts) (ht : t ∈ ts) : Primary c t.owner t := by
  induction ok with
  | nil => simp at ht
  | cons first rest ih =>
    rcases List.mem_cons.mp ht with he | ht
    · subst t
      have save := first
      obtain ⟨_, _, _, _, _, owner, _⟩ := first
      rwa [owner]
    · exact ih ht

theorem verified {src : Info.UnitId} {ref : Info.Reference}
    (h : c.verifyLink src ref fuel = .ok t) :
    Linked c src ref t ∧ Primary c t.owner t ∧ ∃ ts, Checked c ts ∧ t ∈ ts := by
  unfold Context.verifyLink at h
  obtain ⟨ts, hs, h⟩ := extract h
  obtain ⟨d, hd, h⟩ := extract h
  split at h
  next ht =>
    cases Except.ok.inj h
    have ok := catalog hs
    exact ⟨resolved hd, primaryOfMem ok.2.2 ht, ts, ok, ht⟩
  next => cases h

theorem unitComplete (h : Primary c u t) : ∃ k, ∀ n ≥ k, c.verifyUnit u n = .ok t := by
  obtain ⟨sig, off, bytes, hk, hr, ho, hp, hd, upper, enc⟩ := h
  obtain ⟨k, enoughFuel⟩ := enough hd (by simp)
  have eq : MD5.signature c.info.endian bytes = sig := by
    rw [MD5.signature, ← enc]
    exact Wire.decode_encode _ 8 sig upper
  refine ⟨k, fun n hn => ?_⟩
  have flat : c.flatten t n = .ok bytes := enoughFuel n hn
  simp [Context.verifyUnit, hk, Info.resolve_iff.mpr hr, ho, hp,
    Context.compute, flat, bind, Except.bind, pure, Except.pure, eq]

theorem declarationBytes {src : Info.UnitId} {ref : Info.Reference}
    {decl : Info.Target} {a : Info.Attribute}
    (hd : Info.Resolved c.info.catalog src ref decl)
    (ha : decl.die.attribute 0x69 = some a)
    (h : c.verifyLink src ref fuel = .ok t) :
    ∃ sig bs, a.reference? = some (.signature sig) ∧
      Info.Resolved c.info.catalog decl.owner.header.id (.signature sig) t ∧
      Compatible c decl t ∧ NamesMatch c decl t ∧
      Derives c [t] [.entry t true] bs ∧
      Wire.encode c.info.endian 8 sig = (MD5.digest bs).drop 8 := by
  obtain ⟨hl, hp, _⟩ := verified h
  have uniq {d} (he : Info.Resolved c.info.catalog src ref d) : d = decl :=
    Except.ok.inj ((Info.resolve_iff.mpr he).symm.trans (Info.resolve_iff.mpr hd))
  cases hl with
  | direct hr no => rw [uniq hr, ha] at no; cases no
  | @declaration d attr sig _ hr has form dest hc hn =>
    have := uniq hr
    subst d
    have := Option.some.inj (has.symm.trans ha)
    subst attr
    obtain ⟨_, _, off, header, _⟩ := Info.signature_sound dest
    obtain ⟨s, _, bs, hk, _, _, _, stream, _, bytes⟩ := hp
    have : sig = s := congrArg Prod.fst (Option.some.inj (header.symm.trans hk))
    subst s
    exact ⟨sig, bs, form, dest, hc, hn, stream, bytes⟩

end Silmaril.Proofs.Dwarf.Types.Signatures
