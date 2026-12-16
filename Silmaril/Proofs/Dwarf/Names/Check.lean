module

public import Silmaril.Dwarf.Names.Links.Defs
import Silmaril.Proofs.Dwarf.Names.Links
import Silmaril.Dwarf.Info.Traversal.Thms
import Silmaril.Dwarf.Names.Index.Thms
import Silmaril.Dwarf.Info.Thms

/-! # Checking indexed ancestry and all claims in a contribution -/

public section
namespace Silmaril.Proofs.Dwarf.Names.Links
open Silmaril.Dwarf Silmaril.Dwarf.Names.Index Silmaril.Dwarf.Names.Links

variable {u : Info.DebugUnit} {indexed : List Nat} {dest obj fuel : Nat}
  {d : Info.Die} {c : Context} {t : Info.Target} {tab : Table}

theorem nearest (h : walk u indexed dest d fuel = .ok ()) : Nearest u indexed dest d := by
  induction fuel generalizing d with
  | zero => cases h
  | succ k ih =>
    unfold walk at h
    split at h
    next n hn =>
      dsimp only at h
      split at h
      next lt =>
        split at h
        next eq => subst n; exact .hit hn lt
        next =>
          split at h
          next => cases h
          next skip =>
            change (Info.select "ancestor" u.entries (·.pos == n) >>= _) = _ at h
            obtain ⟨p, hp, rest⟩ := step h
            have sel := (Info.select_iff ..).mp hp
            have eq : p.pos = n := of_decide_eq_true (Info.selected_mem sel).2
            subst n
            exact .via hn lt skip sel (ih rest)
      next => cases h
    next => cases h

theorem decreasing (h : Nearest u indexed dest d) : dest < d.pos := by
  induction h with
  | hit _ lt => exact lt
  | via _ lt _ _ _ ih => exact Nat.lt_trans ih lt

theorem parent {cat : Info.Catalog} {es : List Entry} {pos : Nat}
    (h : checkParent cat obj es t pos = .ok ()) : ParentMatches cat obj es t pos := by
  unfold checkParent at h
  obtain ⟨p, hp, rest⟩ := step h
  obtain ⟨dst, hd, h⟩ := step rest
  split at h
  next eq => exact ⟨p, dst, (Info.select_iff ..).mp hp, target_iff.mp hd, eq, nearest h⟩
  next => cases h

theorem each {α : Type} {xs : List α} {f : α → Result Unit}
    (h : audit f xs = .ok ()) : ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨_, ha, hr⟩ := step h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih hr x hx

theorem entry {bs : Option (List UInt8)} {x : Entry}
    (h : checkEntry c obj tab bs x fuel = .ok t) : Describes c obj tab bs x t := by
  unfold checkEntry at h
  obtain ⟨v, hv, h⟩ := step h
  split at h
  next tag =>
    obtain ⟨_, hn, h⟩ := step h
    obtain ⟨_, hp, h⟩ := step h
    obtain ⟨_, hh, h⟩ := step h
    cases Except.ok.inj h
    exact ⟨target_iff.mp hv, tag, fun b hb => name (each hn b hb),
      fun p he => parent (each hp p he), fun n he => hash (each hh n he)⟩
  next => cases h

theorem units (h : checkUnits c = .ok ()) : SoundUnits c := by
  unfold checkUnits at h
  split at h
  next hs => exact ⟨hs.1, fun u hu => Info.check_iff.mp (hs.2 u hu)⟩
  next => cases h

theorem checked (h : check c obj tab fuel = .ok ()) : Linked c obj tab := by
  unfold check at h
  obtain ⟨_, hu, h⟩ := step h
  split at h
  next hv =>
    refine ⟨units hu, hv.1, hv.2, ?_⟩
    intro row hr
    obtain ⟨v, he, _⟩ := step (each h row hr)
    exact ⟨v, entry he⟩
  next => cases h

theorem publicSet {k : PublicKind} {s : PublicSet}
    (h : checkPublic c obj k s fuel = .ok ()) : PublicLinked c obj k s := by
  unfold checkPublic at h
  obtain ⟨_, hu, h⟩ := step h
  obtain ⟨v, hv, h⟩ := step h
  split at h
  next he =>
    refine ⟨units hu, ⟨v, owner_iff.mp hv, he⟩, ?_⟩
    intro x hx
    obtain ⟨a, ha, hn⟩ := step (each h x hx)
    split at hn
    next ok => exact ⟨a, target_iff.mp ha, ok.1, ok.2, name hn⟩
    next => cases hn
  next => cases h

theorem found {bs : List UInt8} {x : Entry} (ok : Linked c obj tab) (h : x ∈ tab.lookup bs) :
    ∃ t, Describes c obj tab (some bs) x t := by
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨hm, he⟩ := List.mem_filter.mp hg
  have eq : g.name = bs := beq_iff_eq.mp he
  apply ok.2.2.2 (some bs, x)
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hm, List.mem_map.mpr ⟨x, hx, by rw [eq]⟩⟩)

theorem object {p : Info.Profile} {e : Wire.Endian} {sections : Info.Sections}
    (h : localObject p e obj sections = .ok c) :
    ∃ i, Info.Traversal.Complete p e sections obj .info i ∧ c.info.catalog.units = i.units ∧
      c.info.endian = e ∧ c.info.sections obj = sections := by
  obtain ⟨i, hi, hc⟩ := step h
  cases Except.ok.inj hc
  exact ⟨i, Info.Traversal.decode_complete hi, rfl, rfl, rfl⟩

theorem read {src rest : Wire.Cursor} {profile : Profile}
    (h : readChecked c obj src profile fuel = .ok (tab, rest)) :
    Linked c obj tab ∧ ∃ str, c.info.sections obj .str = some str ∧
      Encodes c.info.endian str profile src tab rest := by
  unfold readChecked at h
  split at h
  next => cases h
  next str hs =>
    split at h
    next => cases h
    next tab' rest' hr =>
      split at h
      next => cases h
      next hc =>
        cases Except.ok.inj h
        exact ⟨checked hc, str, hs, (read_iff ..).mp hr⟩

end Silmaril.Proofs.Dwarf.Names.Links
