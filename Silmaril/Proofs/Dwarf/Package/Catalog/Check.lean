module

public import Silmaril.Dwarf.Package.Catalog.Defs
import Silmaril.Dwarf.Package.Units.Thms
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Types.Signatures.Thms
import Silmaril.Dwarf.Types.Entries.Closure.Thms

public section
namespace Silmaril.Proofs.Dwarf.Package.Catalog

open Silmaril.Dwarf Silmaril.Dwarf.Package
open Types.Entries.Closure (Table Compiler)
variable {src : Input} {cfg : Config} {b : Bundle}

theorem rows {ks : List Key} {d : Directory} {p : Info.Profile} {rs : List UnitRow}
    (h : ks.mapM (readUnit src d p) = .ok rs) :
    rs.map UnitRow.key = ks ∧ ∀ r ∈ rs, r.Backed src d p := by
  induction ks generalizing rs with
  | nil => simp [pure, Except.pure] at h; simp [h]
  | cons k ks ih =>
    cases hr : readUnit src d p k <;> cases hs : ks.mapM (readUnit src d p) <;>
      simp [List.mapM_cons, hr, hs, bind, Except.bind, pure, Except.pure] at h
    subst rs
    obtain ⟨he, hb⟩ := readUnit_sound hr
    obtain ⟨hl, ht⟩ := ih hs
    exact ⟨by simp [he, hl], List.forall_mem_cons.mpr ⟨hb, ht⟩⟩

theorem valid (h : Package.read src cfg = .ok b) :
    b.src = src ∧ b.config = cfg ∧ b.Valid := by
  unfold Package.read at h
  cases hd : directory src <;> simp [hd, Except.mapError, bind, Except.bind] at h
  rename_i d
  cases hr : d.keys.mapM (readUnit src d cfg.profile) <;> simp [hr] at h
  rename_i rs
  cases hc : (Bundle.mk src cfg d rs).types.verifyCatalog cfg.signatureFuel <;>
    simp [hc, pure, Except.pure] at h
  subst b
  exact ⟨rfl, rfl, directory_sound hd, (rows hr).1, (rows hr).2,
    _, Types.Signatures.Context.verifyCatalog_sound hc⟩

theorem pairing {exe : Executable} {pos id : Nat} {pair : Pair}
    (ok : b.pair exe pos id = .ok pair) : pair.Backed b exe pos id := by
  unfold Bundle.pair at ok
  split at ok
  · contradiction
  rename_i us hu
  dsimp only at ok
  split at ok
  · contradiction
  rename_i sk cu hp
  split at ok
  · rename_i hm
    cases Except.ok.inj ok
    obtain ⟨hs, hc, ne⟩ := Info.splitPair_sound hp
    obtain ⟨bs, he, _, enc⟩ := Info.decode_sound hu
    obtain ⟨bs', he', payload⟩ := Info.Payload.decode_payloads hu
    cases Option.some.inj (he.symm.trans he')
    refine ⟨us, bs, hu, he, hm, enc sk hm.1, payload sk hm.1, hs, hc, ?_⟩
    have hx : sk.header.id = ⟨exe.id, .info, pos⟩ := hm.2.2.1
    have hy : cu.header.id.objectId = b.src.objectId := hm.2.2.2.2.2.1
    simpa [hx, hy] using ne
  · contradiction

theorem storage {source target : Info.Target} {expected : Nat} {origin : Types.BitOrigin}
    {key : Table → Nat → Nat} {ir : Compiler} {t : Table}
    (h : b.verifyType source expected origin key ir = .ok (target, t)) :
    source ∈ Types.Entries.Closure.catalogEntries b.info.catalog ∧
    (∃ a ref, source.die.attribute 0x49 = some a ∧ a.reference? = some ref ∧
      Types.Signatures.Linked b.types source.owner.header.id ref target) ∧
    t.Complies b.info [target] origin b.config.profile ∧ t.Agrees (key t) ir ∧
    ∃ i : Nat, t.targets[i]? = some target ∧ t.graph.Correct i (key t) ir.shapes expected := by
  unfold Bundle.verifyType at h
  split at h
  · contradiction
  rename_i hsrc
  split at h
  · contradiction
  rename_i ref href
  split at h
  · contradiction
  rename_i u hu
  split at h
  · contradiction
  rename_i g hg
  cases Except.ok.inj h
  obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp href
  obtain ⟨hs, hb, hc⟩ := Types.Entries.Closure.verify_sound hg
  exact ⟨Decidable.of_not_not hsrc, ⟨a, ref, ha, hr, Types.Signatures.Context.resolveType_sound hu⟩,
    hs, hc, hs.root hb hc (by simp)⟩

end Silmaril.Proofs.Dwarf.Package.Catalog
