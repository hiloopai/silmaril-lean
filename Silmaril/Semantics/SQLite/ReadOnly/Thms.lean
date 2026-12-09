module

public import Silmaril.Semantics.SQLite.ReadOnly.Fixed

public section

namespace Silmaril.SQLite.ReadOnly

universe u v w x y
variable {F : Type u} {Q : Type v} {R : Type w} {K : Type x} {M : Type y}
variable {sql sql' a b : Relation F Q R}

theorem projectSuccess_mono {run run' : Relation F Q K} {view : K → Option R}
    (h : Included run run') :
    Included (projectSuccess run view) (projectSuccess run' view) :=
  fun _ _ _ ⟨out, seen, ok⟩ => ⟨out, h seen, ok⟩

theorem guarded_subset : Included (guarded sql a) sql := fun _ _ _ h => h.1

theorem guarded_mono (hs : Included sql sql') (hg : Included a b) :
    Included (guarded sql a) (guarded sql' b) :=
  fun _ _ _ h => ⟨hs h.1, hg h.2⟩

theorem guarded_inter :
    guarded sql (inter a b) = inter (guarded sql a) (guarded sql b) :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

theorem guarded_twice : guarded (guarded sql a) b = guarded sql (inter a b) :=
  funext fun _ => funext fun _ => funext fun _ => propext and_assoc

variable {measure : F → Q → R → K → Nat} {small large : Limits K}

theorem tighter_unlimited : Tighter small unlimited := fun _ _ h => nomatch h

theorem withLimits_unlimited : withLimits sql measure unlimited = sql :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨And.left, fun h => ⟨h, fun _ _ he => nomatch he⟩⟩

theorem within_mono (ht : Tighter small large) :
    Included (within measure small) (within measure large) := by
  intro f q r h k n hn
  obtain ⟨m, hm, le⟩ := ht k n hn
  exact Nat.le_trans (h k m hm) le

theorem withLimits_mono (hs : Included sql sql') (ht : Tighter small large) :
    Included (withLimits sql measure small) (withLimits sql' measure large) :=
  guarded_mono hs (within_mono ht)

variable {evidence : F → Check → Prop} {strong weak : Option Check}

theorem withIntegrity_none : withIntegrity sql evidence none = sql :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨And.left, fun h => ⟨h, fun c hc => by cases c <;> contradiction⟩⟩

theorem withIntegrity_mono (hs : Included sql sql') (hl : rank weak ≤ rank strong) :
    Included (withIntegrity sql evidence strong) (withIntegrity sql' evidence weak) :=
  fun _ _ _ h => ⟨hs h.1, fun c hc => h.2 c (Nat.le_trans hc hl)⟩

variable {sem : Env K M → Relation F Q R} {uses : F → Q → K → Prop} {s t : Env K M}

theorem Restricts.agree (he : Restricts s t) {k : K} (hk : ∃ m, s k = some m) :
    s k = t k :=
  let ⟨m, hm⟩ := hk
  hm.trans (he k m hm).symm

theorem withFunctions_mono (loc : LocalOn uses sem) (he : Restricts s t) :
    Included (withFunctions sem uses s) (withFunctions sem uses t) :=
  fun f q r h =>
    ⟨loc s t f q (fun k hk => he.agree (h.2 k hk)) r h.1,
      fun k hk => (he.agree (h.2 k hk)) ▸ h.2 k hk⟩

theorem restricted_mono {I : Type} {cost : F → Q → R → I → Nat} {lo hi : Limits I}
    (loc : LocalOn uses sem) (he : Restricts s t) (ht : Tighter lo hi)
    (hl : rank weak ≤ rank strong) :
    Included (restricted sem uses cost evidence s lo strong)
      (restricted sem uses cost evidence t hi weak) :=
  withIntegrity_mono (withLimits_mono (withFunctions_mono loc he) ht) hl

namespace Fixed

variable {eval : Env Signature Meaning → Relation F Q R} {audit : F → Q → Audit}
    {cost : F → Q → R → Resource → Nat}

theorem success_subset : Included (success eval audit cost evidence) (eval core) :=
  fun _ _ _ h => h.1.1.1.1

theorem denied {f : F} {q : Q} {r : R} {k : Signature} (used : Fixed.uses audit f q k)
    (missing : core k = none) : ¬ success eval audit cost evidence f q r := by
  intro h
  obtain ⟨_, hm⟩ := h.1.1.1.2 k used
  cases missing.symm.trans hm

end Fixed
end Silmaril.SQLite.ReadOnly
