module

public import Silmaril.Computability.CollatzTM.Sequential.Defs
import Silmaril.Computability.CollatzTM.Thms

namespace Silmaril.Computability.CollatzTM.Sequential.Proofs

open BusyBeaver Turing

@[expose] public section

abbrev Cfg := Config State Cell

/-- A finite successful segment paired with its exact number of exits from `beep`. -/
structure Segment (c : Cfg) (steps count : Nat) (d : Cfg) : Prop where
  run : machine.runFrom steps c = some d
  beeps : beepCountFrom c steps = count

end

public theorem count_add {c d : Cfg} {i : Nat} (h : machine.runFrom i c = some d) (j : Nat) :
    beepCountFrom c (i + j) = beepCountFrom c i + beepCountFrom d j := by
  induction i generalizing c with
  | zero =>
    have hd : c = d := Option.some.inj h
    subst c
    simp [beepCountFrom]
  | succ i ih =>
    rw [machine.runFrom_succ] at h
    cases hs : machine.step c with
    | none => simp [hs] at h
    | some next =>
      simp only [hs, Option.bind_some] at h
      rw [show i + 1 + j = (i + j) + 1 by omega]
      simp only [beepCountFrom, hs, Option.map_some, Option.getD_some, ih h, Nat.add_assoc]

public theorem Segment.trans {a b c : Cfg} {i j p q : Nat}
    (h : Segment a i p b) (g : Segment b j q c) : Segment a (i + j) (p + q) c := by
  exact ⟨by rw [machine.runFrom_add, h.run]; exact g.run,
    by rw [count_add h.run, h.beeps, g.beeps]⟩

private theorem Segment.refl (c : Cfg) : Segment c 0 0 c := ⟨rfl, rfl⟩

private theorem Segment.quiet {a b c : Cfg} {i j : Nat}
    (h : Segment a i 0 b) (g : Segment b j 0 c) : Segment a (i + j) 0 c := h.trans g

private def advance (c : Cfg) (w : Cell) (move : Dir) (q : State) : Cfg :=
  ⟨q, match move with | .left => c.head - 1 | .right => c.head + 1, (c.tape.write w).move move⟩

private theorem one {c : Cfg} {w : Cell} {move : Dir} {q : State}
    (h : machine.transition c.state c.tape.head = some ⟨w, move, q⟩) :
    Segment c 1 (decide (c.state = .beep)).toNat (advance c w move q) := by
  have hs : machine.step c = some (advance c w move q) := by
    rw [Machine.step, h]
    rfl
  exact ⟨by rw [machine.runFrom_succ, hs]; rfl,
    by simp only [beepCountFrom, BeepingMachine.beepAtFrom, beeping, hs, Option.map_some,
      Option.getD_some, Nat.add_zero]; rfl⟩

private theorem quietOne {c : Cfg} {w : Cell} {move : Dir} {q : State}
    (h : machine.transition c.state c.tape.head = some ⟨w, move, q⟩)
    (hq : c.state ≠ .beep) : Segment c 1 0 (advance c w move q) := by
  simpa only [decide_eq_false hq, Bool.toNat_false] using one h

private def readCell (c : Cfg) (p : Int) : Cell := c.tape.nth (p - c.head)

private theorem readHead (c : Cfg) : readCell c c.head = c.tape.head := by simp [readCell]

private theorem readAdvance (c : Cfg) (w : Cell) (move : Dir) (q : State) (p : Int) :
    readCell (advance c w move q) p = if p = c.head then w else readCell c p := by
  cases move with
  | left =>
    simp only [readCell, advance, Tape.move_left_nth]
    rw [show p - (c.head - 1) - 1 = p - c.head by omega, Tape.write_nth]
    simp only [Int.sub_eq_zero]
  | right =>
    simp only [readCell, advance, Tape.move_right_nth]
    rw [show p - (c.head + 1) + 1 = p - c.head by omega, Tape.write_nth]
    simp only [Int.sub_eq_zero]

private def savedAt (n : Nat) (p : Int) : Saved :=
  if p = 0 then .anchor else if 0 < p ∧ p ≤ n then .mark else .empty

private def scratchAt (n : Nat) (p : Int) : Symbol :=
  if p = 0 then .boundary else if 0 < p ∧ p ≤ n then .mark else .blank

private def Track {α : Type} (get : Cell → α) (f : Int → α) (c : Cfg) : Prop :=
  ∀ p, get (readCell c p) = f p

private abbrev SavedTrack (n : Nat) (c : Cfg) := Track Prod.fst (savedAt n) c
private abbrev ScratchTrack (f : Int → Symbol) (c : Cfg) := Track Prod.snd f c
private abbrev NoScratch (c : Cfg) := ScratchTrack (fun _ => .blank) c

private theorem Track.atHead {α : Type} {get : Cell → α} {f : Int → α} {c : Cfg}
    (h : Track get f c) : get c.tape.head = f c.head := by
  simpa only [readHead] using h c.head

private theorem Track.write {α : Type} {get : Cell → α} {f f' : Int → α}
    {c : Cfg} {w : Cell} {move : Dir} {q : State}
    (h : Track get f c) (hw : get w = f' c.head) (hf : ∀ p ≠ c.head, f p = f' p) :
    Track get f' (advance c w move q) := by
  intro p
  rw [readAdvance]
  by_cases hp : p = c.head
  · rw [ite_eq_left hp, hp]
    exact hw
  · rw [ite_eq_right hp, h, hf p hp]

private theorem Track.keep {α : Type} {get : Cell → α} {f : Int → α}
    {c : Cfg} {w : Cell} {move : Dir} {q : State}
    (h : Track get f c) (hw : get w = get c.tape.head) : Track get f (advance c w move q) :=
  h.write (hw.trans h.atHead) (fun _ _ => rfl)

private theorem Track.head_eq {c : Cfg} {f : Int → Saved} {g : Int → Symbol}
    (hs : Track Prod.fst f c) (ht : ScratchTrack g c) : c.tape.head = (f c.head, g c.head) :=
  Prod.ext hs.atHead ht.atHead

private theorem saved_anchor {n : Nat} {p : Int} : savedAt n p = .anchor ↔ p = 0 := by
  unfold savedAt
  split <;> simp_all
  split <;> simp_all

private theorem saved_mark {n k : Nat} (hk : 0 < k) (hle : k ≤ n) : savedAt n k = .mark := by
  rw [savedAt, ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem saved_end (n : Nat) : savedAt n (n + 1) = .empty := by
  rw [savedAt, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem scratch_end {n k : Nat} (hk : n < k) : scratchAt n k = .blank := by
  rw [scratchAt, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem scratch_mark {n k : Nat} (hk : 0 < k) (hle : k ≤ n) : scratchAt n k = .mark := by
  rw [scratchAt, ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem saved_extend (n : Nat) (p : Int) (hp : p ≠ (n : Int) + 1) :
    savedAt n p = savedAt (n + 1) p := by
  have h : p ≤ (n : Int) ↔ p ≤ ((n + 1 : Nat) : Int) := by omega
  simp only [savedAt, h]

private theorem scratch_extend (n : Nat) (p : Int) (hp : p ≠ (n : Int) + 1) :
    scratchAt n p = scratchAt (n + 1) p := by
  have h : p ≤ (n : Int) ↔ p ≤ ((n + 1 : Nat) : Int) := by omega
  simp only [scratchAt, h]

/-- The controller is at the anchor with the saved input and empty scratch. -/
public def Ready (n : Nat) (c : Cfg) : Prop :=
  c.state = .load ∧ c.head = 0 ∧ SavedTrack n c ∧ NoScratch c

private theorem blankCell (p : Int) : readCell (Machine.initial : Cfg) p = default := by
  cases p with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

public theorem boot_ready : ∃ c, Segment Machine.initial 2 0 c ∧ Ready 1 c := by
  let first := advance Machine.initial (.anchor, .blank) .right .seed
  let next := advance first (.mark, .blank) .left .load
  have hfirst : Segment Machine.initial 1 0 first := one rfl
  have hnext : Segment first 1 0 next := one rfl
  refine ⟨next, hfirst.quiet hnext, rfl, rfl, ?_, ?_⟩
  · intro p
    simp only [next, first, readAdvance]
    have h0 : (Machine.initial : Cfg).head = 0 := rfl
    have h1 : first.head = 1 := rfl
    rw [h1, h0]
    by_cases hp : p = 1
    · subst p; rfl
    · by_cases hz : p = 0
      · subst p; rfl
      · rw [ite_eq_right hp, ite_eq_right hz, blankCell, savedAt, ite_eq_right hz,
          ite_eq_right (by omega)]
        rfl
  · intro p
    rw [show next = advance first (.mark, .blank) .left .load from rfl, readAdvance]
    split
    · rfl
    · rw [show first = advance Machine.initial (.anchor, .blank) .right .seed from rfl,
        readAdvance]
      split
      · rfl
      · rw [blankCell]; rfl

private theorem copyLoop (n k : Nat) (hk : k ≤ n) (c : Cfg) (hq : c.state = .copy)
    (hx : c.head = (k : Int) + 1) (hs : SavedTrack n c) (ht : ScratchTrack (scratchAt k) c) :
    ∃ steps d, Segment c steps 0 d ∧ d.state = .copyBack ∧ d.head = n ∧
      SavedTrack n d ∧ ScratchTrack (scratchAt n) d := by
  by_cases he : k = n
  · subst k
    have hh : c.tape.head = (.empty, .blank) := by
      rw [hs.head_eq ht, hx, saved_end]
      simpa only [Int.natCast_succ] using congrArg (fun s => (Saved.empty, s))
        (scratch_end (n := n) (k := n + 1) (by omega))
    let d := advance c (.empty, .blank) .left .copyBack
    refine ⟨1, d, quietOne (by rw [hq, hh]; rfl) (by simp [hq]), rfl, ?_, ?_, ?_⟩
    · change c.head - 1 = _; omega
    · exact hs.keep (by rw [hh])
    · exact ht.keep (congrArg Prod.snd hh.symm)
  · have hh : c.tape.head = (.mark, .blank) := by
      rw [hs.head_eq ht, hx, ← Int.natCast_succ, saved_mark (by omega) (by omega),
        scratch_end (by omega)]
    let next := advance c (.mark, .mark) .right .copy
    have hnext : Segment c 1 0 next := quietOne (by rw [hq, hh]; rfl) (by simp [hq])
    have hx' : next.head = ((k + 1 : Nat) : Int) + 1 := by
      change c.head + 1 = _; omega
    have hs' : SavedTrack n next := hs.keep (by rw [hh])
    have ht' : ScratchTrack (scratchAt (k + 1)) next := by
      apply ht.write
      · rw [hx, ← Int.natCast_succ, scratch_mark (by omega) (by omega)]
      · intro p hp
        exact scratch_extend k p (by rwa [hx] at hp)
    obtain ⟨steps, d, hd, hr⟩ := copyLoop n (k + 1) (by omega) next rfl hx' hs' ht'
    exact ⟨1 + steps, d, hnext.quiet hd, hr⟩
termination_by n - k

-- Both return scans cross the same saved marks while preserving both tracks.
private theorem backToAnchor (q : State) (hquiet : q ≠ .beep)
    (hmove : ∀ s, machine.transition q (.mark, s) = some ⟨(.mark, s), .left, q⟩)
    (n k : Nat) (hk : k ≤ n) (f : Int → Symbol) (c : Cfg) (hq : c.state = q)
    (hx : c.head = k) (hs : SavedTrack n c) (ht : ScratchTrack f c) :
    ∃ d, Segment c k 0 d ∧ d.state = q ∧ d.head = 0 ∧ SavedTrack n d ∧ ScratchTrack f d := by
  induction k generalizing c with
  | zero => exact ⟨c, Segment.refl c, hq, hx, hs, ht⟩
  | succ k ih =>
    have hh : c.tape.head = (.mark, c.tape.head.2) := by
      refine Prod.ext ?_ rfl
      rw [hs.atHead, hx, saved_mark (by omega) hk]
    let next := advance c c.tape.head .left q
    have hnext : Segment c 1 0 next := by
      apply quietOne _ (hq ▸ hquiet)
      rw [hq, hh]
      exact hmove _
    have hx' : next.head = (k : Int) := by change c.head - 1 = _; omega
    obtain ⟨d, hd, hr⟩ := ih (by omega) next rfl hx' (hs.keep rfl) (ht.keep rfl)
    exact ⟨d, by simpa only [Nat.add_comm] using hnext.quiet hd, hr⟩

private def scratchProjection : PointedMap Cell Symbol := ⟨Prod.snd, rfl⟩

private theorem scratch_nth (t : Tape Cell) (i : Int) :
    (t.map scratchProjection).nth i = (t.nth i).2 := by
  cases i with
  | ofNat n => cases n <;> simp only [Tape.nth, Tape.map, ListBlank.nth_map] <;> rfl
  | negSucc n => simp only [Tape.nth, Tape.map, ListBlank.nth_map]; rfl

private theorem tape_ext {a b : Tape Symbol} (h : ∀ i, a.nth i = b.nth i) : a = b := by
  have hh : a.head = b.head := h 0
  have hl : a.left = b.left := ListBlank.ext (fun i => h (.negSucc i))
  have hr : a.right = b.right := ListBlank.ext (fun i => h (.ofNat (i + 1)))
  cases a; cases b
  congr

private theorem unary_nth (x : Int) (n : Nat) (p : Int) :
    (inputAt x n).tape.nth p = scratchAt n p := by
  cases p with
  | negSucc p =>
    change (ListBlank.mk ([] : List Symbol)).nth p = _
    rw [ListBlank.nth_mk, List.getI_eq_default _ (by simp), scratchAt,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  | ofNat p =>
    cases p with
    | zero => rfl
    | succ i =>
      change (ListBlank.mk (List.replicate n Symbol.mark)).nth i = _
      rw [ListBlank.nth_mk]
      by_cases hi : i < n
      · rw [List.getI_eq_getElem _ (by simpa), List.getElem_replicate]
        exact (scratch_mark (k := i + 1) (by omega) (by omega)).symm
      · rw [List.getI_eq_default _ (by simpa using Nat.le_of_not_gt hi)]
        exact (scratch_end (k := i + 1) (by omega)).symm

private def SideOK (x : Int) (side : Dir) : Prop :=
  match side with
  | .left => x ≤ 0
  | .right => 0 ≤ x

private theorem side_advance {n : Nat} {c : Cfg} {side move : Dir} {w : Cell} {q : State}
    (hs : SavedTrack n c) (hside : SideOK c.head side) :
    SideOK (advance c w move q).head (depart side c.tape.head.1 move) := by
  by_cases hx : c.head = 0
  · have ha : c.tape.head.1 = .anchor := hs.atHead.trans (saved_anchor.mpr hx)
    cases move <;> simp only [depart, ite_eq_left ha, SideOK, advance] <;> omega
  · have ha : c.tape.head.1 ≠ .anchor := fun he => hx (saved_anchor.mp (hs.atHead.symm.trans he))
    cases move <;> cases side <;>
      simp only [depart, ite_eq_right ha, SideOK, advance] at * <;> omega

private def Linked (n : Nat) (c : Cfg) (b : Config CollatzTM.State Symbol) : Prop :=
  ∃ side, c.state = .orbit b.state side ∧ c.head = b.head ∧
    c.tape.map scratchProjection = b.tape ∧ SavedTrack n c ∧ SideOK c.head side

private theorem loadCopy (n : Nat) (hn : 0 < n) (c : Cfg) (hc : Ready n c) :
    ∃ steps d, Segment c steps 0 d ∧ Linked n d (inputAt 0 n) := by
  obtain ⟨hq, hx, hs, ht⟩ := hc
  have hh : c.tape.head = (.anchor, .blank) := by rw [hs.head_eq ht, hx]; rfl
  let copy := advance c (.anchor, .boundary) .right .copy
  have hcopy : Segment c 1 0 copy := quietOne (by rw [hq, hh]; rfl) (by simp [hq])
  have hst : ScratchTrack (scratchAt 0) copy := by
    apply ht.write
    · rw [hx]; rfl
    · intro p hp
      rw [hx] at hp
      rw [scratchAt, ite_eq_right hp, ite_eq_right (by omega)]
  obtain ⟨t, back, hback, hbq, hbx, hbs, hbt⟩ :=
    copyLoop n 0 (Nat.zero_le n) copy rfl (by change c.head + 1 = _; omega)
      (hs.keep (by rw [hh])) hst
  obtain ⟨anchor, hanchor, haq, hax, has, hat⟩ :=
    backToAnchor .copyBack (by decide) (fun _ => rfl) n n (Nat.le_refl n) _ back hbq hbx hbs hbt
  have hah : anchor.tape.head = (.anchor, .boundary) := by rw [has.head_eq hat, hax]; rfl
  let enter := advance anchor (.anchor, .boundary) .right .enter
  have henter : Segment anchor 1 0 enter := quietOne (by rw [haq, hah]; rfl) (by simp [haq])
  have hex : enter.head = (1 : Nat) := by change anchor.head + 1 = _; omega
  have hes : SavedTrack n enter := has.keep (congrArg Prod.fst hah.symm)
  have het : ScratchTrack (scratchAt n) enter := hat.keep (congrArg Prod.snd hah.symm)
  have heh : enter.tape.head = (.mark, .mark) := by
    rw [hes.head_eq het, hex, saved_mark (by decide) hn, scratch_mark (by decide) hn]
  let orbit := advance enter (.mark, .mark) .left (.orbit .start .left)
  have horbit : Segment enter 1 0 orbit := quietOne (by rw [heh]; rfl) (by change State.enter ≠ .beep; decide)
  have hox : orbit.head = 0 := by change enter.head - 1 = _; omega
  have hot : ScratchTrack (scratchAt n) orbit := het.keep (congrArg Prod.snd heh.symm)
  refine ⟨_, orbit, (((hcopy.quiet hback).quiet hanchor).quiet henter).quiet horbit,
    .left, rfl, hox, ?_, hes.keep (congrArg Prod.fst heh.symm), ?_⟩
  · apply tape_ext
    intro i
    rw [scratch_nth, unary_nth]
    simpa only [readCell, hox, Int.sub_zero] using hot i
  · change orbit.head ≤ 0; omega

private theorem orbitInstruction {n : Nat} {c : Cfg} {b : Config CollatzTM.State Symbol}
    (h : Linked n c b) {i : Instruction CollatzTM.State Symbol}
    (hi : CollatzTM.machine.transition b.state b.tape.head = some i) :
    ∃ d, Segment c 1 0 d ∧ Linked n d
      ⟨i.target, (match i.move with | .left => b.head - 1 | .right => b.head + 1),
        (b.tape.write i.write).move i.move⟩ := by
  obtain ⟨side, hq, hx, ht, hs, hd⟩ := h
  let d := advance c (c.tape.head.1, i.write) i.move
    (.orbit i.target (depart side c.tape.head.1 i.move))
  have hhead : c.tape.head.2 = b.tape.head := congrArg Tape.head ht
  have hstep : Segment c 1 0 d := by
    apply quietOne _ (by simp [hq])
    rw [hq]
    rw [← hhead] at hi
    change (match CollatzTM.machine.transition b.state c.tape.head.2 with
      | some j => some (Instruction.mk (c.tape.head.1, j.write) j.move
          (State.orbit j.target (depart side c.tape.head.1 j.move)))
      | none => if b.state = CollatzTM.State.second ∧ c.tape.head.2 = Symbol.blank then
          some (Instruction.mk (c.tape.head.1, Symbol.blank) .left
            (State.eraseMark (depart side c.tape.head.1 .left)))
        else none) = _
    rw [hi]
  refine ⟨d, hstep, _, rfl, ?_, ?_, hs.keep rfl, side_advance hs hd⟩
  · change (match i.move with | .left => c.head - 1 | .right => c.head + 1) = _
    rw [hx]
  · change ((c.tape.write (c.tape.head.1, i.write)).move i.move).map scratchProjection = _
    rw [Tape.map_move, Tape.map_write, ht]
    rfl

private theorem orbitStep {n : Nat} {c : Cfg} {b b' : Config CollatzTM.State Symbol}
    (h : Linked n c b) (hb : CollatzTM.machine.step b = some b') :
    ∃ d, Segment c 1 0 d ∧ Linked n d b' := by
  unfold Machine.step at hb
  cases hi : CollatzTM.machine.transition b.state b.tape.head with
  | none => simp [hi] at hb
  | some i =>
    simp only [hi, Option.map_some, Option.some.injEq] at hb
    subst b'
    exact orbitInstruction h hi

private theorem orbitRun {n : Nat} {c : Cfg} {b b' : Config CollatzTM.State Symbol} {fuel : Nat}
    (h : Linked n c b) (hb : CollatzTM.machine.runFrom fuel b = some b') :
    ∃ d, Segment c fuel 0 d ∧ Linked n d b' := by
  induction fuel generalizing c b with
  | zero =>
    have he : b = b' := Option.some.inj hb
    subst b'
    exact ⟨c, Segment.refl c, h⟩
  | succ fuel ih =>
    rw [CollatzTM.machine.runFrom_succ] at hb
    cases hr : CollatzTM.machine.step b with
    | none => simp [hr] at hb
    | some next =>
      obtain ⟨c', hc', hlink⟩ := orbitStep h hr
      rw [hr, Option.bind_some] at hb
      obtain ⟨d, hd, hlast⟩ := ih hlink hb
      exact ⟨d, by simpa only [Nat.add_comm] using hc'.quiet hd, hlast⟩

private theorem reachesOneRun (k n : Nat) (hn : 0 < n) (x : Int) (h : (collatzStep^[k]) n = 1) :
    ∃ steps y, CollatzTM.machine.runFrom steps (inputAt x n) = some (inputAt y 1) := by
  induction k generalizing n x with
  | zero =>
    change n = 1 at h
    subst n
    exact ⟨0, x, rfl⟩
  | succ k ih =>
    by_cases he : n = 1
    · subst n; exact ⟨0, x, rfl⟩
    · obtain ⟨steps, _, y, hstep⟩ := CollatzTM.run_to_next n (by omega) x
      have hpos : 0 < collatzStep n := by unfold collatzStep; split <;> omega
      rw [Function.iterate_succ_apply] at h
      obtain ⟨rest, z, hr⟩ := ih (collatzStep n) hpos y h
      exact ⟨steps + rest, z, by rw [CollatzTM.machine.runFrom_add, hstep]; exact hr⟩

private def boundaryOnly (x p : Int) : Symbol := if p = x then .boundary else .blank

private theorem clear_mark (x p : Int) (h : p ≠ x + 1) :
    scratchAt 1 (p - x) = boundaryOnly x p := by
  unfold scratchAt boundaryOnly
  have he : p - x = 0 ↔ p = x := by omega
  have hno : ¬ (0 < p - x ∧ p - x ≤ ((1 : Nat) : Int)) := by omega
  simp only [he, ite_eq_right hno]

private theorem cleanup {n : Nat} {c : Cfg} {x : Int} (h : Linked n c (inputAt x 1)) :
    ∃ d side, Segment c 5 0 d ∧ d.state = .home side ∧ SavedTrack n d ∧
      NoScratch d ∧ SideOK d.head side := by
  let b : Config CollatzTM.State Symbol :=
    ⟨.second, x + 1 + 1, ((inputAt x 1).tape.move .right).move .right⟩
  have hb : CollatzTM.machine.runFrom 2 (inputAt x 1) = some b := rfl
  obtain ⟨a, ha, side, haq, hax, hat, has, had⟩ := orbitRun h hb
  have hax' : a.head = x + 1 + 1 := hax
  have haq' : a.state = .orbit .second side := haq
  have hs : ScratchTrack (fun p => scratchAt 1 (p - x)) a := by
    intro p
    rw [readCell, ← scratch_nth, hat]
    change (((inputAt x 1).tape.move .right).move .right).nth (p - a.head) = _
    rw [Tape.move_right_nth, Tape.move_right_nth, unary_nth,
      show p - a.head + 1 + 1 = p - x by omega]
  have hah : a.tape.head.2 = .blank := by
    rw [hs.atHead, show a.head - x = (2 : Nat) by omega]
    exact scratch_end (by decide)
  let q₁ := depart side a.tape.head.1 .left
  let a₁ := advance a (a.tape.head.1, .blank) .left (.eraseMark q₁)
  have h₁ : Segment a 1 0 a₁ := by
    apply quietOne _ (by simp [haq'])
    have hp : a.tape.head = (a.tape.head.1, .blank) := Prod.ext rfl hah
    rw [haq', hp]
    rfl
  have h₁x : a₁.head = x + 1 := by change a.head - 1 = _; omega
  have h₁s : SavedTrack n a₁ := has.keep rfl
  have h₁t : ScratchTrack (fun p => scratchAt 1 (p - x)) a₁ := hs.keep hah.symm
  have h₁d : SideOK a₁.head q₁ := side_advance has had
  have h₁h : a₁.tape.head.2 = .mark := by
    rw [h₁t.atHead, show a₁.head - x = (1 : Nat) by omega]
    exact scratch_mark (by decide) (by decide)
  let q₂ := depart q₁ a₁.tape.head.1 .left
  let a₂ := advance a₁ (a₁.tape.head.1, .blank) .left (.eraseBoundary q₂)
  have h₂ : Segment a₁ 1 0 a₂ := by
    apply quietOne _ (by change State.eraseMark q₁ ≠ .beep; simp)
    have hp : a₁.tape.head = (a₁.tape.head.1, .mark) := Prod.ext rfl h₁h
    rw [show a₁.state = .eraseMark q₁ from rfl, hp]
    rfl
  have h₂x : a₂.head = x := by change a₁.head - 1 = _; omega
  have h₂s : SavedTrack n a₂ := h₁s.keep rfl
  have h₂d : SideOK a₂.head q₂ := side_advance h₁s h₁d
  have h₂t : ScratchTrack (boundaryOnly x) a₂ := by
    apply h₁t.write
    · rw [boundaryOnly, ite_eq_right (by omega)]
    · intro p hp
      exact clear_mark x p (by omega)
  have h₂h : a₂.tape.head.2 = .boundary := by
    rw [h₂t.atHead, h₂x, boundaryOnly, ite_eq_left rfl]
  let q₃ := depart q₂ a₂.tape.head.1 .right
  let a₃ := advance a₂ (a₂.tape.head.1, .blank) .right (.home q₃)
  have h₃ : Segment a₂ 1 0 a₃ := by
    apply quietOne _ (by change State.eraseBoundary q₂ ≠ .beep; simp)
    have hp : a₂.tape.head = (a₂.tape.head.1, .boundary) := Prod.ext rfl h₂h
    rw [show a₂.state = .eraseBoundary q₂ from rfl, hp]
    rfl
  refine ⟨a₃, q₃, ((ha.quiet h₁).quiet h₂).quiet h₃, rfl, h₂s.keep rfl, ?_,
    side_advance h₂s h₂d⟩
  apply h₂t.write rfl
  intro p hp
  rw [h₂x] at hp
  rw [boundaryOnly, ite_eq_right hp]

private theorem homeAway (side : Dir) (s : Saved) (h : s ≠ .anchor) :
    machine.transition (.home side) (s, .blank) = some ⟨(s, .blank), toward side, .home side⟩ := by
  cases s with
  | empty => rfl
  | anchor => exact False.elim (h rfl)
  | mark => rfl

private theorem homeHead {side : Dir} {c : Cfg} (hx : c.head ≠ 0) (hd : SideOK c.head side)
    {w : Cell} :
    let next := advance c w (toward side) (.home side)
    SideOK next.head side ∧ next.head.natAbs < c.head.natAbs := by
  cases side with
  | left =>
    change c.head ≤ 0 at hd
    change c.head + 1 ≤ 0 ∧ (c.head + 1).natAbs < c.head.natAbs
    have hn : c.head + 1 ≤ 0 := by omega
    have h₁ := Int.ofNat_natAbs_of_nonpos hn
    have h₂ := Int.ofNat_natAbs_of_nonpos hd
    exact ⟨hn, by omega⟩
  | right =>
    change 0 ≤ c.head at hd
    change 0 ≤ c.head - 1 ∧ (c.head - 1).natAbs < c.head.natAbs
    have hn : 0 ≤ c.head - 1 := by omega
    have h₁ := Int.natAbs_of_nonneg hn
    have h₂ := Int.natAbs_of_nonneg hd
    exact ⟨hn, by omega⟩

private theorem homeToBeep (n : Nat) (c : Cfg) (side : Dir) (hq : c.state = .home side)
    (hs : SavedTrack n c) (ht : NoScratch c) (hd : SideOK c.head side) :
    ∃ t d, Segment c t 0 d ∧ d.state = .beep ∧ d.head = 1 ∧ SavedTrack n d ∧ NoScratch d := by
  by_cases hx : c.head = 0
  · have hh : c.tape.head = (.anchor, .blank) := by rw [hs.head_eq ht, hx]; rfl
    let d := advance c (.anchor, .blank) .right .beep
    refine ⟨1, d, quietOne (by rw [hq, hh]; rfl) (by simp [hq]), rfl, ?_, ?_, ?_⟩
    · change c.head + 1 = _; omega
    · exact hs.keep (by rw [hh])
    · exact ht.keep (by rw [hh])
  · have hhead : c.tape.head = (c.tape.head.1, .blank) := Prod.ext rfl ht.atHead
    have hne : c.tape.head.1 ≠ .anchor := fun he => hx (saved_anchor.mp (hs.atHead.symm.trans he))
    let next := advance c c.tape.head (toward side) (.home side)
    have hnext : Segment c 1 0 next := by
      apply quietOne _ (by simp [hq])
      rw [hq]
      have hh := homeAway side c.tape.head.1 hne
      simpa only [← hhead] using hh
    obtain ⟨hd', hlt⟩ := homeHead (w := c.tape.head) hx hd
    obtain ⟨t, d, hr, hf⟩ := homeToBeep n next side rfl (hs.keep rfl) (ht.keep rfl) hd'
    exact ⟨1 + t, d, hnext.quiet hr, hf⟩
termination_by c.head.natAbs

private theorem extendSaved (n k : Nat) (hk : k ≤ n) (c : Cfg) (hq : c.state = .increment)
    (hx : c.head = (k : Int) + 1) (hs : SavedTrack n c) (ht : NoScratch c) :
    ∃ t d, Segment c t 0 d ∧ d.state = .incrementBack ∧ d.head = n ∧
      SavedTrack (n + 1) d ∧ NoScratch d := by
  by_cases he : k = n
  · subst k
    have hh : c.tape.head = (.empty, .blank) := by rw [hs.head_eq ht, hx, saved_end]
    let d := advance c (.mark, .blank) .left .incrementBack
    refine ⟨1, d, quietOne (by rw [hq, hh]; rfl) (by simp [hq]), rfl, ?_, ?_, ht.keep ht.atHead.symm⟩
    · change c.head - 1 = _; omega
    · apply hs.write
      · rw [hx, ← Int.natCast_succ, saved_mark (by omega) (by omega)]
      · intro p hp
        exact saved_extend n p (by rwa [hx] at hp)
  · have hh : c.tape.head = (.mark, .blank) := by
      rw [hs.head_eq ht, hx, ← Int.natCast_succ, saved_mark (by omega) (by omega)]
    let next := advance c (.mark, .blank) .right .increment
    have hr : Segment c 1 0 next := quietOne (by rw [hq, hh]; rfl) (by simp [hq])
    have hx' : next.head = ((k + 1 : Nat) : Int) + 1 := by change c.head + 1 = _; omega
    obtain ⟨t, d, hd, hf⟩ := extendSaved n (k + 1) (by omega) next rfl hx'
      (hs.keep (by rw [hh])) (ht.keep ht.atHead.symm)
    exact ⟨1 + t, d, hr.quiet hd, hf⟩
termination_by n - k

private theorem beepAndReload (n : Nat) (hn : 0 < n) (c : Cfg) (hq : c.state = .beep)
    (hx : c.head = 1) (hs : SavedTrack n c) (ht : NoScratch c) :
    ∃ t d, Segment c t 1 d ∧ Ready (n + 1) d := by
  have hh : c.tape.head = (.mark, .blank) := by
    rw [hs.head_eq ht, hx]
    exact congrArg (fun v : Saved => (v, Symbol.blank)) (saved_mark (k := 1) (by decide) hn)
  let next := advance c (.mark, .blank) .right .increment
  have hnext : Segment c 1 1 next := by
    have h := one (c := c) (move := .right) (q := .increment) (w := (.mark, .blank)) (by rw [hq, hh]; rfl)
    rw [decide_eq_true hq] at h
    exact h
  have hx' : next.head = ((1 : Nat) : Int) + 1 := by change c.head + 1 = _; omega
  obtain ⟨t, back, hback, hbq, hbx, hbs, hbt⟩ := extendSaved n 1 hn next rfl hx'
    (hs.keep (by rw [hh])) (ht.keep ht.atHead.symm)
  obtain ⟨anchor, hanchor, haq, hax, has, hat⟩ := backToAnchor .incrementBack (by decide)
    (fun _ => rfl) (n + 1) n (by omega) _ back hbq hbx hbs hbt
  have hah : anchor.tape.head = (.anchor, .blank) := by rw [has.head_eq hat, hax]; rfl
  let reload := advance anchor (.anchor, .blank) .right .reload
  have hreload : Segment anchor 1 0 reload := quietOne (by rw [haq, hah]; rfl) (by simp [haq])
  have hrx : reload.head = (1 : Nat) := by change anchor.head + 1 = _; omega
  have hrs : SavedTrack (n + 1) reload := has.keep (by rw [hah])
  have hrt : NoScratch reload := hat.keep hat.atHead.symm
  have hrh : reload.tape.head = (.mark, .blank) := by
    rw [hrs.head_eq hrt, hrx, saved_mark (by decide) (by omega)]
  let ready := advance reload (.mark, .blank) .left .load
  have hready : Segment reload 1 0 ready := quietOne (by rw [hrh]; rfl)
    (by change State.reload ≠ .beep; decide)
  refine ⟨_, ready, hnext.trans (((hback.quiet hanchor).quiet hreload).quiet hready), rfl, ?_,
    hrs.keep (by rw [hrh]), hrt.keep hrt.atHead.symm⟩
  change reload.head - 1 = _; omega

public theorem round_success {n : Nat} {c : Cfg} (hn : 0 < n) (hc : Ready n c) (h : ReachesOne n) :
    ∃ t d, Segment c t 1 d ∧ Ready (n + 1) d := by
  obtain ⟨t₁, a, ha, hat⟩ := loadCopy n hn c hc
  obtain ⟨k, hk⟩ := h
  obtain ⟨t₂, x, hx⟩ := reachesOneRun k n hn 0 hk
  obtain ⟨b, hb, hbt⟩ := orbitRun hat hx
  obtain ⟨d, side, hd, hdq, hds, hdt, hside⟩ := cleanup hbt
  obtain ⟨t₃, e, he, heq, hex, hes, het⟩ := homeToBeep n d side hdq hds hdt hside
  obtain ⟨t₄, f, hf, hfReady⟩ := beepAndReload n hn e heq hex hes het
  exact ⟨_, f, ((ha.quiet hb).quiet hd).quiet he |>.trans hf, hfReady⟩

private theorem orbit_live (n : Nat) (hn : 0 < n) (h : ¬ ReachesOne n) (fuel : Nat) :
    ∃ b, CollatzTM.machine.runFrom fuel (inputAt 0 n) = some b := by
  generalize he : CollatzTM.machine.runFrom fuel (inputAt 0 n) = result
  cases result with
  | some b => exact ⟨b, rfl⟩
  | none =>
    refine False.elim (h ((CollatzTM.first_halt_iff n hn 0).1 ?_))
    have failure : ∃ t, CollatzTM.machine.runFrom t (inputAt 0 n) = none := ⟨fuel, he⟩
    exact ⟨Nat.find failure, (CollatzTM.machine.firstHaltFrom_iff_first_none _ _).2
      ⟨Nat.find_spec failure, fun _ hj => Nat.find_min failure hj⟩⟩

public theorem round_quiet_prefix {n : Nat} {c : Cfg} (hn : 0 < n) (hc : Ready n c)
    (h : ¬ ReachesOne n) (fuel : Nat) : ∃ t ≥ fuel, ∃ d, Segment c t 0 d := by
  obtain ⟨t, a, ha, hat⟩ := loadCopy n hn c hc
  obtain ⟨b, hb⟩ := orbit_live n hn h fuel
  obtain ⟨d, hd, _⟩ := orbitRun hat hb
  exact ⟨t + fuel, by omega, d, ha.quiet hd⟩

end Silmaril.Computability.CollatzTM.Sequential.Proofs
