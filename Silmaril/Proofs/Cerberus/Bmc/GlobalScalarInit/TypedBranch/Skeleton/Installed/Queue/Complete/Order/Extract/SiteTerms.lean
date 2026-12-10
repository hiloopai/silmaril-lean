module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Terms
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Reduction

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable (s : Bodies) (d : SiteBodies)

def siteAt (rs : Rows) (k : Nat) : Option T :=
  rs[k]?.bind fun r => formula (d.table ++ s.table) r.2

def gate : Event → T
  | e4 => .call₀ d.branch
  | e5 => .neg (.call₀ d.branch)
  | _ => .lit true

def lowT (i : Rank) := Term.call₁ s.addr (e i)
def highT (i : Rank) := Term.call₁ d.high (e i)
def addrT (i : Rank) := Term.get (sitePointer s d (symbol i))

theorem fields_at : ∀ i,
    siteAt s d guards i.val = some (.eq (live s i) (gate d (symbol i))) ∧
    siteAt s d spans i.val = some (.eq (lowT s i) (addrT s d i)) ∧
    siteAt s d spans (7+i.val) =
      some (.eq (highT d i) (.addr (.add (.index (addrT s d i)) (.lit 3)))) := by
  apply allRanks
  intro a
  cases a <;> repeat' first | apply And.intro | resolve_refl

/-- Branch arms have no edge between them. This list only locates
the printed positive block. The right-hand side is checked by rank. -/
def positivePO : List Pair := [(e1,e6),(e1,e5),(e1,e4),(e1,e3),(e1,e2),(e2,e6),(e2,e5),
  (e2,e4),(e2,e3),(e5,e6),(e4,e6),(e3,e6),(e3,e5),(e3,e4)]

def rankPO (i j : Rank) :=
  decide (i.val ≠ 0) && decide (i < j) && !(i == 4 && j == 5)

theorem po_at : ∀ i j, siteAt s d orders (groupedPos positivePO i j) =
    some (.eq (rel s.po i j) (.lit (rankPO i j))) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

theorem asw_at : ∀ i j, siteAt s d orders (49 + pos i j) =
    some (.eq (rel d.asw i j) (.lit false)) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

theorem aswTerm : ∀ i j,
    reify d.table [] 24 (bin "asw!151" (ev (symbol i)) (ev (symbol j))) =
      some ⟨.bool,rel d.asw i j⟩ := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

def insideT (w r : Rank) : T :=
  .conj (.le (.index (lowT s w)) (.index (lowT s r)))
    (.le (.index (lowT s r)) (.index (highT d w)))

def locationT (i j : Rank) : T :=
  if reader i then
    if reader j then .eq (lowT s i) (lowT s j) else insideT s d j i
  else
    if reader j then insideT s d i j else .disj (insideT s d j i) (insideT s d i j)

def locPos (i j : Rank) :=
  (pairs readers readers ++ pairs writers writers ++ pairs writers readers ++
    pairs readers writers).idxOf (symbol i,symbol j)

theorem loc_at : ∀ i j, siteAt s d locations (locPos i j) =
    some (.eq (rel s.loc i j) (locationT s d i j)) := by
  apply allRanks
  intro a
  apply allRanks
  intro b
  cases a <;> cases b <;> resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
