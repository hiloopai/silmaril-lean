module

import Silmaril.Formats.Xarray.Thms
meta import Silmaril.Formats.Xarray.Defs

/-! Checked datasets and branch-local DataTree observations. -/

open Silmaril.Formats.Xarray

private abbrev FixtureDataset := Dataset Nat Nat String
private abbrev FixtureTree := DataTree Nat Nat String

private def temperature : Variable Nat String where
  axes := [⟨"lat", 2⟩, ⟨"time", 3⟩]
  values := fun (lat, time, ()) => 10 * lat.val + time.val
  attrs := [("units", "K")]

private def elevation : Variable Nat String where
  axes := [⟨"time", 3⟩, ⟨"lat", 2⟩]
  values := fun (time, lat, ()) => 100 * time.val + lat.val

private def station : Coordinate Nat Nat String :=
  .auxiliary "station" { axes := [], values := fun () => 42 }

private def timeCoordinate (labels : List Nat) (indexed : Bool := true) :
    Coordinate Nat Nat String :=
  .dimension { name := "time", labels, indexed, attrs := [("units", "days")] }

private def localData : FixtureDataset where
  dataVars := [("temperature", temperature)]
  coords := [.auxiliary "elevation" elevation, station]
  attrs := [("title", "observations")]

private def rootData : FixtureDataset where
  coords := [timeCoordinate [10, 20, 30], station]
  attrs := [("title", "catalog")]

example : shapeOf temperature.axes = [2, 3] := rfl
example : shapeOf elevation.axes = [3, 2] := rfl
example : temperature.values (1, 2, ()) = 12 := rfl
example : elevation.values (2, 1, ()) = 201 := rfl
example : localData.valid = true := by decide
example : localData.extent? "time" = some 3 := by decide
example : (localData.coordinate? "station").map Coordinate.axes = some [] := by decide
example : (localData.index? "elevation").isNone = true := by decide
example : ((rootData.index? "time").map fun value => value.labels) = some [10, 20, 30] := by decide

-- A coordinate and a data variable may agree on rank and still disagree on a shared extent.
example : { localData with coords := [timeCoordinate [10, 20]] }.valid = false := by decide
example : ({ localData with coords := [.auxiliary "temperature" elevation] } :
    FixtureDataset).valid = false := by decide

private def withTime (labels : List Nat) (indexed : Bool := true) : FixtureDataset :=
  { localData with coords := timeCoordinate labels indexed :: localData.coords }

private def leaf (dataset : FixtureDataset) : FixtureTree := .node dataset []

private def twoLevels (middle deepest : FixtureDataset) : FixtureTree :=
  .node rootData [("measurements", .node middle [("daily", leaf deepest)])]

private def survey : FixtureTree :=
  .node rootData
    [("measurements", .node {} [("daily", leaf localData)]),
     ("independent", leaf {
       dataVars := [("summary", { axes := [⟨"lat", 4⟩], values := fun _ => 0 })] })]

#guard survey.valid
#guard (twoLevels {} (withTime [10, 20, 30])).valid
#guard !(twoLevels {} (withTime [30, 20, 10])).valid
#guard !(twoLevels {} { coords := [timeCoordinate [10, 20]] }).valid

-- Unindexed local labels are visible at their node. A deeper node without its own
-- coordinate can still inherit the indexed grandparent coordinate.
private def unindexedMiddle : FixtureTree :=
  twoLevels (withTime [100, 200, 300] false) localData

#guard unindexedMiddle.valid
#guard !(twoLevels (withTime [100, 200, 300] false) (withTime [100, 200, 300])).valid

private def visibleDimension (tree : FixtureTree) (path : Path) (name : String) :
    Option (List Nat × Bool) :=
  match (tree.lookup path).bind (·.coordinate? name) with
  | some (.dimension value) => some (value.labels, value.indexed)
  | _ => none

#guard visibleDimension unindexedMiddle ["measurements"] "time" = some ([100, 200, 300], false)
#guard visibleDimension unindexedMiddle ["measurements", "daily"] "time" =
  some ([10, 20, 30], true)
#guard visibleDimension survey ["measurements", "daily"] "time" = some ([10, 20, 30], true)
#guard visibleDimension survey ["measurements"] "time" = none
#guard visibleDimension survey ["independent"] "time" = none
#guard (survey.lookup ["measurements"]).map (fun scope => (scope.coordinate? "station").isSome) =
  some false

#guard (survey.lookup ["measurements", "daily"]).map (·.localDataset.attrs) =
  some [("title", "observations")]
#guard (survey.lookup []).map (·.localDataset.attrs) = some [("title", "catalog")]
#guard (survey.lookup ["measurements", "missing"]).isNone
#guard (survey.lookup ["measurements/daily"]).isNone
#guard (survey.lookup ["station"]).isNone

#guard !(DataTree.node rootData [("dup", leaf {}), ("dup", leaf {})]).valid
#guard !(DataTree.node rootData [("..", leaf {})]).valid
#guard !(DataTree.node rootData [("a/b", leaf {})]).valid
#guard !(DataTree.node rootData [("station", leaf {})]).valid
#guard !(DataTree.node rootData [("measurements", .node localData [("time", leaf {})])]).valid
