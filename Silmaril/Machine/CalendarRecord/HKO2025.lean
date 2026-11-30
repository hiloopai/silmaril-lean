module

public import Silmaril.Machine.CalendarRecord.Defs

/-! # Three month starts from the Hong Kong Observatory 2025 table

The English table has two entries labeled “6th Lunar Month.” The Traditional
Chinese edition explicitly labels the July entry 閏六月. The project matrix
records the sources and hashes. The query window runs between the first and
last of the three included rows, with every other day left unconstrained.
-/

@[expose] public section

namespace Silmaril.Machine.CalendarRecord.HKO2025

open Silmaril.Numeric (DayIndex)

inductive Month where
  | ordinary (number : Nat)
  | intercalary (number : Nat)
  deriving DecidableEq

def source : Source where
  authority := "Hong Kong Observatory"
  version := "Gregorian-Lunar Calendar Conversion Table of 2025"
  references := [
    ⟨"https://www.hko.gov.hk/en/gts/time/calendar/text/files/T2025e.txt",
      some "e11ba9a4d1fcde4d09570871149d3eea329d3a92a1b79be814d3f7313ae3fa50"⟩,
    ⟨"https://www.hko.gov.hk/tc/gts/time/calendar/text/files/T2025c.txt",
      some "7a2803584dcd12a38a13e3710e643369996f59e690d684b9e3705fc5e988ebc2"⟩]
  kind := .publishedTable

def june25 : DayIndex := 20264
def july25 : DayIndex := 20294
def august23 : DayIndex := 20323

def profile : Profile where
  locality := "Hong Kong"
  dayConvention := "Gregorian civil date labels in the HKO table"
  firstDay := june25
  lastDay := august23

def model : Model (Set.univ : Signature profile) Month := fun src day =>
  if src = source then
    let index := day.val.val
    if index = june25 then some [.ordinary 6]
    else if index = july25 then some [.intercalary 6]
    else if index = august23 then some [.ordinary 7]
    else none
  else none

end Silmaril.Machine.CalendarRecord.HKO2025
