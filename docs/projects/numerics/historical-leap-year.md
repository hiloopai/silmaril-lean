# Historical leap-year bugs

Import `Silmaril.Numeric.HistoricalLeapYear.Defs` for the two models and
`Silmaril.Numeric.HistoricalLeapYear.Thms` for their laws. Both use the signed
Gregorian day scale with day zero at 1970-01-01. The civil adapters use the
existing checked `CivilDate` encoder and decoder. [Definitions][defs] · [Theorems][thms] · [Gregorian model](gregorian-civil-date.md)

## Excel whole-day date systems

| System | Supported real dates (inclusive) | Whole-day serials for real dates |
| --- | --- | --- |
| 1900 | 1900-01-01 through 9999-12-31 | 1–59 and 61–2958465 |
| 1904 | 1904-01-01 through 9999-12-31 | 0–2957003 |

In the 1900 system, serial 59 is 1900-02-28 and 61 is 1900-03-01.
`Date1900.toLabel? 60` returns `fictitiousLeapDay` for the displayed
1900-02-29 label. Its epoch-day and civil-date decoders return `none` at
60. They also return `none` at 0, where the label decoder rejects the
input as outside this date profile. In the 1904 system, 0 is 1904-01-01
and 60 is the real date 1904-03-01. Both systems reject negative serials,
serials above their stated maxima, and invalid Gregorian fields on encoding.
The profile covers integer dates within Microsoft's calculation bounds.
[Excel leap-year article][excel-1900] · [Date-system epochs][xls] · [Calculation limits][excel-limits]

Relative to a continuous, one-based Gregorian count from 1900-01-01,
`Date1900.ofEpochDay?_eq_some_iff` gives the same serial through February 28
and one extra from March 1 onward. `serial_sub_day_sub` proves that subtracting
serials for ordered real dates overcounts elapsed days by exactly one when the
interval runs from before March 1 to March 1 or later, and gives the elapsed
days everywhere else in the domain. Each system has real-day and civil-date
inverse laws. [Theorem header][thms]

The systems share real dates from 1904-01-01 through 9999-12-31. The two
partial conversions are inverse there and preserve the real day by
construction. Subtract 1462 from 1900 serials 1462–2958465 to obtain 1904
serials. Add 1462 to 1904 serials 0–2957003 to go back. A 1900 serial below
1462 has no 1904 conversion in this profile, including the phantom label.
The test suite checks Microsoft's example of 2011-07-05 at 40729 and
39267. [Date systems in Excel][excel-systems] · [Boundary tests][tests]

## Windows Azure guest-agent expiry, February 2012

Microsoft's incident report describes the guest agent computing the transfer
certificate's expiry by incrementing the year field of its start date. On
2012-02-29 the operation produced the invalid date fields 2013-02-29 and
certificate creation failed. `Azure2012.expiryCandidate` models that field
operation. `expiryEpochDay?` admits valid dates in years 1–9998, a model
bound that keeps both dates within four-digit positive years. All other
inputs are undefined. On admitted dates the resulting day is undefined
exactly on February 29, since a leap year is always followed by a common
year. The theorem about the validity of the raw candidate holds for
all valid proleptic Gregorian inputs. The model covers the reported date
calculation and its Gregorian consequences. Certificate processing, retries,
outage propagation and the deployed fix are outside this profile.
[Azure incident report][azure] · [Theorem header][thms]

## Primary source pins

- Microsoft, *Excel incorrectly assumes that the year 1900 is a leap year*,
  “More Information”. The Microsoft Learn Markdown response identifies
  revision `15b7b5616b712e9e0fd6238f5bc76327bf69d40b`. SHA-256
  `8f401c85c42d055b2e616dea7b3dbe97a8a3e19483b7fd41011a949259d14590`.
  [Article][excel-1900] · [Markdown response][excel-1900-md]
- Microsoft, *Date systems in Excel*, “The 1900 date system”, “The 1904
  date system” and “The difference between the date systems”. The Support
  response identifies revision `519706214bbad511c5fb88f97b53ad0e3378f05a`.
  SHA-256 of the main HTML element
  `39522e04375abe7e84cebb11e62e5c466fcc9afff0c39eff43d6c13d738d355c`.
  [Article][excel-systems]
- Microsoft, *Excel specifications and limits*, “Calculation specifications
  and limits”, earliest and latest dates allowed for calculation. The Support
  response identifies revision `519706214bbad511c5fb88f97b53ad0e3378f05a`.
  SHA-256 of the main HTML element
  `6bedbbc0446ae711146598238d32f5b7ff92bf9451083f4f5e8aee7cd674e119`.
  [Article][excel-limits]
- Microsoft, *Excel Binary File Format (.xls) Structure*, version 12.1,
  2025-05-20, §2.4.77 `Date1904`, for the serial anchors 1 and 0.
  SHA-256 of the versioned PDF
  `2994aef5b70446611fcb1fccec2249d8482cc5a7b71066c12de527d94203757d`.
  [Versioned PDF][xls]
- Microsoft Azure Team, *Summary of Windows Azure Service Disruption on
  Feb 29th, 2012*, 2012-03-09, “The Leap Day Bug”. SHA-256 of the public
  post JSON (revision dated 2025-09-10)
  `07f0f16b19eb6f7d368f3ddd588960f345478b4791d38e94998a1b1a8290630a`.
  [Incident report][azure] · [Post JSON][azure-json]

For the Support articles, the hash covers the original response bytes from
`<main` through `</main>` inclusive. For example, save the response with
`curl -fsSL` and run the following command on the downloaded file.

```sh
python3 -c 'import hashlib, re, sys; print(hashlib.sha256(re.search(rb"<main\b.*?</main>", open(sys.argv[1], "rb").read(), re.S)[0]).hexdigest())' article.html
```

Fractional serials, Excel formatting and `WEEKDAY`, and a separate Lotus
1-2-3 model are open. The Zune 30 and PlayStation 3 incidents are also
outside this development.

## Build and kernel checks

```sh
lake build --wfail +Silmaril.Numeric.HistoricalLeapYear.Thms +Silmaril.Numeric.HistoricalLeapYear.Tests
for mod in Silmaril.Numeric.HistoricalLeapYear.Defs \
  Silmaril.Proofs.Numeric.HistoricalLeapYear.Excel \
  Silmaril.Proofs.Numeric.HistoricalLeapYear.Azure2012 \
  Silmaril.Numeric.HistoricalLeapYear.Thms \
  Silmaril.Numeric.HistoricalLeapYear.Tests; do
  lake env leanchecker --verbose "$mod" || exit
done
```

[defs]: ../../../Silmaril/Numeric/HistoricalLeapYear/Defs.lean
[thms]: ../../../Silmaril/Numeric/HistoricalLeapYear/Thms.lean
[tests]: ../../../Silmaril/Numeric/HistoricalLeapYear/Tests.lean
[excel-1900]: https://learn.microsoft.com/en-us/troubleshoot/microsoft-365-apps/excel/wrongly-assumes-1900-is-leap-year
[excel-1900-md]: https://learn.microsoft.com/en-us/troubleshoot/microsoft-365-apps/excel/wrongly-assumes-1900-is-leap-year?accept=text/markdown
[excel-systems]: https://support.microsoft.com/en-us/office/date-systems-in-excel-e7fe7167-48a9-4b96-bb53-5612a800b487
[excel-limits]: https://support.microsoft.com/en-us/office/excel-specifications-and-limits-1672b34d-7043-467e-8e27-269d656771c3#calculation-specifications-and-limits
[xls]: https://officeprotocoldocs-f5hpbjgea6b8gneq.b02.azurefd.net/files/MS-XLS/%5bMS-XLS%5d-250520.pdf
[azure]: https://azure.microsoft.com/en-us/blog/summary-of-windows-azure-service-disruption-on-feb-29th-2012/#the-leap-day-bug
[azure-json]: https://azure.microsoft.com/en-us/blog/wp-json/wp/v2/posts/6489
