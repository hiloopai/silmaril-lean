module

import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Thms
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Thms
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Thms
import Silmaril.Formats.Sqlite.ResultInterop.Thms

#print axioms Silmaril.Formats.Sqlite.ResultInterop.encodeInteger_ok_iff
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.toTable_ok_iff
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.fromObservation_exact
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.collect_toArrow
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.fromArrow_toArrow
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.fromArrow_observation
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.decode_encode
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encode_readback
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.measure_of_encode
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflight_eq_encode
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflight_byteLimit
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflight_readback
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.measureTableWith_eq
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.measureWith_of_encodeWith
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_eq_encodeWith
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_byteLimit
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_atSize
#print axioms Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_readback
