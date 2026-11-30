.mode list
.separator |
SELECT 'source', sqlite_source_id();
SELECT 'exact hour 24', quote(datetime('2024-12-31 24:00'));
SELECT 'nonzero hour 24', quote(datetime('24:01'));
SELECT 'end of month', quote(datetime('2024-02-17', 'end of month', 'subsec'));
SELECT 'backward weekday', quote(date('2026-07-04', 'weekday -1')),
       quote(date('2026-07-04', 'weekday -0'));
SELECT 'controls', quote(strftime('%G/%g/%V', '2021-01-03')),
       typeof(unixepoch('1970-01-01 00:00:00.125', 'subsec')),
       quote(unixepoch('1970-01-01 00:00:00.125', 'subsec')),
       quote(date('2024-02-29', '+1 year', 'floor'));
