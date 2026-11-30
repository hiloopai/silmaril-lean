SELECT sqlite_version(), sqlite_source_id(), sqlite_compileoption_used('ENABLE_GEOPOLY');

WITH shapes(id, name, polygon) AS (VALUES
  (1, 'identical', '[[0,0],[4,0],[4,4],[0,4],[0,0]]'),
  (2, 'rotated start', '[[4,4],[0,4],[0,0],[4,0],[4,4]]'),
  (3, 'reversed order', '[[0,0],[0,4],[4,4],[4,0],[0,0]]'),
  (4, 'edge contact', '[[4,0],[8,0],[8,4],[4,4],[4,0]]'),
  (5, 'vertex contact', '[[4,4],[8,4],[8,8],[4,8],[4,4]]'),
  (6, 'inside', '[[1,1],[3,1],[3,3],[1,3],[1,1]]'),
  (7, 'inside with shared edge', '[[0,1],[3,1],[3,3],[0,3],[0,1]]'),
  (8, 'proper overlap', '[[2,-1],[5,-1],[5,2],[2,2],[2,-1]]'),
  (9, 'separate', '[[8,0],[9,0],[9,1],[8,1],[8,0]]'),
  (10, 'null polygon', NULL),
  (11, 'rejected text', 'bogus'),
  (12, 'rejected blob', X'0102'),
  (13, 'rejected integer', 1)
)
SELECT b.name, geopoly_overlap(a.polygon,b.polygon), geopoly_overlap(b.polygon,a.polygon),
       geopoly_within(a.polygon,b.polygon), geopoly_within(b.polygon,a.polygon),
       geopoly_contains_point(b.polygon,2,2)
FROM shapes AS a CROSS JOIN shapes AS b
WHERE a.id=1
ORDER BY b.id;

WITH triangles(a, edge, vertex, far) AS (VALUES (
  '[[0,0],[3,0],[0,3],[0,0]]',
  '[[0,0],[3,-1],[3,0],[0,0]]',
  '[[3,0],[5,0],[3,2],[3,0]]',
  '[[3,2],[3,3],[2,3],[3,2]]'
))
SELECT 'triangle contacts and boxes', geopoly_overlap(a,edge), geopoly_overlap(a,vertex),
       geopoly_overlap(a,far), geopoly_overlap(geopoly_bbox(a),geopoly_bbox(far))
FROM triangles;

WITH triangle(a) AS (VALUES ('[[0,0],[3,0],[0,3],[0,0]]'))
SELECT 'point interior/boundary/exterior', geopoly_contains_point(a,1,1),
       geopoly_contains_point(a,1,2), geopoly_contains_point(a,1,3),
       geopoly_contains_point(a,0,2), geopoly_contains_point(a,3,0)
FROM triangle;

WITH triangle(a) AS (VALUES ('[[0,0],[3,0],[0,3],[0,0]]'))
SELECT 'point coordinate coercion', geopoly_contains_point(a,NULL,NULL),
       geopoly_contains_point(a,'bad','1')
FROM triangle;

WITH squares(a,b) AS (VALUES (
  '[[16777216,0],[16777220,0],[16777220,4],[16777216,4],[16777216,0]]',
  '[[16777217,0],[16777221,0],[16777221,4],[16777217,4],[16777217,0]]'
))
SELECT 'coordinate quantization', geopoly_overlap(a,b), geopoly_within(a,b),
       geopoly_blob(a)=geopoly_blob(b)
FROM squares;

WITH rings(p,q) AS (VALUES (
  '[[0,0],[9,3],[0,6],[0,0]]',
  '[[0,0],[3,1],[9,3],[0,6],[0,0]]'
))
SELECT 'collinear edge subdivision', geopoly_area(p), geopoly_area(q),
       geopoly_overlap(p,p), geopoly_overlap(q,q),
       geopoly_overlap(p,q), geopoly_overlap(q,p),
       geopoly_within(p,q), geopoly_within(q,p)
FROM rings;

CREATE VIRTUAL TABLE shapes USING geopoly;
INSERT INTO shapes(_shape) VALUES ('[[0,0],[9,3],[0,6],[0,0]]');
SELECT 'scalar rejection', geopoly_overlap(_shape,NULL), geopoly_overlap(_shape,'[]')
FROM shapes;
SELECT 'rejected full scan', count(*) FROM shapes
WHERE geopoly_overlap(_shape,NULL)<>0;
