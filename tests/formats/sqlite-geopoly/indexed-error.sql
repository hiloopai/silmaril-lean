CREATE VIRTUAL TABLE shapes USING geopoly;
INSERT INTO shapes(_shape) VALUES ('[[0,0],[9,3],[0,6],[0,0]]');
SELECT rowid FROM shapes WHERE geopoly_overlap(_shape,NULL);
