# Repository evidence and compiled archive

The complete accepted archive is `f041-regular-packet-20261209.zip`; its delivery identity, SHA-256 and fresh restore receipts are recorded in `ARTIFACT_DELIVERY.json`, `archive-summary.json`, and `restore-record.json`. The archive has four real `.olean/.ilean` objects for the two target modules and requires the exact accepted parent cache documented in `RESTORE.md`. Binary compiler objects are delivered in that archive.

The repository keeps the same source, proof audit and diagnostic receipts. The large project type/value edge table is losslessly stored as `src/regular-packet-project-edges.json.gz`; the archive retains the original JSON. Decompress it before directly re-running the graph-consumption script from this evidence directory:

```sh
gzip -dk src/regular-packet-project-edges.json.gz
```

Original JSON: 12327252 bytes, SHA-256 `6ac936c14d8fecec866d5c894526311d32e6cbe8c10c4837307f1b985c7b5084`.
Gzip: 1207664 bytes, SHA-256 `c06fc670dfb1c598416450f10c74f7d7d2073428f06525687c5a8bd98b74cb76`.
The decompressed bytes were checked for exact equality before commit preparation. The source/object manifest records hashes of the original archive payload, including the uncompressed JSON and binary objects; the three final archive/restore receipts and artifact delivery receipt were generated after archive creation.

The mathematical scope remains the conditional original regular-packet assembly actually consumed by the private original F041 application. Newly closed complete original F formulas: 0. Newly closed S1 terminal formulas: 0. One necessary manuscript assembly ancestor is accepted; original Maass and uniform H classical applicability remain explicit.
