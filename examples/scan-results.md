# Image reconstruction

Recorded Pollyaxis 0.32.4 handbook queries. Read each output row as one possible image. The top row consists of a and b, the bottom row of c and d.

## scan-rows.json

```text
complete
a=0  b=2  c=2  d=0  diagonal=0
a=1  b=1  c=1  d=1  diagonal=2
a=2  b=0  c=0  d=2  diagonal=4
```

## scan-four.json

```text
complete
a=2  b=0  c=0  d=2  diagonal=4
```

## scan-odd.json

```text
complete
```

A complete result with no rows means the search finished and found no matching image. The first four readings force a and d to be equal, so their sum must be even for integer cells.
