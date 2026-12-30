# Pollyaxis

Pollyaxis is an open-source, general-purpose language for nonlinear programming. You describe how the parts of a programme depend on one another. The engine uses those relationships to work out which calculations can proceed and which have to wait.

## Which line has to come first?

Open [twice.plyx](examples/twice.plyx) or save the programme below under that name. For a shorter example, [hello.plyx](examples/hello.plyx) returns a greeting.

```text
import Core
import Integer

let answer = twice(seed)
fn twice(x: Core::Integer) -> Core::Integer = Integer::add(x, x)
let seed = 21

fn result() -> Core::Integer = answer
entry result
```

With Pollyaxis installed, run `pollyaxis run twice.plyx`. The result is `42`. Although the answer appears first in the file, it depends on the value of `seed`. Move the seed declaration above the answer and run it again. You still get 42. Change the seed to 22 and you get 44.

## When neither change can come first

Suppose two people exchange seats at a sold-out concert. Updating either ticket on its own would give two people the same seat. Pollyaxis lets a programme present both assignments as one proposal. The engine can assess the whole exchange against the seating rule before either ticket changes.

The programmer specifies what belongs together and which rules apply. When a problem really does require a sequence, the programme can express that order too.

Try both files from the examples directory. The check in [exchange.plyx](examples/exchange.plyx) passes. In [partial.plyx](examples/partial.plyx) both tickets name seat B, so the check fails with `E_MATH_REFUTED`. These programmes test the assignments without issuing tickets.

```sh
pollyaxis check exchange.plyx
pollyaxis check partial.plyx
```

## Reconstructing an image

In [scan.plyx](examples/scan.plyx) the relation describes how four cells contribute to a detector’s readings. We can also ask the reverse question. Given the readings, which images could have produced them?

The Pollyaxis handbook, Draft 16, pages 220–222, uses the following requests. Each cell can contain 0, 1 or 2. Every row and column totals 2.

| Request | Extra measurement | Matching images |
| --- | --- | --- |
| [scan-rows.json](examples/scan-rows.json) | None | 3 |
| [scan-four.json](examples/scan-four.json) | Diagonal totals 4 | 1 |
| [scan-odd.json](examples/scan-odd.json) | Diagonal totals 3 | 0 |

The JSON files are inputs to the handbook’s query launcher. They are separate from command-line argument files. [Compare the recorded results](examples/scan-results.md).

## Project status

The example uses Pollyaxis 0.32.4. This introduction accompanies development of the public source distribution. No installer is included here.

[Website source](https://github.com/CotaExplore/pollyaxis_website)
