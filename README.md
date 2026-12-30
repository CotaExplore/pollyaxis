# Pollyaxis

Pollyaxis is an open-source, general-purpose nonlinear programming language. You describe how the parts of a programme depend on one another. The engine uses those relationships to work out which calculations can proceed and which have to wait.

[Technical specification 0.32.4](specification/technical-specification.md) · [Handbook examples](examples/README.md) · [Laboratory](laboratory/README.md) · [Licences](LICENSE.md) · [Security reporting](SECURITY.md)

The engine and command line use Apache 2.0. Original manual prose uses CC BY 4.0. Original teaching examples and their supporting files use MIT-0. See the [licence scope and exclusions](LICENSE.md). This development snapshot has no supported installer.

## Run Pollyaxis from source

Use Node.js 24.24.0, the version used for these examples. You need no npm packages. From a terminal with Git installed, run

```sh
git clone https://github.com/CotaExplore/pollyaxis.git
cd pollyaxis
node cli.mjs --version
node cli.mjs check examples/hello.plyx
node cli.mjs run examples/hello.plyx
node cli.mjs run examples/twice.plyx
```

You should see `Hello, Pollyaxis!` and then `42`. In the handbook, substitute `node cli.mjs` for the installed command `pollyaxis` and include the path to each file. If you work inside the examples directory, use `node ../cli.mjs`.

## Run the laboratory

With Node.js 24.24.0, run the following from the repository root and open [the local laboratory](http://127.0.0.1:8765/).

```sh
node laboratory/tools/serve-standalone.ts
```

Use **Save file** to keep your work before reloading or closing the page. Use **Open file** to continue later. [Laboratory instructions](laboratory/README.md)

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

From the repository root, run `node cli.mjs run examples/twice.plyx`. The result is `42`. Although the answer appears first in the file, it depends on the value of `seed`. Move the seed declaration above the answer and run it again. You still get 42. Change the seed to 22 and you get 44.

## When neither change can come first

Suppose two people exchange seats at a sold-out concert. Updating either ticket on its own would give two people the same seat. Pollyaxis lets a programme present both assignments as one proposal. The engine can assess the whole exchange against the seating rule before either ticket changes.

The programmer specifies what belongs together and which rules apply. When a problem really does require a sequence, the programme can express that order too.

Try both files from the examples directory. The check in [exchange.plyx](examples/exchange.plyx) passes. In [partial.plyx](examples/partial.plyx) both tickets name seat B, so the check fails with `E_MATH_REFUTED`. These programmes test the assignments without issuing tickets.

```sh
node ../cli.mjs check exchange.plyx
node ../cli.mjs check partial.plyx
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

From the repository root, run

```sh
cd examples
node query.mjs scan-rows.json
node query.mjs scan-four.json
node query.mjs scan-odd.json
cd ..
```

## Check the implementation

Run `node tools/verify.mjs` to check the grammar, version, two starter programmes, both seating checks and the three queries. To commit the seat exchange in memory, run `node examples/collective/seats.ts`. For a three-way rota change, run `node examples/collective/rota-demo.ts`. [Explore the other exercises](examples/README.md).

This is the source distribution of the Pollyaxis 0.32.4 engine, build 42, with source profile 0.32.1. The [grammar](specification/source-profile.ebnf) is the identical K.4 text from both documents. The [generator](tools/generate-grammar.mjs) checks its digest and reproduces the engine’s grammar tables. Run `node tools/generate-grammar.mjs --check` to compare them without writing files. The original document hashes in the generated metadata identify the inputs used for Build 42.

[Language engine](src/lib/pollyaxis) · [Command line](cli.mjs) · [Website and handbook source](https://github.com/CotaExplore/pollyaxis_website) · [Report a reproducible bug](https://github.com/CotaExplore/pollyaxis/issues)

For a bug report, include the version, a minimal programme, the command, the expected result and the actual result. Remove personal data and credentials. Follow the [private reporting instructions](SECURITY.md) for a suspected security problem.

[Research behind Pollyaxis](research/README.md) · [References by specification section](specification/README.md)

## Attribution

Pollyaxis by CotaExplore. See [licences and credits](LICENSING.md) for the language, documentation, examples and [laboratory components](laboratory/THIRD-PARTY-NOTICES.txt). Unicode 18 data and the derived confusables table are accompanied by the [Unicode licence and copyright notice](src/lib/pollyaxis/unicode18-data/LICENSE.txt). [Data manifest](src/lib/pollyaxis/unicode18-data/manifest.json) · [Table provenance](src/lib/pollyaxis/unicode18-data/confusables-extracted-manifest.json).
