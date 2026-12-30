# Pollyaxis standalone laboratory · Manual file saving

This working edition uses the Pollyaxis 0.32.4 engine, build 42. It adds manual file handling to the eight analysis stations. Atlas remains a reference.

## Start

Extract the whole folder. With Node.js 24.24.0 installed, open a terminal in the folder containing Laboratory.html and run

    node tools/serve-standalone.ts

Open http://127.0.0.1:8765/ in your browser. Leave the terminal open during use. Press Ctrl+C in the terminal to stop the service. This package includes the built browser application and the engine. No npm installation is needed to use it.

## Keep your work

Use Save file to download the current input. Open file reads UTF-8 source (.plyx or .pollyaxis) or JSON in a compatible station. Select Analyse input when ready.

You can switch between stations while the page is open. Reloading or closing the page discards unsaved edits. The laboratory does not save drafts in browser storage. It does not access or delete drafts from earlier editions.

Save result downloads the current analysis as JSON. Reports can include your input, so check them before sharing. They are records of a particular analysis. Editing an input invalidates the displayed result. Rerun to assess a restored file. The collective history and analysis results are not automatically restored.

The service listens on the loopback address only. No account or central database is required. Keep this address dedicated to the laboratory.

## Source

The accompanying UI changes are in src/components/lab/draft.tsx, shell.tsx, workbench.tsx and the eight analysis station components. The source files can be copied into a development copy of the Version 42 standalone laboratory and rebuilt with its original pinned toolchain. The source tree in this run package is a runtime subset, not the development archive.

## Third-party notices

The [browser component notices](THIRD-PARTY-NOTICES.txt) also appear in the source of Laboratory.html. The engine includes the [Unicode licence and copyright notice](src/lib/pollyaxis/unicode18-data/LICENSE.txt).
