# Inside the older snapshots

These 18 distinct contents occur in the [compressed originals](../research/chatgpt/archive/originals/) and have no byte-identical file in the expanded ChatGPT tree. They include superseded versions and Python bytecode. Each row gives one member path, its full SHA-256 and every enclosing snapshot. All member paths start with `pi-plus-e/`. Snapshot numbers refer to `pi-plus-e (n).tar.gz`, where 0 means the unnumbered copy and 10b means `pi-plus-e (10).tar(1).gz`.

Member | Snapshot numbers | SHA-256
--- | --- | ---
`README.md` | 8 | `0030515017053e9f469fa0e5d1709d66cc419c17370701f56868c24c1af70047`
`README.md` | 10, 10b | `45b72b8bedb39290234f1f638861fa9874160297b8389a59133a9ee6a171447a`
`README.md` | 11 | `6248d85d7994dd4e34d19923e0935fc0b76a53b860ec6a9130666ead66b38575`
`README.md` | 7 | `9f1f00e555646f048e51e175653355b0c66cad550df16fe5f80bf40b0cb1044f`
`README.md` | 5 | `a40695375543363821767ad1066fa7fbebf6a11db5c4f1e1756cbb7b130a6646`
`README.md` | 0, 1, 2, 3, 4 | `a48e1c283aab2bd17647ed9afa2fae87afd95a3238da1e62ca912e682a88acd1`
`README.md` | 9 | `c0ef50d995e955f59c2aa4a48bfc02683c52b51740c66db21388929a9d0e13f2`
`README.md` | 6 | `f6a937e384ab5a00587d46759fe4e451fe256127a54c500c7e67fe80258159b9`
`Round10/NOTES.md` | 6 | `d4db6335380f458372c15a17481f1d8e6324794bd01a8bd21bd291f152451b4c`
`Round11/__pycache__/direct.cpython-313.pyc` | 7, 8, 9, 10, 10b, 11, 12 | `372dc60e8466484907670cc2f9e1561bdee14b135b600d481c9b3aff381973b3`
`Round11/__pycache__/moments.cpython-313.pyc` | 7, 8, 9, 10, 10b, 11, 12 | `60fcae9350ed456f4e8a6a08d758d0a8f98d077762588897de84611c6881132f`
`Round12/__pycache__/inst.cpython-313.pyc` | 8, 9, 10, 10b, 11, 12 | `3ddceb208b95b07c5fee8ed61db41e6c50b5db595e8a26132534b14fbde87da8`
`Round19/frontier.py` | 11 | `1f009394a59960d49a2cb4dd33f26125035b5e234e573d8b2065e85ff7ccc5b0`
`Round8/HANDOFF.md` | 5 | `241be84dbf053ed48c14f5ff390091d6f129c82aad20be2e5799fde026780a08`
`Round8/HANDOFF.md` | 7 | `2f240be0efccf480954c1213689b335d8b50a5061c6508ff2e4348ed0f24f048`
`Round8/HANDOFF.md` | 8 | `535d4676e2655b0810d33435722adfe49dc1e5523f2da6c6974e3cdd82a42662`
`Round8/HANDOFF.md` | 6 | `ff4701bde562e41185b88ef4390207971d89ff5d4ba30eae2cb84b416430f3f3`
`scripts/__pycache__/farey.cpython-313.pyc` | 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10b, 11, 12 | `fea8fa406aa7926058882effe15c183ec1e40a7ca41c64b0f1d0e21502e8fbb8`

Rebuild with `python checks/notebooks.py --write-index`. See the [technical history](two-notebooks.md) for the changes that mattered.
