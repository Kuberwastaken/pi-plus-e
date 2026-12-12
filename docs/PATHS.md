# Old path → new path

The repository was organised by round (`RoundN/`) until 13 Dec 2026, then regrouped by kind of work.
Every file was moved with `git mv` and is byte-identical to its original; `git log --follow <file>` shows its history.
Scripts and Lean comments still mention old paths in places; this table resolves them.

## Hunt

| Old | New |
|---|---|
| `Hunt/BRIEF.md` | `docs/briefs/hunt-brief.md` |
| `Hunt/R1_HermitePade.lean` | `lean/Criteria/R1_HermitePade.lean` |
| `Hunt/R2_Determinant.lean` | `lean/Criteria/R2_Determinant.lean` |
| `Hunt/R3_Rigidity.lean` | `lean/Pade/R3_Rigidity.lean` |
| `Hunt/R4_SameSign.lean` | `lean/Criteria/R4_SameSign.lean` |
| `Hunt/R5_Liouville.lean` | `lean/Transcendence/R5_Liouville.lean` |
| `Hunt/check.sh` | `tools/check.sh` |

## PiPlusE

| Old | New |
|---|---|
| `PiPlusE/Basic.lean` | `lean/PiPlusE/Basic.lean` |

## PiPlusE.lean

| Old | New |
|---|---|
| `PiPlusE.lean` | `lean/PiPlusE.lean` |

## README.md

| Old | New |
|---|---|
| `README.md` | `notes/Round00-01-original-readme.md` |

## SYNTHESIS.md

| Old | New |
|---|---|
| `SYNTHESIS.md` | `docs/SYNTHESIS.md` |

## lakefile.toml

| Old | New |
|---|---|
| `lakefile.toml` | `lean/lakefile.toml` |

## lean-toolchain

| Old | New |
|---|---|
| `lean-toolchain` | `lean/lean-toolchain` |

## scripts

| Old | New |
|---|---|
| `scripts/__pycache__/farey.cpython-313.pyc` | removed (compiled Python cache) |
| `scripts/farey.py` | `experiments/01-denominator-frontiers/ladder-witnesses/farey.py` |
| `scripts/gen_lean.py` | `experiments/01-denominator-frontiers/ladder-witnesses/gen_lean.py` |
| `scripts/piwitness.py` | `experiments/01-denominator-frontiers/ladder-witnesses/piwitness.py` |
| `scripts/wit_100.txt` | `experiments/01-denominator-frontiers/ladder-witnesses/wit_100.txt` |
| `scripts/wit_200.txt` | `experiments/01-denominator-frontiers/ladder-witnesses/wit_200.txt` |
| `scripts/wit_40.txt` | `experiments/01-denominator-frontiers/ladder-witnesses/wit_40.txt` |
| `scripts/wit_500.txt` | `experiments/01-denominator-frontiers/ladder-witnesses/wit_500.txt` |
| `scripts/wit_60.txt` | `experiments/01-denominator-frontiers/ladder-witnesses/wit_60.txt` |

## Round2

| Old | New |
|---|---|
| `Round2/M2_SeqDet.lean` | `lean/Criteria/M2_SeqDet.lean` |
| `Round2/M3_Reflection.lean` | `lean/Criteria/M3_Reflection.lean` |
| `Round2/M5_GapQuarter.lean` | `lean/Pade/M5_GapQuarter.lean` |
| `Round2/REPORTS.md` | `notes/Round02.md` |

## Round3

| Old | New |
|---|---|
| `Round3/NOTES.md` | `notes/Round03.md` |
| `Round3/mixdet.py` | `experiments/02-mixed-pade-and-determinants/Round03-mixed-determinant/mixdet.py` |
| `Round3/t1.py` | `experiments/02-mixed-pade-and-determinants/Round03-mixed-determinant/t1.py` |

## Round4

| Old | New |
|---|---|
| `Round4/NOTES.md` | `notes/Round04.md` |
| `Round4/fcheck.py` | `experiments/02-mixed-pade-and-determinants/Round04-type-I-forms/fcheck.py` |
| `Round4/typeI.py` | `experiments/02-mixed-pade-and-determinants/Round04-type-I-forms/typeI.py` |

## Round5

| Old | New |
|---|---|
| `Round5/NOTES.md` | `notes/Round05.md` |
| `Round5/grid.py` | `experiments/02-mixed-pade-and-determinants/Round05-degree-and-slack-grids/grid.py` |
| `Round5/slack.py` | `experiments/02-mixed-pade-and-determinants/Round05-degree-and-slack-grids/slack.py` |

## Round6

| Old | New |
|---|---|
| `Round6/NOTES.md` | `notes/Round06.md` |
| `Round6/output.txt` | `experiments/02-mixed-pade-and-determinants/Round06-pi-only-control/output.txt` |
| `Round6/r6.py` | `experiments/02-mixed-pade-and-determinants/Round06-pi-only-control/r6.py` |

## Round7

| Old | New |
|---|---|
| `Round7/LeadCoeff.lean` | `lean/Criteria/LeadCoeff.lean` |
| `Round7/NOTES.md` | `notes/Round07.md` |
| `Round7/mine.py` | `experiments/04-criteria-and-pattern-hunts/Round07-pattern-hunt/mine.py` |
| `Round7/mine_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round07-pattern-hunt/mine_output.txt` |

## Round8

| Old | New |
|---|---|
| `Round8/ERRATA.md` | `docs/ERRATA-rounds-6-7.md` |
| `Round8/HANDOFF.md` | `docs/HANDOFF.md` |
| `Round8/R8.lean` | `lean/Criteria/R8.lean` |
| `Round8/audit1.py` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/audit1.py` |
| `Round8/audit1_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/audit1_output.txt` |
| `Round8/audit2.py` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/audit2.py` |
| `Round8/audit2_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/audit2_output.txt` |
| `Round8/elimit.py` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/elimit.py` |
| `Round8/elimit_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/elimit_output.txt` |
| `Round8/eratio.py` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/eratio.py` |
| `Round8/eratio_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/eratio_output.txt` |
| `Round8/shift.py` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/shift.py` |
| `Round8/shift_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round08-independent-audit/shift_output.txt` |

## Round9

| Old | New |
|---|---|
| `Round9/Digits.lean` | `lean/Criteria/Digits.lean` |
| `Round9/NOTES.md` | `notes/Round09.md` |
| `Round9/elift.py` | `experiments/05-e-function-identities/Round09-identity-search/elift.py` |
| `Round9/elift_output.txt` | `experiments/05-e-function-identities/Round09-identity-search/elift_output.txt` |
| `Round9/padic.py` | `experiments/06-p-adic/Round09-3-adic-certificate/padic.py` |
| `Round9/padic_output.txt` | `experiments/06-p-adic/Round09-3-adic-certificate/padic_output.txt` |

## Round10

| Old | New |
|---|---|
| `Round10/NOTES.md` | `notes/Round10.md` |
| `Round10/ah.py` | `experiments/06-p-adic/Round10-artin-hasse/ah.py` |
| `Round10/ah_output.txt` | `experiments/06-p-adic/Round10-artin-hasse/ah_output.txt` |
| `Round10/aniso.py` | `experiments/02-mixed-pade-and-determinants/Round10-anisotropic-family-and-zero-count/aniso.py` |
| `Round10/aniso_output.txt` | `experiments/02-mixed-pade-and-determinants/Round10-anisotropic-family-and-zero-count/aniso_output.txt` |
| `Round10/count.py` | `experiments/02-mixed-pade-and-determinants/Round10-anisotropic-family-and-zero-count/count.py` |
| `Round10/count_output.txt` | `experiments/02-mixed-pade-and-determinants/Round10-anisotropic-family-and-zero-count/count_output.txt` |
| `Round10/elift2.py` | `experiments/05-e-function-identities/Round10-wider-identity-search/elift2.py` |
| `Round10/elift2_output.txt` | `experiments/05-e-function-identities/Round10-wider-identity-search/elift2_output.txt` |

## Round11

| Old | New |
|---|---|
| `Round11/NOTES.md` | `notes/Round11.md` |
| `Round11/__pycache__/direct.cpython-313.pyc` | removed (compiled Python cache) |
| `Round11/__pycache__/moments.cpython-313.pyc` | removed (compiled Python cache) |
| `Round11/direct.py` | `experiments/03-positive-kernel-certificates/Round11/direct.py` |
| `Round11/direct_output.txt` | `experiments/03-positive-kernel-certificates/Round11/direct_output.txt` |
| `Round11/moments.py` | `experiments/03-positive-kernel-certificates/Round11/moments.py` |
| `Round11/moments_output.txt` | `experiments/03-positive-kernel-certificates/Round11/moments_output.txt` |
| `Round11/probe.py` | `experiments/03-positive-kernel-certificates/Round11/probe.py` |
| `Round11/probe_output.txt` | `experiments/03-positive-kernel-certificates/Round11/probe_output.txt` |
| `Round11/search.py` | `experiments/03-positive-kernel-certificates/Round11/search.py` |
| `Round11/search_output.txt` | `experiments/03-positive-kernel-certificates/Round11/search_output.txt` |

## Round12

| Old | New |
|---|---|
| `Round12/NOTES.md` | `notes/Round12.md` |
| `Round12/PositiveKernel.lean` | removed (byte-identical copy of `Round13/PositiveKernel.lean`) |
| `Round12/__pycache__/inst.cpython-313.pyc` | removed (compiled Python cache) |
| `Round12/even_search.py` | `experiments/03-positive-kernel-certificates/Round12/even_search.py` |
| `Round12/even_search2.py` | `experiments/03-positive-kernel-certificates/Round12/even_search2.py` |
| `Round12/inst.py` | `experiments/03-positive-kernel-certificates/Round12/inst.py` |
| `Round12/inst2.py` | `experiments/03-positive-kernel-certificates/Round12/inst2.py` |
| `Round12/inst2_output.txt` | `experiments/03-positive-kernel-certificates/Round12/inst2_output.txt` |
| `Round12/instances2.json` | `experiments/03-positive-kernel-certificates/Round12/instances2.json` |
| `Round12/siegel.py` | `experiments/03-positive-kernel-certificates/Round12/siegel.py` |
| `Round12/siegel2.py` | `experiments/03-positive-kernel-certificates/Round12/siegel2.py` |
| `Round12/siegel2_output.txt` | `experiments/03-positive-kernel-certificates/Round12/siegel2_output.txt` |

## Round13

| Old | New |
|---|---|
| `Round13/NOTES.md` | `notes/Round13.md` |
| `Round13/PositiveKernel.lean` | `lean/PositiveKernel/PositiveKernel.lean` |
| `Round13/free.py` | `experiments/03-positive-kernel-certificates/Round13/free.py` |
| `Round13/free_instances.json` | `experiments/03-positive-kernel-certificates/Round13/free_instances.json` |
| `Round13/free_output.txt` | `experiments/03-positive-kernel-certificates/Round13/free_output.txt` |
| `Round13/free_search.py` | `experiments/03-positive-kernel-certificates/Round13/free_search.py` |
| `Round13/free_search_output.txt` | `experiments/03-positive-kernel-certificates/Round13/free_search_output.txt` |
| `Round13/verify_frob.py` | `experiments/03-positive-kernel-certificates/Round13/verify_frob.py` |
| `Round13/verify_frob_output.txt` | `experiments/03-positive-kernel-certificates/Round13/verify_frob_output.txt` |

## Round14

| Old | New |
|---|---|
| `Round14/Cone.lean` | `lean/PositiveKernel/Cone.lean` |
| `Round14/NOTES.md` | `notes/Round14.md` |
| `Round14/compare.py` | `experiments/03-positive-kernel-certificates/Round14/compare.py` |
| `Round14/compare_output.txt` | `experiments/03-positive-kernel-certificates/Round14/compare_output.txt` |
| `Round14/consts.txt` | `experiments/03-positive-kernel-certificates/Round14/consts.txt` |
| `Round14/predict.py` | `experiments/03-positive-kernel-certificates/Round14/predict.py` |
| `Round14/predict_output.txt` | `experiments/03-positive-kernel-certificates/Round14/predict_output.txt` |
| `Round14/rec.c` | `experiments/03-positive-kernel-certificates/Round14/rec.c` |
| `Round14/rec_free.txt` | `experiments/03-positive-kernel-certificates/Round14/rec_free.txt` |
| `Round14/rec_gamma0.txt` | `experiments/03-positive-kernel-certificates/Round14/rec_gamma0.txt` |
| `Round14/verify.py` | `experiments/03-positive-kernel-certificates/Round14/verify.py` |
| `Round14/verify_output.txt` | `experiments/03-positive-kernel-certificates/Round14/verify_output.txt` |

## Round15

| Old | New |
|---|---|
| `Round15/COMMON.md` | `docs/briefs/round15-common-brief.md` |
| `Round15/NOTES.md` | `notes/Round15.md` |
| `Round15/TwoKernel.lean` | `lean/PositiveKernel/TwoKernel.lean` |
| `Round15/audit/NOTES.md` | `notes/Round15-audit.md` |
| `Round15/audit/cheb.py` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/cheb.py` |
| `Round15/audit/cheb_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/cheb_out.txt` |
| `Round15/audit/compact.py` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/compact.py` |
| `Round15/audit/compact_k64.txt` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/compact_k64.txt` |
| `Round15/audit/compact_out_big.txt` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/compact_out_big.txt` |
| `Round15/audit/ctable.py` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/ctable.py` |
| `Round15/audit/k32check.py` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/k32check.py` |
| `Round15/audit/lemmas.py` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/lemmas.py` |
| `Round15/audit/lemmas2.py` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/lemmas2.py` |
| `Round15/audit/rawhp.py` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/rawhp.py` |
| `Round15/audit/rawhp_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-audit-of-outside-certificates/rawhp_out.txt` |
| `Round15/chatgpt_two_kernel_certificates.json` | `experiments/03-positive-kernel-certificates/Round15-two-kernel/chatgpt_two_kernel_certificates.json` |
| `Round15/explicit/NOTES.md` | `notes/Round15-explicit.md` |
| `Round15/explicit/SameSide.lean` | `lean/PositiveKernel/SameSide.lean` |
| `Round15/explicit/baseline.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/baseline.py` |
| `Round15/explicit/baseline_long.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/baseline_long.txt` |
| `Round15/explicit/baseline_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/baseline_out.txt` |
| `Round15/explicit/contour.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/contour.py` |
| `Round15/explicit/contour_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/contour_out.txt` |
| `Round15/explicit/core.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/core.py` |
| `Round15/explicit/freemult.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/freemult.py` |
| `Round15/explicit/freemult_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/freemult_out.txt` |
| `Round15/explicit/generic.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/generic.py` |
| `Round15/explicit/generic_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/generic_out.txt` |
| `Round15/explicit/kernels.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/kernels.py` |
| `Round15/explicit/kernels_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/kernels_out.txt` |
| `Round15/explicit/lemmaB.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/lemmaB.py` |
| `Round15/explicit/lemmaB_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/lemmaB_out.txt` |
| `Round15/explicit/pik.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/pik.py` |
| `Round15/explicit/product.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/product.py` |
| `Round15/explicit/product_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/product_out.txt` |
| `Round15/explicit/rigid.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/rigid.py` |
| `Round15/explicit/rigid_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/rigid_out.txt` |
| `Round15/explicit/rigidc.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/rigidc.py` |
| `Round15/explicit/rigidc_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/rigidc_out.txt` |
| `Round15/explicit/task4.py` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/task4.py` |
| `Round15/explicit/task4_out.txt` | `experiments/02-mixed-pade-and-determinants/Round15-explicit-families/task4_out.txt` |
| `Round15/lift/NOTES.md` | `notes/Round15-lift.md` |
| `Round15/lift/TwoKernelLift.lean` | `lean/PositiveKernel/TwoKernelLift.lean` |
| `Round15/limit/Limit.lean` | `lean/Criteria/Limit.lean` |
| `Round15/limit/NOTES.md` | `notes/Round15-limit.md` |
| `Round15/limit/dual.py` | `experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/dual.py` |
| `Round15/limit/dual_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/dual_output.txt` |
| `Round15/limit/families.py` | `experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/families.py` |
| `Round15/limit/primal.py` | `experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/primal.py` |
| `Round15/limit/primal_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/primal_output.txt` |
| `Round15/limit/structure.py` | `experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/structure.py` |
| `Round15/limit/structure_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round15-limit-point-families/structure_output.txt` |
| `Round15/verify_tk.py` | `experiments/03-positive-kernel-certificates/Round15-two-kernel/verify_tk.py` |

## Round16_17

| Old | New |
|---|---|
| `Round16_17/NOTES.md` | `notes/Round16-17.md` |
| `Round16_17/gauss.py` | `experiments/05-e-function-identities/Round16-17-fischler-rivoal-morphism/gauss.py` |
| `Round16_17/gauss_output.txt` | `experiments/05-e-function-identities/Round16-17-fischler-rivoal-morphism/gauss_output.txt` |

## Round18

| Old | New |
|---|---|
| `Round18/NOTES.md` | `notes/Round18.md` |
| `Round18/check18.py` | `experiments/05-e-function-identities/Round18-gaussian-lifting/check18.py` |
| `Round18/check18_output.txt` | `experiments/05-e-function-identities/Round18-gaussian-lifting/check18_output.txt` |

## Round19

| Old | New |
|---|---|
| `Round19/HeightIndep_500.lean` | `lean/Bounds/HeightIndep_500.lean` |
| `Round19/farey.py` | `experiments/01-denominator-frontiers/Round19-height-independence/farey.py` |
| `Round19/frontier.py` | `experiments/01-denominator-frontiers/Round19-height-independence/frontier.py` |
| `Round19/gen_height.py` | `experiments/01-denominator-frontiers/Round19-height-independence/gen_height.py` |

## Round20

| Old | New |
|---|---|
| `Round20/NOTES.md` | `notes/Round20.md` |
| `Round20/dyn.py` | `experiments/08-dynamics-and-continued-fraction-of-pi/Round20-hurwitz-structure/dyn.py` |
| `Round20/dyn_output.txt` | `experiments/08-dynamics-and-continued-fraction-of-pi/Round20-hurwitz-structure/dyn_output.txt` |
| `Round20/hurwitz.py` | `experiments/08-dynamics-and-continued-fraction-of-pi/Round20-hurwitz-structure/hurwitz.py` |
| `Round20/hurwitz_output.txt` | `experiments/08-dynamics-and-continued-fraction-of-pi/Round20-hurwitz-structure/hurwitz_output.txt` |

## Round21

| Old | New |
|---|---|
| `Round21/NOTES.md` | `notes/Round21.md` |
| `Round21/Pade.lean` | `lean/Pade/Pade.lean` |
| `Round21/pade_num.py` | `experiments/04-criteria-and-pattern-hunts/Round21-pade-inheritance/pade_num.py` |
| `Round21/pade_num_output.txt` | `experiments/04-criteria-and-pattern-hunts/Round21-pade-inheritance/pade_num_output.txt` |

## Round22

| Old | New |
|---|---|
| `Round22/Dichotomy.lean` | `lean/Transcendence/Dichotomy.lean` |
| `Round22/NOTES.md` | `notes/Round22.md` |
| `Round22/ZeroOne.lean` | `lean/Pade/ZeroOne.lean` |
| `Round22/frontier2.py` | `experiments/01-denominator-frontiers/Round22-relation-frontier/frontier2.py` |
| `Round22/gen_targets.py` | `experiments/07-recurrence-and-continued-fraction-searches/Round22-polynomial-continued-fractions/gen_targets.py` |
| `Round22/hits2_0.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round22-polynomial-continued-fractions/hits2_0.txt` |
| `Round22/hits2_1.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round22-polynomial-continued-fractions/hits2_1.txt` |
| `Round22/log2_0.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round22-polynomial-continued-fractions/log2_0.txt` |
| `Round22/log2_1.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round22-polynomial-continued-fractions/log2_1.txt` |
| `Round22/pcf.c` | `experiments/07-recurrence-and-continued-fraction-searches/Round22-polynomial-continued-fractions/pcf.c` |

## Round23

| Old | New |
|---|---|
| `Round23/AlgIndep.lean` | `lean/Transcendence/AlgIndep.lean` |
| `Round23/Hermite.lean` | `lean/Transcendence/Hermite.lean` |
| `Round23/NOTES.md` | `notes/Round23.md` |
| `Round23/algfront.py` | `experiments/01-denominator-frontiers/Round23-polynomial-relation-frontier/algfront.py` |
| `Round23/algfront_out.txt` | `experiments/01-denominator-frontiers/Round23-polynomial-relation-frontier/algfront_out.txt` |
| `Round23/audit.py` | `experiments/02-mixed-pade-and-determinants/Round23-interpolation-determinant-audit/audit.py` |
| `Round23/audit_out.txt` | `experiments/02-mixed-pade-and-determinants/Round23-interpolation-determinant-audit/audit_out.txt` |
| `Round23/supply.py` | `experiments/02-mixed-pade-and-determinants/Round23-interpolation-determinant-audit/supply.py` |
| `Round23/supply_out.txt` | `experiments/02-mixed-pade-and-determinants/Round23-interpolation-determinant-audit/supply_out.txt` |

## Round24

| Old | New |
|---|---|
| `Round24/NOTES.md` | `notes/Round24.md` |
| `Round24/det/baseline.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/baseline.py` |
| `Round24/det/baseline_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/baseline_out.txt` |
| `Round24/det/catalan_margin.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/catalan_margin.py` |
| `Round24/det/catalan_margin_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/catalan_margin_out.txt` |
| `Round24/det/common.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/common.py` |
| `Round24/det/designA.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designA.py` |
| `Round24/det/designA_a4_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designA_a4_out.txt` |
| `Round24/det/designA_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designA_out.txt` |
| `Round24/det/designB.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB.py` |
| `Round24/det/designB_ebg_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_ebg_out.txt` |
| `Round24/det/designB_ebgb_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_ebgb_out.txt` |
| `Round24/det/designB_ee_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_ee_out.txt` |
| `Round24/det/designB_eem_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_eem_out.txt` |
| `Round24/det/designB_eg_d1_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_eg_d1_out.txt` |
| `Round24/det/designB_eg_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_eg_out.txt` |
| `Round24/det/designB_eg_split34_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_eg_split34_out.txt` |
| `Round24/det/designB_gg_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designB_gg_out.txt` |
| `Round24/det/designC.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designC.py` |
| `Round24/det/designC_v0_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designC_v0_out.txt` |
| `Round24/det/designC_v1_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designC_v1_out.txt` |
| `Round24/det/designC_v2_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designC_v2_out.txt` |
| `Round24/det/designD.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designD.py` |
| `Round24/det/designD_14_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designD_14_out.txt` |
| `Round24/det/designD_nn_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/designD_nn_out.txt` |
| `Round24/det/eig_check.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/eig_check.py` |
| `Round24/det/eig_check_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/eig_check_out.txt` |
| `Round24/det/factor_check.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/factor_check.py` |
| `Round24/det/factor_check_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/factor_check_out.txt` |
| `Round24/det/scale.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/scale.py` |
| `Round24/det/scale_EE_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/scale_EE_out.txt` |
| `Round24/det/scale_big_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/scale_big_out.txt` |
| `Round24/det/scale_gl_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/scale_gl_out.txt` |
| `Round24/det/scale_more_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/scale_more_out.txt` |
| `Round24/det/scale_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/scale_out.txt` |
| `Round24/det/spectrum.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/spectrum.py` |
| `Round24/det/spectrum_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/spectrum_out.txt` |
| `Round24/det/verify_identity.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/verify_identity.py` |
| `Round24/det/verify_identity_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/det/verify_identity_out.txt` |
| `Round24/lit/check_identities.py` | `experiments/05-e-function-identities/Round24-literature-identities/check_identities.py` |
| `Round24/mine/dblorth.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/recheck/dblorth.py` |
| `Round24/mine/recheck.py` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/recheck/recheck.py` |
| `Round24/mine/recheck_out.txt` | `experiments/02-mixed-pade-and-determinants/Round24-catalan-type-determinants/recheck/recheck_out.txt` |

## Round25

| Old | New |
|---|---|
| `Round25/BakerDichotomy.lean` | `lean/Transcendence/BakerDichotomy.lean` |
| `Round25/NOTES.md` | `notes/Round25.md` |
| `Round25/gen_targets.py` | `experiments/07-recurrence-and-continued-fraction-searches/Round25-factorial-rate-continued-fractions/gen_targets.py` |
| `Round25/hits_all.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round25-factorial-rate-continued-fractions/hits_all.txt` |
| `Round25/log_0.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round25-factorial-rate-continued-fractions/log_0.txt` |
| `Round25/log_1.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round25-factorial-rate-continued-fractions/log_1.txt` |
| `Round25/pcf2.c` | `experiments/07-recurrence-and-continued-fraction-searches/Round25-factorial-rate-continued-fractions/pcf2.c` |
| `Round25/runall.sh` | `experiments/07-recurrence-and-continued-fraction-searches/Round25-factorial-rate-continued-fractions/runall.sh` |

## Round26

| Old | New |
|---|---|
| `Round26/NOTES.md` | `notes/Round26.md` |
| `Round26/OneDim.lean` | `lean/Transcendence/OneDim.lean` |
| `Round26/evalues.py` | `experiments/05-e-function-identities/Round26-e-value-relation-lattices/evalues.py` |
| `Round26/evalues_out.txt` | `experiments/05-e-function-identities/Round26-e-value-relation-lattices/evalues_out.txt` |
| `Round26/rec3.c` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/rec3.c` |
| `Round26/rec3_hits_all.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/rec3_hits_all.txt` |
| `Round26/rec3_log.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/rec3_log.txt` |
| `Round26/run3.sh` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/run3.sh` |
| `Round26/run3b.sh` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/run3b.sh` |
| `Round26/run3c.sh` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/run3c.sh` |
| `Round26/stokes2.py` | `experiments/05-e-function-identities/Round26-e-value-relation-lattices/stokes2.py` |
| `Round26/stokes2_out.txt` | `experiments/05-e-function-identities/Round26-e-value-relation-lattices/stokes2_out.txt` |
| `Round26/stokes_full.txt` | `experiments/05-e-function-identities/Round26-e-value-relation-lattices/stokes_full.txt` |
| `Round26/stokes_scan.py` | `experiments/05-e-function-identities/Round26-e-value-relation-lattices/stokes_scan.py` |
| `Round26/verify_ctrl.py` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/verify_ctrl.py` |
| `Round26/verify_ctrl_out.txt` | `experiments/07-recurrence-and-continued-fraction-searches/Round26-four-term-recurrences/verify_ctrl_out.txt` |
