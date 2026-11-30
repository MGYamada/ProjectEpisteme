# alg-d coverage report

**Environment:** Lean v4.35.0 · mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`

This report counts the rows of the [alg-d ledgers](ledger/algd/) against the [source index](algd-source-index.md). The supplementary note KANSHORT is reported in its own rows and does not count toward the Chapter 0–2 totals. The tables between the `GENERATED` markers are written by `python3 checks/ledger.py --write`. The **Ledger checks** CI job fails when they do not match the ledgers, so do not edit them by hand. The definitions follow the [Category strategy](Project_Episteme_Category_Strategy.md#6-ledger-and-verification-rules):

- **Mapped** means an item has a ledger row.
- **Verified** means all of the following: the row's status is `existing`, `bridged`, or `new-proved`; it names a Lean declaration; `lake build` succeeds; the axiom audit passes; and the statement has been reviewed against the source.

`unreviewed` rows are mapped but not verified. The mathlib candidates in those rows were checked to exist (`#check` on every cited name under the pin), but they have not been matched against the source statement.

## Summary

<!-- BEGIN GENERATED: summary -->
| Scope | PDFs cataloged | Numbers 1..max with a row | Ledger rows | Verified | Exercises cataloged |
| --- | --- | --- | --- | --- | --- |
| Chapter 0 | 8 / 8 | 120 / 120 | 189 | 183 | 2 |
| Chapter 1 | 5 / 5 | 121 / 121 | 175 | 161 | 0 |
| Chapter 2 | 10 / 10 | 203 / 203 | 349 | 334 | 0 |
| **Chapters 0–2** | **23 / 23** | **444 / 444** | **713** | **678** | **2** |

Verified main-text items: **676** (425 numbered items and 251 definitions or prose claims). Exercises cataloged: **2** (2 verified).

Supplementary documents are outside the Chapter 0–2 totals above:

| Scope | PDFs cataloged | Numbers 1..max with a row | Ledger rows | Verified | Exercises cataloged |
| --- | --- | --- | --- | --- | --- |
| Supplementary | 1 / 1 | 29 / 29 | 66 | 60 | 0 |
<!-- END GENERATED: summary -->

The two Chapter 0 exercises are ALGD-C0-CDIAG-E01 and -E02. Both are verified. They count as exercises, not as main-text items.

For the proof route for each blocked item, and for the proofs completed since the first review, see the [remaining Category proofs](Project_Episteme_Category_Strategy.md#11-remaining-category-proofs).

## By document

Numbered counts the numbers 1..max, split into statements and labelled displays (equations). D, R, and E count the unnumbered definitions, prose claims, and exercises. The status columns count rows.

<!-- BEGIN GENERATED: by-document -->
| Ledger | Rows | Numbered (items + equations) | D | R | E | unreviewed | existing | bridged | new-proved | blocked | non-propositional | Verified |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [C0-CDIAG](ledger/algd/C0-CDIAG.md) | 9 | 3 (1 + 2) | 3 | 1 | 2 | 0 | 0 | 1 | 7 | 0 | 1 | 8 |
| [C0-CONSTR](ledger/algd/C0-CONSTR.md) | 19 | 12 (12 + 0) | 7 | 0 | 0 | 0 | 5 | 6 | 8 | 0 | 0 | 19 |
| [C0-DUAL](ledger/algd/C0-DUAL.md) | 29 | 20 (20 + 0) | 7 | 2 | 0 | 0 | 11 | 13 | 4 | 0 | 1 | 28 |
| [C0-EQUIV](ledger/algd/C0-EQUIV.md) | 30 | 20 (20 + 0) | 7 | 3 | 0 | 0 | 6 | 7 | 17 | 0 | 0 | 30 |
| [C0-FUNDGPD](ledger/algd/C0-FUNDGPD.md) | 22 | 11 (11 + 0) | 7 | 4 | 0 | 0 | 11 | 5 | 4 | 2 | 0 | 20 |
| [C0-INTRO](ledger/algd/C0-INTRO.md) | 44 | 32 (32 + 0) | 8 | 4 | 0 | 0 | 23 | 5 | 16 | 0 | 0 | 44 |
| [C0-SHEAF](ledger/algd/C0-SHEAF.md) | 13 | 8 (7 + 1) | 4 | 1 | 0 | 0 | 1 | 4 | 7 | 0 | 1 | 12 |
| [C0-UNIV](ledger/algd/C0-UNIV.md) | 23 | 14 (14 + 0) | 7 | 2 | 0 | 0 | 0 | 12 | 10 | 0 | 1 | 22 |
| **Chapter 0** | **189** | **120 (117 + 3)** | **50** | **17** | **2** | **0** | **57** | **53** | **73** | **2** | **4** | **183** |
| [C1-ADJOINT](ledger/algd/C1-ADJOINT.md) | 72 | 56 (55 + 1) | 9 | 7 | 0 | 0 | 26 | 19 | 25 | 1 | 1 | 70 |
| [C1-COMMA](ledger/algd/C1-COMMA.md) | 10 | 8 (8 + 0) | 2 | 0 | 0 | 0 | 3 | 2 | 4 | 0 | 1 | 9 |
| [C1-LIMIT](ledger/algd/C1-LIMIT.md) | 51 | 33 (30 + 3) | 14 | 4 | 0 | 0 | 12 | 17 | 14 | 0 | 8 | 43 |
| [C1-NAT](ledger/algd/C1-NAT.md) | 23 | 13 (13 + 0) | 8 | 2 | 0 | 0 | 11 | 6 | 5 | 0 | 1 | 22 |
| [C1-YONEDA](ledger/algd/C1-YONEDA.md) | 19 | 11 (9 + 2) | 5 | 3 | 0 | 0 | 12 | 4 | 1 | 0 | 2 | 17 |
| **Chapter 1** | **175** | **121 (115 + 6)** | **38** | **16** | **0** | **0** | **64** | **48** | **49** | **1** | **13** | **161** |
| [C2-AFT](ledger/algd/C2-AFT.md) | 36 | 24 (23 + 1) | 11 | 1 | 0 | 0 | 4 | 16 | 15 | 0 | 1 | 35 |
| [C2-COYONEDA](ledger/algd/C2-COYONEDA.md) | 6 | 2 (2 + 0) | 0 | 4 | 0 | 0 | 1 | 2 | 3 | 0 | 0 | 6 |
| [C2-END](ledger/algd/C2-END.md) | 21 | 9 (9 + 0) | 6 | 6 | 0 | 0 | 2 | 6 | 13 | 0 | 0 | 21 |
| [C2-FILTERED](ledger/algd/C2-FILTERED.md) | 27 | 15 (15 + 0) | 9 | 3 | 0 | 0 | 6 | 9 | 9 | 0 | 3 | 24 |
| [C2-ISBELL](ledger/algd/C2-ISBELL.md) | 9 | 3 (3 + 0) | 2 | 4 | 0 | 0 | 0 | 2 | 7 | 0 | 0 | 9 |
| [C2-KAN](ledger/algd/C2-KAN.md) | 72 | 55 (47 + 8) | 12 | 5 | 0 | 0 | 23 | 11 | 31 | 0 | 7 | 65 |
| [C2-LOG](ledger/algd/C2-LOG.md) | 14 | 8 (8 + 0) | 3 | 3 | 0 | 0 | 0 | 2 | 12 | 0 | 0 | 14 |
| [C2-PROF](ledger/algd/C2-PROF.md) | 40 | 13 (13 + 0) | 15 | 12 | 0 | 0 | 3 | 5 | 32 | 0 | 0 | 40 |
| [C2-SHEAF2](ledger/algd/C2-SHEAF2.md) | 45 | 24 (20 + 4) | 10 | 11 | 0 | 0 | 11 | 9 | 25 | 0 | 0 | 45 |
| [C2-SIMPLEX](ledger/algd/C2-SIMPLEX.md) | 79 | 50 (44 + 6) | 18 | 11 | 0 | 0 | 12 | 20 | 43 | 0 | 4 | 75 |
| **Chapter 2** | **349** | **203 (184 + 19)** | **86** | **60** | **0** | **0** | **62** | **82** | **190** | **0** | **15** | **334** |
| [SUP-KANSHORT](ledger/algd/SUP-KANSHORT.md) | 66 | 29 (28 + 1) | 28 | 9 | 0 | 0 | 31 | 19 | 10 | 0 | 6 | 60 |
| **Supplementary** | **66** | **29 (28 + 1)** | **28** | **9** | **0** | **0** | **31** | **19** | **10** | **0** | **6** | **60** |
<!-- END GENERATED: by-document -->

## Verified declarations

<!-- BEGIN GENERATED: verified -->
| Ledger ID | Lean declaration | Status |
| --- | --- | --- |
| ALGD-C0-CDIAG-D01 | `ProjectEpisteme.AlgD.CommDiagram.Diagram` | bridged |
| ALGD-C0-CDIAG-D02 | `ProjectEpisteme.AlgD.CommDiagram.IsCommutative` | new-proved |
| ALGD-C0-CDIAG-01 | `ProjectEpisteme.AlgD.CommDiagram.square_isCommutative_iff` | new-proved |
| ALGD-C0-CDIAG-R01 | `ProjectEpisteme.AlgD.CommDiagram.triangle_isCommutative_iff` | new-proved |
| ALGD-C0-CDIAG-02 | `ProjectEpisteme.AlgD.CommDiagram.hexagon_isCommutative_iff` | new-proved |
| ALGD-C0-CDIAG-03 | `ProjectEpisteme.AlgD.CommDiagram.right_square_commutes` | new-proved |
| ALGD-C0-CDIAG-E01 | `ProjectEpisteme.AlgD.CommDiagram.outer_boundary_commutes` | new-proved |
| ALGD-C0-CDIAG-E02 | `ProjectEpisteme.AlgD.CommDiagram.cube_commutes` | new-proved |
| ALGD-C0-CONSTR-D01 | `ProjectEpisteme.AlgD.Construction.product_category` | existing |
| ALGD-C0-CONSTR-01 | `ProjectEpisteme.AlgD.Construction.discrete_prod` | bridged |
| ALGD-C0-CONSTR-02 | `ProjectEpisteme.AlgD.Construction.singleObj_prod` | new-proved |
| ALGD-C0-CONSTR-03 | `ProjectEpisteme.AlgD.Construction.two_prod_two` | new-proved |
| ALGD-C0-CONSTR-D02 | `ProjectEpisteme.AlgD.Construction.projections` | existing |
| ALGD-C0-CONSTR-D03 | `ProjectEpisteme.AlgD.Construction.sum_category` | existing |
| ALGD-C0-CONSTR-04 | `ProjectEpisteme.AlgD.Construction.discrete_sum` | bridged |
| ALGD-C0-CONSTR-D04 | `ProjectEpisteme.AlgD.Construction.slice_category` | existing |
| ALGD-C0-CONSTR-D05 | `ProjectEpisteme.AlgD.Construction.coslice_category` | existing |
| ALGD-C0-CONSTR-05 | `ProjectEpisteme.AlgD.Construction.over_punit_isIso` | bridged |
| ALGD-C0-CONSTR-06 | `ProjectEpisteme.AlgD.Construction.commAlgCat_isIso_under` | bridged |
| ALGD-C0-CONSTR-07 | `ProjectEpisteme.AlgD.Construction.under_punit_isIso_pointedTopCat` | new-proved |
| ALGD-C0-CONSTR-D06 | `ProjectEpisteme.AlgD.Construction.subcategory` | new-proved |
| ALGD-C0-CONSTR-D07 | `ProjectEpisteme.AlgD.Construction.full_subcategory_iff` | new-proved |
| ALGD-C0-CONSTR-08 | `ProjectEpisteme.AlgD.Construction.inj_finSet_finInj` | new-proved |
| ALGD-C0-CONSTR-09 | `ProjectEpisteme.AlgD.Construction.commGrp_full_subcategory` | bridged |
| ALGD-C0-CONSTR-10 | `ProjectEpisteme.AlgD.Construction.discrete_subcategory` | new-proved |
| ALGD-C0-CONSTR-11 | `ProjectEpisteme.AlgD.Construction.subgroup_subcategory` | new-proved |
| ALGD-C0-CONSTR-12 | `ProjectEpisteme.AlgD.Construction.full_subcategory_of_objects` | bridged |
| ALGD-C0-DUAL-D01 | `ProjectEpisteme.AlgD.Duality.IsCoproduct` | bridged |
| ALGD-C0-DUAL-R01 | `ProjectEpisteme.AlgD.Duality.dual_iff` | new-proved |
| ALGD-C0-DUAL-D02 | `ProjectEpisteme.AlgD.Duality.IsInitialObj` | bridged |
| ALGD-C0-DUAL-D03 | `ProjectEpisteme.AlgD.Duality.IsPushoutOf` | bridged |
| ALGD-C0-DUAL-D04 | `ProjectEpisteme.AlgD.Duality.IsCoequalizerOf` | bridged |
| ALGD-C0-DUAL-01 | `ProjectEpisteme.AlgD.Duality.nonempty_iso_of_isCoproduct` | bridged |
| ALGD-C0-DUAL-02 | `ProjectEpisteme.AlgD.Duality.pushout_pasting` | bridged |
| ALGD-C0-DUAL-03 | `ProjectEpisteme.AlgD.Duality.has_pushouts` | bridged |
| ALGD-C0-DUAL-04 | `ProjectEpisteme.AlgD.Duality.types_examples` | new-proved |
| ALGD-C0-DUAL-05 | `ProjectEpisteme.AlgD.Duality.grp_examples` | bridged |
| ALGD-C0-DUAL-06 | `ProjectEpisteme.AlgD.Duality.ab_isCoproduct` | bridged |
| ALGD-C0-DUAL-07 | `ProjectEpisteme.AlgD.Duality.top_isCoproduct` | new-proved |
| ALGD-C0-DUAL-D05 | `ProjectEpisteme.AlgD.Duality.mono_iff` | existing |
| ALGD-C0-DUAL-D06 | `ProjectEpisteme.AlgD.Duality.epi_iff` | existing |
| ALGD-C0-DUAL-R02 | `ProjectEpisteme.AlgD.Duality.mono_iff_epi_op` | existing |
| ALGD-C0-DUAL-08 | `ProjectEpisteme.AlgD.Duality.types_mono_epi` | existing |
| ALGD-C0-DUAL-09 | `ProjectEpisteme.AlgD.Duality.intToRat_epi_not_surjective` | bridged |
| ALGD-C0-DUAL-10 | `ProjectEpisteme.AlgD.Duality.mono_epi_comp` | existing |
| ALGD-C0-DUAL-11 | `ProjectEpisteme.AlgD.Duality.mono_epi_of_isIso` | existing |
| ALGD-C0-DUAL-12 | `ProjectEpisteme.AlgD.Duality.intToRat_mono_epi_not_isIso` | new-proved |
| ALGD-C0-DUAL-13 | `ProjectEpisteme.AlgD.Duality.mono_from_terminal` | existing |
| ALGD-C0-DUAL-14 | `ProjectEpisteme.AlgD.Duality.mono_iff_isPullback'` | existing |
| ALGD-C0-DUAL-15 | `ProjectEpisteme.AlgD.Duality.mono_of_isPullback` | existing |
| ALGD-C0-DUAL-16 | `ProjectEpisteme.AlgD.Duality.mono_of_isEqualizer` | existing |
| ALGD-C0-DUAL-17 | `ProjectEpisteme.AlgD.Duality.epi_to_initial` | existing |
| ALGD-C0-DUAL-18 | `ProjectEpisteme.AlgD.Duality.epi_iff_isPushout'` | bridged |
| ALGD-C0-DUAL-19 | `ProjectEpisteme.AlgD.Duality.epi_of_isPushout` | bridged |
| ALGD-C0-DUAL-20 | `ProjectEpisteme.AlgD.Duality.epi_of_isCoequalizer` | bridged |
| ALGD-C0-EQUIV-D01 | `ProjectEpisteme.AlgD.CatEquivalence.natTrans_iff` | existing |
| ALGD-C0-EQUIV-D02 | `ProjectEpisteme.AlgD.CatEquivalence.natIso_iff` | bridged |
| ALGD-C0-EQUIV-01 | `ProjectEpisteme.AlgD.CatEquivalence.natTrans_iff_mulActionHom` | new-proved |
| ALGD-C0-EQUIV-02 | `ProjectEpisteme.AlgD.CatEquivalence.evalNatTrans_isIso` | new-proved |
| ALGD-C0-EQUIV-D03 | `ProjectEpisteme.AlgD.CatEquivalence.equivalence_iff` | bridged |
| ALGD-C0-EQUIV-03 | `ProjectEpisteme.AlgD.CatEquivalence.Gelfand.gelfand_naimark` | new-proved |
| ALGD-C0-EQUIV-D04 | `ProjectEpisteme.AlgD.CatEquivalence.functor_properties` | bridged |
| ALGD-C0-EQUIV-R01 | `ProjectEpisteme.AlgD.CatEquivalence.forget_grp_conservative_not_essInjective` | new-proved |
| ALGD-C0-EQUIV-04 | `ProjectEpisteme.AlgD.CatEquivalence.conservative_of_fullyFaithful` | existing |
| ALGD-C0-EQUIV-05 | `ProjectEpisteme.AlgD.CatEquivalence.essInjective_of_full_conservative` | new-proved |
| ALGD-C0-EQUIV-06 | `ProjectEpisteme.AlgD.CatEquivalence.essInjective_of_fullyFaithful` | new-proved |
| ALGD-C0-EQUIV-07 | `ProjectEpisteme.AlgD.CatEquivalence.comp_properties` | existing |
| ALGD-C0-EQUIV-08 | `ProjectEpisteme.AlgD.CatEquivalence.givesEquivalence_iff` | bridged |
| ALGD-C0-EQUIV-09 | `ProjectEpisteme.AlgD.CatEquivalence.equivalence_trans` | existing |
| ALGD-C0-EQUIV-10 | `ProjectEpisteme.AlgD.CatEquivalence.discrete_functor` | new-proved |
| ALGD-C0-EQUIV-11 | `ProjectEpisteme.AlgD.CatEquivalence.singleObj_functor` | new-proved |
| ALGD-C0-EQUIV-12 | `ProjectEpisteme.AlgD.CatEquivalence.preorder_equivalence` | bridged |
| ALGD-C0-EQUIV-13 | `ProjectEpisteme.AlgD.CatEquivalence.matFunctor_equivalence` | new-proved |
| ALGD-C0-EQUIV-14 | `ProjectEpisteme.AlgD.CatEquivalence.isoCat_iff` | bridged |
| ALGD-C0-EQUIV-15 | `ProjectEpisteme.AlgD.CatEquivalence.properties_of_natIso` | existing |
| ALGD-C0-EQUIV-D05 | `ProjectEpisteme.AlgD.CatEquivalence.inclusion_functor` | new-proved |
| ALGD-C0-EQUIV-R02 | `ProjectEpisteme.AlgD.CatEquivalence.inclusion_faithful_full_iff` | new-proved |
| ALGD-C0-EQUIV-16 | `ProjectEpisteme.AlgD.CatEquivalence.isEquivalence_ι` | bridged |
| ALGD-C0-EQUIV-D06 | `ProjectEpisteme.AlgD.CatEquivalence.skeletal_iff` | existing |
| ALGD-C0-EQUIV-D07 | `ProjectEpisteme.AlgD.CatEquivalence.IsSkeleton` | new-proved |
| ALGD-C0-EQUIV-R03 | `ProjectEpisteme.AlgD.CatEquivalence.equivalence_of_isSkeleton` | new-proved |
| ALGD-C0-EQUIV-17 | `ProjectEpisteme.AlgD.CatEquivalence.preorder_skeleton` | new-proved |
| ALGD-C0-EQUIV-18 | `ProjectEpisteme.AlgD.CatEquivalence.standardSpaces_skeleton` | new-proved |
| ALGD-C0-EQUIV-19 | `ProjectEpisteme.AlgD.CatEquivalence.skeleton_exists_unique` | new-proved |
| ALGD-C0-EQUIV-20 | `ProjectEpisteme.AlgD.CatEquivalence.equivalence_iff_skeleton_iso` | new-proved |
| ALGD-C0-FUNDGPD-D01 | `ProjectEpisteme.AlgD.FundGpd.path_iff` | existing |
| ALGD-C0-FUNDGPD-01 | `ProjectEpisteme.AlgD.FundGpd.refl_apply` | existing |
| ALGD-C0-FUNDGPD-02 | `ProjectEpisteme.AlgD.FundGpd.trans_apply` | existing |
| ALGD-C0-FUNDGPD-03 | `ProjectEpisteme.AlgD.FundGpd.symm_apply` | existing |
| ALGD-C0-FUNDGPD-D02 | `ProjectEpisteme.AlgD.FundGpd.homotopy_iff` | bridged |
| ALGD-C0-FUNDGPD-D03 | `ProjectEpisteme.AlgD.FundGpd.homotopic_iff` | existing |
| ALGD-C0-FUNDGPD-R01 | `ProjectEpisteme.AlgD.FundGpd.homotopic_equivalence` | existing |
| ALGD-C0-FUNDGPD-D04 | `ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoid_def` | bridged |
| ALGD-C0-FUNDGPD-D05 | `ProjectEpisteme.AlgD.FundGpd.isGroupoid_iff` | existing |
| ALGD-C0-FUNDGPD-04 | `ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoid_isGroupoid` | existing |
| ALGD-C0-FUNDGPD-R02 | `ProjectEpisteme.AlgD.FundGpd.map_functor` | existing |
| ALGD-C0-FUNDGPD-05 | `ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoid_functor` | bridged |
| ALGD-C0-FUNDGPD-D06 | `ProjectEpisteme.AlgD.FundGpd.GPD` | new-proved |
| ALGD-C0-FUNDGPD-R03 | `ProjectEpisteme.AlgD.FundGpd.fundamentalGroupoidGPD` | new-proved |
| ALGD-C0-FUNDGPD-D07 | `ProjectEpisteme.AlgD.FundGpd.pi1` | new-proved |
| ALGD-C0-FUNDGPD-R04 | `ProjectEpisteme.AlgD.FundGpd.single_monoid` | new-proved |
| ALGD-C0-FUNDGPD-06 | `ProjectEpisteme.AlgD.FundGpd.pi1_isGroupoid` | bridged |
| ALGD-C0-FUNDGPD-07 | `ProjectEpisteme.AlgD.FundGpd.conj_isIso` | bridged |
| ALGD-C0-FUNDGPD-08 | `ProjectEpisteme.AlgD.FundGpd.pi1_iso_of_path` | existing |
| ALGD-C0-FUNDGPD-09 | `ProjectEpisteme.AlgD.FundGpd.pi1_iso_of_pathConnected` | existing |
| ALGD-C0-INTRO-D01 | `ProjectEpisteme.AlgD.Intro.category_axioms` | bridged |
| ALGD-C0-INTRO-01 | `ProjectEpisteme.AlgD.Intro.set_category` | existing |
| ALGD-C0-INTRO-02 | `ProjectEpisteme.AlgD.Intro.grp_category` | existing |
| ALGD-C0-INTRO-03 | `ProjectEpisteme.AlgD.Intro.top_category` | existing |
| ALGD-C0-INTRO-D02 | `ProjectEpisteme.AlgD.Intro.functor_axioms` | existing |
| ALGD-C0-INTRO-04 | `ProjectEpisteme.AlgD.Intro.forget_grp` | existing |
| ALGD-C0-INTRO-D03 | `ProjectEpisteme.AlgD.Intro.isIso_iff` | existing |
| ALGD-C0-INTRO-R01 | `ProjectEpisteme.AlgD.Intro.inverse_unique` | new-proved |
| ALGD-C0-INTRO-D04 | `ProjectEpisteme.AlgD.Intro.inv_spec` | existing |
| ALGD-C0-INTRO-05 | `ProjectEpisteme.AlgD.Intro.set_isIso_iff` | existing |
| ALGD-C0-INTRO-06 | `ProjectEpisteme.AlgD.Intro.grp_isIso_iff` | existing |
| ALGD-C0-INTRO-07 | `ProjectEpisteme.AlgD.Intro.top_isIso_iff` | existing |
| ALGD-C0-INTRO-08 | `ProjectEpisteme.AlgD.Intro.functor_map_isIso` | existing |
| ALGD-C0-INTRO-09 | `ProjectEpisteme.AlgD.Intro.forget_grp_iso` | existing |
| ALGD-C0-INTRO-10 | `ProjectEpisteme.AlgD.Intro.pi1_functor` | new-proved |
| ALGD-C0-INTRO-11 | `ProjectEpisteme.AlgD.Intro.empty_category` | existing |
| ALGD-C0-INTRO-12 | `ProjectEpisteme.AlgD.Intro.punit_category` | existing |
| ALGD-C0-INTRO-13 | `ProjectEpisteme.AlgD.Intro.two_category` | existing |
| ALGD-C0-INTRO-14 | `ProjectEpisteme.AlgD.Intro.three_category` | existing |
| ALGD-C0-INTRO-15 | `ProjectEpisteme.AlgD.Intro.parallelPair_cospan` | existing |
| ALGD-C0-INTRO-16 | `ProjectEpisteme.AlgD.Intro.discrete_category` | existing |
| ALGD-C0-INTRO-17 | `ProjectEpisteme.AlgD.Intro.preorder_category` | new-proved |
| ALGD-C0-INTRO-18 | `ProjectEpisteme.AlgD.Intro.cat_category` | bridged |
| ALGD-C0-INTRO-D05 | `ProjectEpisteme.AlgD.Intro.cat_iso_iff` | bridged |
| ALGD-C0-INTRO-19 | `ProjectEpisteme.AlgD.Intro.fin_categories` | new-proved |
| ALGD-C0-INTRO-20 | `ProjectEpisteme.AlgD.Intro.monoid_category` | bridged |
| ALGD-C0-INTRO-D06 | `ProjectEpisteme.AlgD.Intro.locallySmall_iff` | existing |
| ALGD-C0-INTRO-R02 | `ProjectEpisteme.AlgD.Intro.monoid_isIso_iff` | new-proved |
| ALGD-C0-INTRO-21 | `ProjectEpisteme.AlgD.Intro.powersetFunctor` | new-proved |
| ALGD-C0-INTRO-22 | `ProjectEpisteme.AlgD.Intro.discreteFunctorEquiv` | new-proved |
| ALGD-C0-INTRO-23 | `ProjectEpisteme.AlgD.Intro.poset_functors` | existing |
| ALGD-C0-INTRO-24 | `ProjectEpisteme.AlgD.Intro.monoid_functors` | existing |
| ALGD-C0-INTRO-25 | `ProjectEpisteme.AlgD.Intro.functor_leftAction` | new-proved |
| ALGD-C0-INTRO-D07 | `ProjectEpisteme.AlgD.Intro.ContravariantFunctor` | new-proved |
| ALGD-C0-INTRO-26 | `ProjectEpisteme.AlgD.Intro.continuousFunctions` | new-proved |
| ALGD-C0-INTRO-27 | `ProjectEpisteme.AlgD.Intro.preimageFunctor` | new-proved |
| ALGD-C0-INTRO-D08 | `ProjectEpisteme.AlgD.Intro.opposite_category` | existing |
| ALGD-C0-INTRO-R03 | `ProjectEpisteme.AlgD.Intro.contravariantEquiv` | new-proved |
| ALGD-C0-INTRO-28 | `ProjectEpisteme.AlgD.Intro.orderDual_isIso` | bridged |
| ALGD-C0-INTRO-29 | `ProjectEpisteme.AlgD.Intro.natOpFunctorEquiv` | new-proved |
| ALGD-C0-INTRO-30 | `ProjectEpisteme.AlgD.Intro.singleObj_op_isIso` | new-proved |
| ALGD-C0-INTRO-31 | `ProjectEpisteme.AlgD.Intro.functor_rightAction` | new-proved |
| ALGD-C0-INTRO-32 | `ProjectEpisteme.AlgD.Intro.functor_op` | existing |
| ALGD-C0-INTRO-R04 | `ProjectEpisteme.AlgD.Intro.opposite_twice` | new-proved |
| ALGD-C0-SHEAF-D01 | `ProjectEpisteme.AlgD.TopSheaf.PresheafData` | new-proved |
| ALGD-C0-SHEAF-01 | `ProjectEpisteme.AlgD.TopSheaf.continuousPresheaf` | new-proved |
| ALGD-C0-SHEAF-02 | `ProjectEpisteme.AlgD.TopSheaf.constantPresheaf` | new-proved |
| ALGD-C0-SHEAF-03 | `ProjectEpisteme.AlgD.TopSheaf.smooth_presheaf` | bridged |
| ALGD-C0-SHEAF-04 | `ProjectEpisteme.AlgD.TopSheaf.belowPresheaf` | new-proved |
| ALGD-C0-SHEAF-R01 | `ProjectEpisteme.AlgD.TopSheaf.presheafData_functor` | new-proved |
| ALGD-C0-SHEAF-D03 | `ProjectEpisteme.AlgD.TopSheaf.PresheafOn` | existing |
| ALGD-C0-SHEAF-D04 | `ProjectEpisteme.AlgD.TopSheaf.IsSheafOf` | bridged |
| ALGD-C0-SHEAF-05 | `ProjectEpisteme.AlgD.TopSheaf.continuous_smooth_isSheaf` | bridged |
| ALGD-C0-SHEAF-06 | `ProjectEpisteme.AlgD.TopSheaf.constantPresheaf_not_isSheaf` | new-proved |
| ALGD-C0-SHEAF-07 | `ProjectEpisteme.AlgD.TopSheaf.diagram_seven` | new-proved |
| ALGD-C0-SHEAF-08 | `ProjectEpisteme.AlgD.TopSheaf.sheaf_conditions_iff_equalizer` | bridged |
| ALGD-C0-UNIV-D01 | `ProjectEpisteme.AlgD.Universality.IsProduct` | bridged |
| ALGD-C0-UNIV-01 | `ProjectEpisteme.AlgD.Universality.types_isProduct` | new-proved |
| ALGD-C0-UNIV-02 | `ProjectEpisteme.AlgD.Universality.grp_isProduct` | new-proved |
| ALGD-C0-UNIV-03 | `ProjectEpisteme.AlgD.Universality.top_isProduct` | new-proved |
| ALGD-C0-UNIV-04 | `ProjectEpisteme.AlgD.Universality.poset_isProduct` | new-proved |
| ALGD-C0-UNIV-05 | `ProjectEpisteme.AlgD.Universality.powerset_isProduct` | new-proved |
| ALGD-C0-UNIV-06 | `ProjectEpisteme.AlgD.Universality.nonempty_iso_of_isProduct` | new-proved |
| ALGD-C0-UNIV-D02 | `ProjectEpisteme.AlgD.Universality.chosen_product` | bridged |
| ALGD-C0-UNIV-D03 | `ProjectEpisteme.AlgD.Universality.IsTerminalObj` | bridged |
| ALGD-C0-UNIV-D04 | `ProjectEpisteme.AlgD.Universality.IsPullbackOf` | bridged |
| ALGD-C0-UNIV-D05 | `ProjectEpisteme.AlgD.Universality.IsEqualizerOf` | bridged |
| ALGD-C0-UNIV-R01 | `ProjectEpisteme.AlgD.Universality.unique_up_to_iso` | bridged |
| ALGD-C0-UNIV-07 | `ProjectEpisteme.AlgD.Universality.types_examples` | new-proved |
| ALGD-C0-UNIV-08 | `ProjectEpisteme.AlgD.Universality.ab_examples` | new-proved |
| ALGD-C0-UNIV-09 | `ProjectEpisteme.AlgD.Universality.pullback_pasting` | bridged |
| ALGD-C0-UNIV-D06 | `ProjectEpisteme.AlgD.Universality.has_iff` | bridged |
| ALGD-C0-UNIV-10 | `ProjectEpisteme.AlgD.Universality.isPullbackOf_of_isEqualizerOf` | new-proved |
| ALGD-C0-UNIV-11 | `ProjectEpisteme.AlgD.Universality.prod_right_functor` | bridged |
| ALGD-C0-UNIV-12 | `ProjectEpisteme.AlgD.Universality.IsProductFamily` | bridged |
| ALGD-C0-UNIV-13 | `ProjectEpisteme.AlgD.Universality.real_sequence_limit` | bridged |
| ALGD-C0-UNIV-14 | `ProjectEpisteme.AlgD.Universality.padic_limit` | new-proved |
| ALGD-C0-UNIV-R02 | `ProjectEpisteme.AlgD.Universality.forget_preserves_products` | bridged |
| ALGD-C1-ADJOINT-D01 | `ProjectEpisteme.AlgD.Adjoint.HomSetAdjunction` | bridged |
| ALGD-C1-ADJOINT-01 | `ProjectEpisteme.AlgD.Adjoint.square_iff` | existing |
| ALGD-C1-ADJOINT-02 | `ProjectEpisteme.AlgD.Adjoint.factor_iff` | bridged |
| ALGD-C1-ADJOINT-D03 | `ProjectEpisteme.AlgD.Adjoint.unit_app_eq` | existing |
| ALGD-C1-ADJOINT-03 | `ProjectEpisteme.AlgD.Adjoint.unit_universal` | bridged |
| ALGD-C1-ADJOINT-04 | `ProjectEpisteme.AlgD.Adjoint.universalArrow_exists_iff` | new-proved |
| ALGD-C1-ADJOINT-05 | `ProjectEpisteme.AlgD.Adjoint.homEquiv_eq_unit` | existing |
| ALGD-C1-ADJOINT-06 | `ProjectEpisteme.AlgD.Adjoint.universalArrows_leftAdjoint` | bridged |
| ALGD-C1-ADJOINT-R01 | `ProjectEpisteme.AlgD.Adjoint.isRightAdjoint_iff_corepresentable` | bridged |
| ALGD-C1-ADJOINT-D04 | `ProjectEpisteme.AlgD.Adjoint.unit_naturality` | existing |
| ALGD-C1-ADJOINT-07 | `ProjectEpisteme.AlgD.Adjoint.leftAdjoint_unique` | existing |
| ALGD-C1-ADJOINT-08 | `ProjectEpisteme.AlgD.Adjoint.leftAdjoint_preserves_colimit` | existing |
| ALGD-C1-ADJOINT-09 | `ProjectEpisteme.AlgD.Adjoint.op_adjunction` | existing |
| ALGD-C1-ADJOINT-10 | `ProjectEpisteme.AlgD.Adjoint.counit_dual` | bridged |
| ALGD-C1-ADJOINT-11 | `ProjectEpisteme.AlgD.Adjoint.colim_adjunction` | existing |
| ALGD-C1-ADJOINT-12 | `ProjectEpisteme.AlgD.Adjoint.free_abelian_group` | bridged |
| ALGD-C1-ADJOINT-13 | `ProjectEpisteme.AlgD.Adjoint.top_discrete_indiscrete` | existing |
| ALGD-C1-ADJOINT-D05 | `ProjectEpisteme.AlgD.Adjoint.split_iff` | existing |
| ALGD-C1-ADJOINT-14 | `ProjectEpisteme.AlgD.Adjoint.split_epi_mono` | existing |
| ALGD-C1-ADJOINT-15 | `ProjectEpisteme.AlgD.Adjoint.isIso_of_mono_of_split_epi` | existing |
| ALGD-C1-ADJOINT-R02 | `ProjectEpisteme.AlgD.Adjoint.isIso_of_epi_of_split_mono` | existing |
| ALGD-C1-ADJOINT-16 | `ProjectEpisteme.AlgD.Adjoint.map_split_epi` | existing |
| ALGD-C1-ADJOINT-17 | `ProjectEpisteme.AlgD.Adjoint.yoneda_split` | bridged |
| ALGD-C1-ADJOINT-18 | `ProjectEpisteme.AlgD.Adjoint.faithful_full_criteria` | existing |
| ALGD-C1-ADJOINT-19 | `ProjectEpisteme.AlgD.Adjoint.triple_fullyFaithful` | bridged |
| ALGD-C1-ADJOINT-20 | `ProjectEpisteme.AlgD.Adjoint.HomSetAdjunction.right_triangle` | new-proved |
| ALGD-C1-ADJOINT-R03 | `ProjectEpisteme.AlgD.Adjoint.HomSetAdjunction.left_triangle` | new-proved |
| ALGD-C1-ADJOINT-21 | `ProjectEpisteme.AlgD.Adjoint.adjunction_of_triangle` | bridged |
| ALGD-C1-ADJOINT-D06 | `CategoryTheory.Adjunction` | existing |
| ALGD-C1-ADJOINT-22 | `ProjectEpisteme.AlgD.Adjoint.counit_isIso_of_iso` | existing |
| ALGD-C1-ADJOINT-23 | `ProjectEpisteme.AlgD.Adjoint.adjunction_of_equivalence` | bridged |
| ALGD-C1-ADJOINT-24 | `ProjectEpisteme.AlgD.Adjoint.equivalence_preserves` | existing |
| ALGD-C1-ADJOINT-25 | `ProjectEpisteme.AlgD.Adjoint.hasColimits_of_equivalence` | existing |
| ALGD-C1-ADJOINT-R04 | `ProjectEpisteme.AlgD.Adjoint.unit_counit_iso_consequences` | bridged |
| ALGD-C1-ADJOINT-R05 | `ProjectEpisteme.AlgD.Adjoint.isEquivalence_of_fullyFaithful` | bridged |
| ALGD-C1-ADJOINT-R06 | `ProjectEpisteme.AlgD.Adjoint.free_vectorSpace` | new-proved |
| ALGD-C1-ADJOINT-26 | `ProjectEpisteme.AlgD.Adjoint.comp_adjunction` | existing |
| ALGD-C1-ADJOINT-27 | `ProjectEpisteme.AlgD.Adjoint.postcomp_adjunction` | existing |
| ALGD-C1-ADJOINT-28 | `ProjectEpisteme.AlgD.Adjoint.precomp_adjunction` | existing |
| ALGD-C1-ADJOINT-29 | `ProjectEpisteme.AlgD.Adjoint.presheaf_adjunction` | bridged |
| ALGD-C1-ADJOINT-D07 | `ProjectEpisteme.AlgD.Adjoint.unitFixed_le_essImage` | new-proved |
| ALGD-C1-ADJOINT-30 | `ProjectEpisteme.AlgD.Adjoint.fixedPoint_equivalence` | new-proved |
| ALGD-C1-ADJOINT-31 | `ProjectEpisteme.AlgD.Adjoint.idempotent_tfae` | new-proved |
| ALGD-C1-ADJOINT-32 | `ProjectEpisteme.AlgD.Adjoint.idempotent_iff_factorization` | new-proved |
| ALGD-C1-ADJOINT-33 | `ProjectEpisteme.AlgD.Adjoint.unitFixed_reflective` | new-proved |
| ALGD-C1-ADJOINT-34 | `ProjectEpisteme.AlgD.Adjoint.factorization_equivalence` | new-proved |
| ALGD-C1-ADJOINT-D08 | `ProjectEpisteme.AlgD.Adjoint.IsExponential` | new-proved |
| ALGD-C1-ADJOINT-35 | `ProjectEpisteme.AlgD.Adjoint.types_exponential` | new-proved |
| ALGD-C1-ADJOINT-36 | `ProjectEpisteme.AlgD.Adjoint.exponential_adjunction` | bridged |
| ALGD-C1-ADJOINT-D09 | `ProjectEpisteme.AlgD.Adjoint.IsCartesianClosed` | bridged |
| ALGD-C1-ADJOINT-R07 | `ProjectEpisteme.AlgD.Adjoint.exponential_of_rightAdjoint` | bridged |
| ALGD-C1-ADJOINT-37 | `ProjectEpisteme.AlgD.Adjoint.exponential_preserves` | bridged |
| ALGD-C1-ADJOINT-38 | `ProjectEpisteme.AlgD.Adjoint.exponential_exponential` | new-proved |
| ALGD-C1-ADJOINT-39 | `ProjectEpisteme.AlgD.Adjoint.exponential_coprod` | new-proved |
| ALGD-C1-ADJOINT-40 | `ProjectEpisteme.AlgD.Adjoint.exponential_initial_unit` | new-proved |
| ALGD-C1-ADJOINT-41 | `ProjectEpisteme.AlgD.Adjoint.parametrized_adjunction` | new-proved |
| ALGD-C1-ADJOINT-42 | `ProjectEpisteme.AlgD.Adjoint.parametrized_square_iff` | new-proved |
| ALGD-C1-ADJOINT-43 | `ProjectEpisteme.AlgD.Adjoint.exponential_bifunctor` | new-proved |
| ALGD-C1-ADJOINT-44 | `ProjectEpisteme.AlgD.Adjoint.ab_not_cartesianClosed` | new-proved |
| ALGD-C1-ADJOINT-45 | `ProjectEpisteme.AlgD.Adjoint.free_group` | existing |
| ALGD-C1-ADJOINT-46 | `ProjectEpisteme.AlgD.Adjoint.abelianization` | existing |
| ALGD-C1-ADJOINT-47 | `ProjectEpisteme.AlgD.Adjoint.module_forget` | bridged |
| ALGD-C1-ADJOINT-48 | `ProjectEpisteme.AlgD.Adjoint.top_adjoint_triple` | existing |
| ALGD-C1-ADJOINT-49 | `ProjectEpisteme.AlgD.Adjoint.monoid_ring` | new-proved |
| ALGD-C1-ADJOINT-50 | `ProjectEpisteme.AlgD.Adjoint.Ex50.polynomial_adjunction` | new-proved |
| ALGD-C1-ADJOINT-51 | `ProjectEpisteme.AlgD.Adjoint.Ex51.fractionField_adjunction` | new-proved |
| ALGD-C1-ADJOINT-53 | `ProjectEpisteme.AlgD.Adjoint.Ex53.free_lattice` | new-proved |
| ALGD-C1-ADJOINT-54 | `ProjectEpisteme.AlgD.Adjoint.stoneCech_adjunction` | existing |
| ALGD-C1-ADJOINT-55 | `ProjectEpisteme.AlgD.Adjoint.Ex55.unitBall_isRightAdjoint` | new-proved |
| ALGD-C1-ADJOINT-56 | `ProjectEpisteme.AlgD.Adjoint.Ex56.idem_adjunctions` | new-proved |
| ALGD-C1-COMMA-D01 | `ProjectEpisteme.AlgD.CommaCategory.comma_category` | existing |
| ALGD-C1-COMMA-01 | `ProjectEpisteme.AlgD.CommaCategory.comma_id_fromPUnit` | existing |
| ALGD-C1-COMMA-02 | `ProjectEpisteme.AlgD.CommaCategory.comma_to_punit` | bridged |
| ALGD-C1-COMMA-03 | `ProjectEpisteme.AlgD.CommaCategory.comma_id_id` | new-proved |
| ALGD-C1-COMMA-05 | `ProjectEpisteme.AlgD.CommaCategory.elements_op_iso` | new-proved |
| ALGD-C1-COMMA-06 | `ProjectEpisteme.AlgD.CommaCategory.comma_op` | bridged |
| ALGD-C1-COMMA-D02 | `ProjectEpisteme.AlgD.CommaCategory.projections` | existing |
| ALGD-C1-COMMA-07 | `ProjectEpisteme.AlgD.CommaCategory.universal_property` | new-proved |
| ALGD-C1-COMMA-08 | `ProjectEpisteme.AlgD.CommaCategory.natTrans_equiv_sections` | new-proved |
| ALGD-C1-LIMIT-D01 | `ProjectEpisteme.AlgD.Limit.CoproductTriple` | new-proved |
| ALGD-C1-LIMIT-01 | `ProjectEpisteme.AlgD.Limit.coproduct_iff_isInitial` | bridged |
| ALGD-C1-LIMIT-D02 | `ProjectEpisteme.AlgD.Limit.PushoutTriple` | new-proved |
| ALGD-C1-LIMIT-03 | `ProjectEpisteme.AlgD.Limit.pushout_iff_isInitial` | bridged |
| ALGD-C1-LIMIT-D03 | `ProjectEpisteme.AlgD.Limit.CoequalizerPair` | new-proved |
| ALGD-C1-LIMIT-04 | `ProjectEpisteme.AlgD.Limit.coequalizer_iff_isInitial` | bridged |
| ALGD-C1-LIMIT-05 | `ProjectEpisteme.AlgD.Limit.spanComma_iso_pushoutTriple` | new-proved |
| ALGD-C1-LIMIT-07 | `ProjectEpisteme.AlgD.Limit.parallelPairComma_iso_coequalizerPair` | new-proved |
| ALGD-C1-LIMIT-08 | `ProjectEpisteme.AlgD.Limit.pairComma_iso_coproductTriple` | new-proved |
| ALGD-C1-LIMIT-D07 | `ProjectEpisteme.AlgD.Limit.universalArrow_iff` | bridged |
| ALGD-C1-LIMIT-D08 | `ProjectEpisteme.AlgD.Limit.limit_iff_terminal_colimit_iff_initial` | bridged |
| ALGD-C1-LIMIT-09 | `ProjectEpisteme.AlgD.Limit.fan_isLimit_iff` | bridged |
| ALGD-C1-LIMIT-10 | `ProjectEpisteme.AlgD.Limit.decreasing_sequence_limit` | bridged |
| ALGD-C1-LIMIT-11 | `ProjectEpisteme.AlgD.Limit.padic_limit` | new-proved |
| ALGD-C1-LIMIT-D10 | `ProjectEpisteme.AlgD.Limit.completeness_definitions` | existing |
| ALGD-C1-LIMIT-12 | `ProjectEpisteme.AlgD.Limit.types_limit` | bridged |
| ALGD-C1-LIMIT-13 | `ProjectEpisteme.AlgD.Limit.types_colimit` | bridged |
| ALGD-C1-LIMIT-15 | `ProjectEpisteme.AlgD.Limit.cocomplete_of_coproducts_coequalizers` | existing |
| ALGD-C1-LIMIT-16 | `ProjectEpisteme.AlgD.Limit.complete_of_products_equalizers` | existing |
| ALGD-C1-LIMIT-17 | `ProjectEpisteme.AlgD.Limit.finitelyComplete_finitelyCocomplete` | existing |
| ALGD-C1-LIMIT-18 | `ProjectEpisteme.AlgD.Limit.colimit_functor_unique` | new-proved |
| ALGD-C1-LIMIT-19 | `ProjectEpisteme.AlgD.Limit.iterated_colimit_iff` | new-proved |
| ALGD-C1-LIMIT-R01 | `ProjectEpisteme.AlgD.Limit.colimits_commute` | new-proved |
| ALGD-C1-LIMIT-20 | `ProjectEpisteme.AlgD.Limit.functorCategory_colimit_pointwise` | existing |
| ALGD-C1-LIMIT-21 | `ProjectEpisteme.AlgD.Limit.functorCategory_cocomplete_complete` | existing |
| ALGD-C1-LIMIT-22 | `ProjectEpisteme.AlgD.Limit.presheaf_complete_cocomplete` | existing |
| ALGD-C1-LIMIT-23 | `ProjectEpisteme.AlgD.Limit.Ex23.counterexample` | new-proved |
| ALGD-C1-LIMIT-D12 | `ProjectEpisteme.AlgD.Limit.representable_iff` | bridged |
| ALGD-C1-LIMIT-24 | `ProjectEpisteme.AlgD.Limit.representing_object_unique` | bridged |
| ALGD-C1-LIMIT-25 | `ProjectEpisteme.AlgD.Limit.isIso_iff_unique_factorization` | bridged |
| ALGD-C1-LIMIT-R02 | `ProjectEpisteme.AlgD.Limit.condition_iff_isInitial` | bridged |
| ALGD-C1-LIMIT-26 | `ProjectEpisteme.AlgD.Limit.representable_iff_hasInitial` | bridged |
| ALGD-C1-LIMIT-27 | `ProjectEpisteme.AlgD.Limit.universalArrow_exists_iff` | new-proved |
| ALGD-C1-LIMIT-28 | `ProjectEpisteme.AlgD.Limit.universalArrow_from_exists_iff` | new-proved |
| ALGD-C1-LIMIT-29 | `ProjectEpisteme.AlgD.Limit.binaryFan_isLimit_iff_bijective` | bridged |
| ALGD-C1-LIMIT-D13 | `ProjectEpisteme.AlgD.Limit.commutes_with_colimit_iff` | bridged |
| ALGD-C1-LIMIT-D14 | `ProjectEpisteme.AlgD.Limit.cocontinuous_continuous_iff` | existing |
| ALGD-C1-LIMIT-30 | `ProjectEpisteme.AlgD.Limit.coyoneda_preserves_limit` | existing |
| ALGD-C1-LIMIT-31 | `ProjectEpisteme.AlgD.Limit.yoneda_preserves_limits` | new-proved |
| ALGD-C1-LIMIT-32 | `ProjectEpisteme.AlgD.Limit.evaluation_preserves_colimits` | existing |
| ALGD-C1-LIMIT-R03 | `ProjectEpisteme.AlgD.Limit.evaluation_preserves_limits` | existing |
| ALGD-C1-LIMIT-33 | `ProjectEpisteme.AlgD.Limit.epi_mono_iff_app` | bridged |
| ALGD-C1-LIMIT-R04 | `ProjectEpisteme.AlgD.Limit.post_comparison` | existing |
| ALGD-C1-NAT-D01 | `ProjectEpisteme.AlgD.Nat.vcomp_app` | existing |
| ALGD-C1-NAT-D02 | `ProjectEpisteme.AlgD.Nat.whiskerRight_app` | existing |
| ALGD-C1-NAT-D03 | `ProjectEpisteme.AlgD.Nat.whiskerLeft_app` | existing |
| ALGD-C1-NAT-02 | `ProjectEpisteme.AlgD.Nat.horizontal_composites_eq` | bridged |
| ALGD-C1-NAT-03 | `ProjectEpisteme.AlgD.Nat.interchange` | bridged |
| ALGD-C1-NAT-04 | `ProjectEpisteme.AlgD.Nat.horizontal_eq_vertical_of_id` | bridged |
| ALGD-C1-NAT-D04 | `ProjectEpisteme.AlgD.Nat.functorCategory_hom_id_comp` | existing |
| ALGD-C1-NAT-R01 | `ProjectEpisteme.AlgD.Nat.functorCategory_locallySmall` | new-proved |
| ALGD-C1-NAT-05 | `ProjectEpisteme.AlgD.Nat.functorCategory_zero_one` | new-proved |
| ALGD-C1-NAT-06 | `ProjectEpisteme.AlgD.Nat.functorCategory_singleObj` | bridged |
| ALGD-C1-NAT-07 | `ProjectEpisteme.AlgD.Nat.functorCategory_discrete_two` | new-proved |
| ALGD-C1-NAT-08 | `ProjectEpisteme.AlgD.Nat.presheaf_hom` | existing |
| ALGD-C1-NAT-09 | `ProjectEpisteme.AlgD.Nat.isIso_iff_isIso_app` | existing |
| ALGD-C1-NAT-D05 | `ProjectEpisteme.AlgD.Nat.postcomposition_obj_map` | existing |
| ALGD-C1-NAT-D06 | `ProjectEpisteme.AlgD.Nat.precomposition_obj_map` | existing |
| ALGD-C1-NAT-10 | `ProjectEpisteme.AlgD.Nat.diagonal` | bridged |
| ALGD-C1-NAT-11 | `ProjectEpisteme.AlgD.Nat.ev_functors` | bridged |
| ALGD-C1-NAT-12 | `ProjectEpisteme.AlgD.Nat.arrowCategory` | new-proved |
| ALGD-C1-NAT-13 | `ProjectEpisteme.AlgD.Nat.powerset_iso_functorCategory` | new-proved |
| ALGD-C1-NAT-D07 | `ProjectEpisteme.AlgD.Nat.partial_functors` | existing |
| ALGD-C1-NAT-D08 | `ProjectEpisteme.AlgD.Nat.curry_map_app` | existing |
| ALGD-C1-NAT-R02 | `ProjectEpisteme.AlgD.Nat.curry_bijective` | existing |
| ALGD-C1-YONEDA-D01 | `ProjectEpisteme.AlgD.Yoneda.homFunctor_obj_map` | existing |
| ALGD-C1-YONEDA-R01 | `ProjectEpisteme.AlgD.Yoneda.homFunctor_map_id_comp` | existing |
| ALGD-C1-YONEDA-D02 | `CategoryTheory.yoneda` | existing |
| ALGD-C1-YONEDA-D03 | `ProjectEpisteme.AlgD.Yoneda.homBifunctor_obj_map` | existing |
| ALGD-C1-YONEDA-R02 | `ProjectEpisteme.AlgD.Yoneda.homBifunctor_map_id_comp` | existing |
| ALGD-C1-YONEDA-D04 | `CategoryTheory.yoneda` | existing |
| ALGD-C1-YONEDA-01 | `ProjectEpisteme.AlgD.Yoneda.yoneda_bijective` | existing |
| ALGD-C1-YONEDA-R03 | `ProjectEpisteme.AlgD.Yoneda.coyoneda_bijective` | existing |
| ALGD-C1-YONEDA-02 | `ProjectEpisteme.AlgD.Yoneda.yoneda_map_bijective` | existing |
| ALGD-C1-YONEDA-03 | `ProjectEpisteme.AlgD.Yoneda.isIso_iff_isIso_yonedaEquiv` | bridged |
| ALGD-C1-YONEDA-04 | `ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_yoneda_iso` | existing |
| ALGD-C1-YONEDA-05 | `ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_natural_equiv_hom_to` | bridged |
| ALGD-C1-YONEDA-06 | `ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_natural_equiv_hom_from` | bridged |
| ALGD-C1-YONEDA-07 | `ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_symm_natural_iff_natural` | new-proved |
| ALGD-C1-YONEDA-09 | `ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_yoneda_comp_iso` | bridged |
| ALGD-C1-YONEDA-10 | `ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_natural_in_object` | existing |
| ALGD-C1-YONEDA-11 | `ProjectEpisteme.AlgD.Yoneda.yonedaEquiv_natural_in_presheaf` | existing |
| ALGD-C2-AFT-01 | `ProjectEpisteme.AlgD.Kan.isLeftAdjoint_tfae` | new-proved |
| ALGD-C2-AFT-02 | `ProjectEpisteme.AlgD.Kan.colimit_of_terminal` | existing |
| ALGD-C2-AFT-03 | `ProjectEpisteme.AlgD.Kan.pointwise_tfae` | new-proved |
| ALGD-C2-AFT-D01 | `ProjectEpisteme.AlgD.AFT.IsFinalColim` | new-proved |
| ALGD-C2-AFT-R01 | `ProjectEpisteme.AlgD.AFT.isFinalColim_iff_isColimit_whisker` | bridged |
| ALGD-C2-AFT-04 | `ProjectEpisteme.AlgD.AFT.isLeftKanExtension_comp_iff` | new-proved |
| ALGD-C2-AFT-05 | `ProjectEpisteme.AlgD.AFT.commutesWith_comp_iff` | new-proved |
| ALGD-C2-AFT-06 | `ProjectEpisteme.AlgD.AFT.isFinalColim_of_isRightAdjoint` | bridged |
| ALGD-C2-AFT-07 | `ProjectEpisteme.AlgD.AFT.isFinalColim_of_isEquivalence` | bridged |
| ALGD-C2-AFT-D02 | `CategoryTheory.Zigzag` | existing |
| ALGD-C2-AFT-D03 | `ProjectEpisteme.AlgD.AFT.isConnected_iff_zigzag` | bridged |
| ALGD-C2-AFT-08 | `ProjectEpisteme.AlgD.AFT.isFinalColim_tfae` | bridged |
| ALGD-C2-AFT-09 | `ProjectEpisteme.AlgD.AFT.nonempty_isTerminal_iff_isFinalColim` | new-proved |
| ALGD-C2-AFT-10 | `ProjectEpisteme.AlgD.AFT.isLeftAdjoint_of_leftSolutionSetCondition` | new-proved |
| ALGD-C2-AFT-D04 | `ProjectEpisteme.AlgD.AFT.EpiUnder` | new-proved |
| ALGD-C2-AFT-12 | `ProjectEpisteme.AlgD.AFT.epiUnder_hom_subsingleton` | new-proved |
| ALGD-C2-AFT-D05 | `ProjectEpisteme.AlgD.AFT.Quotients` | new-proved |
| ALGD-C2-AFT-D06 | `ProjectEpisteme.AlgD.AFT.isWellCopowered_iff` | bridged |
| ALGD-C2-AFT-13 | `ProjectEpisteme.AlgD.AFT.isWellCopowered_of_smallCategory` | bridged |
| ALGD-C2-AFT-14 | `ProjectEpisteme.AlgD.AFT.isWellCopowered_type` | new-proved |
| ALGD-C2-AFT-15 | `ProjectEpisteme.AlgD.AFT.hasColimitsOfShape_discrete_quotients` | new-proved |
| ALGD-C2-AFT-D07 | `ProjectEpisteme.AlgD.AFT.isGeneratingSet_iff` | bridged |
| ALGD-C2-AFT-D08 | `ProjectEpisteme.AlgD.AFT.isGeneratingSet_singleton_iff` | bridged |
| ALGD-C2-AFT-16 | `CategoryTheory.Types.isSeparator_punit` | existing |
| ALGD-C2-AFT-17 | `ProjectEpisteme.AlgD.AFT.hasPointwiseLeftKanExtension_of_epi` | new-proved |
| ALGD-C2-AFT-18 | `ProjectEpisteme.AlgD.AFT.preservesColimits_iff_isLeftAdjoint` | bridged |
| ALGD-C2-AFT-D09 | `ProjectEpisteme.AlgD.AFT.isWellPowered_iff` | bridged |
| ALGD-C2-AFT-D10 | `ProjectEpisteme.AlgD.AFT.isCogeneratingSet_iff` | bridged |
| ALGD-C2-AFT-D11 | `ProjectEpisteme.AlgD.AFT.isGeneratingSet_singleton_op_iff` | bridged |
| ALGD-C2-AFT-19 | `CategoryTheory.isRightAdjoint_of_preservesLimits_of_solutionSetCondition` | existing |
| ALGD-C2-AFT-20 | `ProjectEpisteme.AlgD.AFT.preservesLimits_iff_isRightAdjoint` | bridged |
| ALGD-C2-AFT-21 | `ProjectEpisteme.AlgD.AFT.CompHausExample.compHausToTop_isRightAdjoint` | new-proved |
| ALGD-C2-AFT-22 | `ProjectEpisteme.AlgD.AFT.isCorepresentable_of_solutionSetCondition` | bridged |
| ALGD-C2-AFT-23 | `ProjectEpisteme.AlgD.AFT.preservesLimits_tfae` | bridged |
| ALGD-C2-AFT-24 | `ProjectEpisteme.AlgD.AFT.preservesColimits_iff_isLeftAdjoint_of_isDense` | new-proved |
| ALGD-C2-COYONEDA-R01 | `ProjectEpisteme.AlgD.Coyoneda.rightKanExtension_id` | existing |
| ALGD-C2-COYONEDA-R02 | `ProjectEpisteme.AlgD.Coyoneda.yoneda_via_rightKanExtension` | bridged |
| ALGD-C2-COYONEDA-R03 | `ProjectEpisteme.AlgD.Coyoneda.endWedge_isLimit` | new-proved |
| ALGD-C2-COYONEDA-01 | `ProjectEpisteme.AlgD.Coyoneda.coyonedaCowedge_isColimit` | new-proved |
| ALGD-C2-COYONEDA-R04 | `ProjectEpisteme.AlgD.Coyoneda.coendCowedge_isColimit` | new-proved |
| ALGD-C2-COYONEDA-02 | `ProjectEpisteme.AlgD.Coyoneda.presheaf_cartesianClosed` | bridged |
| ALGD-C2-END-D01 | `ProjectEpisteme.AlgD.Ends.isWedge_iff` | bridged |
| ALGD-C2-END-01 | `ProjectEpisteme.AlgD.Ends.isWedge_hom_iff` | new-proved |
| ALGD-C2-END-D02 | `ProjectEpisteme.AlgD.Ends.isEnd_iff` | bridged |
| ALGD-C2-END-02 | `ProjectEpisteme.AlgD.Ends.isEnd_natTrans` | new-proved |
| ALGD-C2-END-D03 | `ProjectEpisteme.AlgD.Ends.isCowedge_iff` | bridged |
| ALGD-C2-END-D04 | `ProjectEpisteme.AlgD.Ends.isCoend_iff` | bridged |
| ALGD-C2-END-03 | `ProjectEpisteme.AlgD.Ends.endFunctorOf_spec` | new-proved |
| ALGD-C2-END-04 | `ProjectEpisteme.AlgD.Ends.fubini` | new-proved |
| ALGD-C2-END-R01 | `ProjectEpisteme.AlgD.Ends.end_comm` | new-proved |
| ALGD-C2-END-R02 | `ProjectEpisteme.AlgD.Ends.endIsoEqualizer` | existing |
| ALGD-C2-END-05 | `ProjectEpisteme.AlgD.Ends.hasEnd_of_hasLimits` | existing |
| ALGD-C2-END-06 | `ProjectEpisteme.AlgD.Ends.isLimitMapWedge` | new-proved |
| ALGD-C2-END-07 | `ProjectEpisteme.AlgD.Ends.isLimitCoyonedaWedge` | new-proved |
| ALGD-C2-END-R03 | `ProjectEpisteme.AlgD.Ends.isLimitHomCoendWedge` | new-proved |
| ALGD-C2-END-R04 | `ProjectEpisteme.AlgD.Ends.nonempty_isLimit_iff_end` | new-proved |
| ALGD-C2-END-D05 | `ProjectEpisteme.AlgD.Ends.isCopower_iff` | bridged |
| ALGD-C2-END-D06 | `ProjectEpisteme.AlgD.Ends.isPower_iff` | bridged |
| ALGD-C2-END-R05 | `ProjectEpisteme.AlgD.Ends.copower_power_adjunctions` | new-proved |
| ALGD-C2-END-08 | `ProjectEpisteme.AlgD.Ends.isCopower_prod_isPower_fun` | new-proved |
| ALGD-C2-END-09 | `ProjectEpisteme.AlgD.Ends.coendKan_isPointwiseLeftKanExtension` | new-proved |
| ALGD-C2-END-R06 | `ProjectEpisteme.AlgD.Ends.endKan_isPointwiseRightKanExtension` | new-proved |
| ALGD-C2-FILTERED-D01 | `ProjectEpisteme.AlgD.Filtered.isFiltered_iff_cocone` | bridged |
| ALGD-C2-FILTERED-D02 | `ProjectEpisteme.AlgD.Filtered.isCofiltered_iff_op` | existing |
| ALGD-C2-FILTERED-01 | `ProjectEpisteme.AlgD.Filtered.isFiltered_iff` | bridged |
| ALGD-C2-FILTERED-02 | `ProjectEpisteme.AlgD.Filtered.isFiltered_of_hasFiniteColimits` | existing |
| ALGD-C2-FILTERED-03 | `ProjectEpisteme.AlgD.Filtered.isFiltered_of_hasTerminal` | existing |
| ALGD-C2-FILTERED-04 | `ProjectEpisteme.AlgD.Filtered.preorder_isFiltered_iff` | bridged |
| ALGD-C2-FILTERED-05 | `ProjectEpisteme.AlgD.Filtered.colim_preservesFiniteLimits` | existing |
| ALGD-C2-FILTERED-06 | `ProjectEpisteme.AlgD.Filtered.structuredArrow_isCofiltered` | existing |
| ALGD-C2-FILTERED-D04 | `ProjectEpisteme.AlgD.Filtered.IsFlat` | new-proved |
| ALGD-C2-FILTERED-07 | `ProjectEpisteme.AlgD.Filtered.isFlat_tfae` | new-proved |
| ALGD-C2-FILTERED-08 | `ProjectEpisteme.AlgD.Filtered.colim_preservesFiniteLimits_iff` | bridged |
| ALGD-C2-FILTERED-09 | `ProjectEpisteme.AlgD.Filtered.isFlat_preservesFiniteLimits` | new-proved |
| ALGD-C2-FILTERED-10 | `ProjectEpisteme.AlgD.Filtered.coyoneda_isFlat` | new-proved |
| ALGD-C2-FILTERED-11 | `ProjectEpisteme.AlgD.Filtered.preservesFiniteLimits_iff_lan` | existing |
| ALGD-C2-FILTERED-12 | `ProjectEpisteme.AlgD.Filtered.TopExample.isEmpty_colimLim_iso_limColim` | new-proved |
| ALGD-C2-FILTERED-D05 | `ProjectEpisteme.AlgD.Filtered.isSiftedSet_iff` | bridged |
| ALGD-C2-FILTERED-D07 | `ProjectEpisteme.AlgD.Filtered.IsSiftedFlat` | new-proved |
| ALGD-C2-FILTERED-R01 | `ProjectEpisteme.AlgD.Filtered.isSiftedSet_of_isFiltered` | bridged |
| ALGD-C2-FILTERED-D09 | `ProjectEpisteme.AlgD.Filtered.Span` | bridged |
| ALGD-C2-FILTERED-13 | `ProjectEpisteme.AlgD.Filtered.span_isConnected_of_isSiftedFlat` | new-proved |
| ALGD-C2-FILTERED-14 | `ProjectEpisteme.AlgD.Filtered.isSifted_tfae` | bridged |
| ALGD-C2-FILTERED-R02 | `ProjectEpisteme.AlgD.Filtered.isSiftedSet_of_hasFiniteCoproducts` | bridged |
| ALGD-C2-FILTERED-R03 | `ProjectEpisteme.AlgD.Filtered.isCosifted_iff` | new-proved |
| ALGD-C2-FILTERED-15 | `ProjectEpisteme.AlgD.Filtered.isSiftedFlat_tfae` | new-proved |
| ALGD-C2-ISBELL-D01 | `ProjectEpisteme.AlgD.Isbell.coyonedaOp` | bridged |
| ALGD-C2-ISBELL-R01 | `ProjectEpisteme.AlgD.Isbell.coyonedaOp_hom_bijective` | bridged |
| ALGD-C2-ISBELL-01 | `ProjectEpisteme.AlgD.Isbell.rightKanExtension_adjunction` | new-proved |
| ALGD-C2-ISBELL-R02 | `ProjectEpisteme.AlgD.Isbell.restrictCoyonedaIsPointwise` | new-proved |
| ALGD-C2-ISBELL-02 | `ProjectEpisteme.AlgD.Isbell.isbell_adjunctions` | new-proved |
| ALGD-C2-ISBELL-D02 | `ProjectEpisteme.AlgD.Isbell.isbellAdjunction` | new-proved |
| ALGD-C2-ISBELL-R03 | `ProjectEpisteme.AlgD.Isbell.isbellO_iso_and_isbellSpec_iso` | new-proved |
| ALGD-C2-ISBELL-R04 | `ProjectEpisteme.AlgD.Isbell.isbellO_yoneda_and_isbellSpec_z` | new-proved |
| ALGD-C2-ISBELL-03 | `ProjectEpisteme.AlgD.Isbell.codensity_iso` | new-proved |
| ALGD-C2-KAN-D01 | `ProjectEpisteme.AlgD.Kan.isLeftKanExtension_iff` | bridged |
| ALGD-C2-KAN-D03 | `ProjectEpisteme.AlgD.Kan.isRightKanExtension_iff` | bridged |
| ALGD-C2-KAN-D04 | `ProjectEpisteme.AlgD.Kan.IsLeftKanLift` | new-proved |
| ALGD-C2-KAN-01 | `ProjectEpisteme.AlgD.Kan.representable_iff_hasLeftKanExtension` | bridged |
| ALGD-C2-KAN-02 | `ProjectEpisteme.AlgD.Kan.lan_ran_adjunction` | existing |
| ALGD-C2-KAN-03 | `ProjectEpisteme.AlgD.Kan.colimit_iff_isLeftKanExtension` | bridged |
| ALGD-C2-KAN-04 | `ProjectEpisteme.AlgD.Kan.pointwise_leftKanExtension` | existing |
| ALGD-C2-KAN-05 | `ProjectEpisteme.AlgD.Kan.hasLeftKanExtension_of_cocomplete` | existing |
| ALGD-C2-KAN-06 | `ProjectEpisteme.AlgD.Kan.presheaf_hasLeftKanExtension` | existing |
| ALGD-C2-KAN-R01 | `ProjectEpisteme.AlgD.Kan.presheaf_lan_adjunction` | existing |
| ALGD-C2-KAN-07 | `ProjectEpisteme.AlgD.Kan.pointwise_rightKanExtension` | existing |
| ALGD-C2-KAN-R02 | `ProjectEpisteme.AlgD.Kan.hasRightKanExtension_of_complete` | existing |
| ALGD-C2-KAN-08 | `ProjectEpisteme.AlgD.Kan.preimage_adjoints` | bridged |
| ALGD-C2-KAN-09 | `ProjectEpisteme.AlgD.Kan.pullback_pushforward` | existing |
| ALGD-C2-KAN-10 | `ProjectEpisteme.AlgD.Kan.pullback_obj_iso_colimit` | bridged |
| ALGD-C2-KAN-11 | `ProjectEpisteme.AlgD.Kan.leftKanExtension_not_pointwise` | new-proved |
| ALGD-C2-KAN-D05 | `ProjectEpisteme.AlgD.Kan.coconeAt_eq` | existing |
| ALGD-C2-KAN-13 | `ProjectEpisteme.AlgD.Kan.pointwiseLeftKanExtension_isPointwise` | existing |
| ALGD-C2-KAN-14 | `ProjectEpisteme.AlgD.Kan.isPointwise_isLeftKanExtension` | existing |
| ALGD-C2-KAN-D06 | `ProjectEpisteme.AlgD.Kan.commutesWith_iff_preserves` | bridged |
| ALGD-C2-KAN-15 | `ProjectEpisteme.AlgD.Kan.commutesWith_of_preservesColimit` | existing |
| ALGD-C2-KAN-D07 | `ProjectEpisteme.AlgD.Kan.IsAbsoluteLeftKanExtension` | new-proved |
| ALGD-C2-KAN-16 | `ProjectEpisteme.AlgD.Kan.isAbsoluteLeftKanExtension_iff` | new-proved |
| ALGD-C2-KAN-17 | `ProjectEpisteme.AlgD.Kan.isLeftAdjoint_tfae` | new-proved |
| ALGD-C2-KAN-18 | `ProjectEpisteme.AlgD.Kan.hasTerminal_iff_hasColimit_id` | bridged |
| ALGD-C2-KAN-19 | `ProjectEpisteme.AlgD.Kan.colimit_of_terminal` | existing |
| ALGD-C2-KAN-D08 | `ProjectEpisteme.AlgD.Kan.IsAbsoluteRightKanExtension` | new-proved |
| ALGD-C2-KAN-20 | `ProjectEpisteme.AlgD.Kan.isRightAdjoint_tfae` | new-proved |
| ALGD-C2-KAN-21 | `ProjectEpisteme.AlgD.Kan.isLeftAdjoint_tfae_kanLift` | new-proved |
| ALGD-C2-KAN-22 | `ProjectEpisteme.AlgD.Kan.isRightAdjoint_tfae_kanLift` | new-proved |
| ALGD-C2-KAN-23 | `ProjectEpisteme.AlgD.Kan.leftAdjoint_commutesWith` | existing |
| ALGD-C2-KAN-24 | `ProjectEpisteme.AlgD.Kan.coconeHomEquiv_natural` | new-proved |
| ALGD-C2-KAN-25 | `ProjectEpisteme.AlgD.Kan.pointwise_tfae` | new-proved |
| ALGD-C2-KAN-26 | `ProjectEpisteme.AlgD.Kan.isPointwise_iff_bijective` | new-proved |
| ALGD-C2-KAN-R03 | `ProjectEpisteme.AlgD.Kan.pointwiseRight_tfae` | new-proved |
| ALGD-C2-KAN-27 | `ProjectEpisteme.AlgD.Kan.isPointwise_of_isAbsolute` | new-proved |
| ALGD-C2-KAN-28 | `ProjectEpisteme.AlgD.Kan.restrictYoneda_isPointwise` | new-proved |
| ALGD-C2-KAN-R04 | `ProjectEpisteme.AlgD.Kan.restrictYonedaUnit_yonedaEquiv` | new-proved |
| ALGD-C2-KAN-29 | `ProjectEpisteme.AlgD.Kan.yoneda_lan_yoneda` | existing |
| ALGD-C2-KAN-R05 | `ProjectEpisteme.AlgD.Kan.yoneda_isLeftKanExtension_id` | existing |
| ALGD-C2-KAN-30 | `ProjectEpisteme.AlgD.Kan.presheaf_colimit_of_representables` | existing |
| ALGD-C2-KAN-31 | `ProjectEpisteme.AlgD.Kan.costructuredArrow_mk_isTerminal` | bridged |
| ALGD-C2-KAN-32 | `ProjectEpisteme.AlgD.Kan.isRepresentable_iff_hasTerminal` | bridged |
| ALGD-C2-KAN-33 | `ProjectEpisteme.AlgD.Kan.lan_comp_restrictYoneda` | new-proved |
| ALGD-C2-KAN-34 | `ProjectEpisteme.AlgD.Kan.lan_yoneda` | existing |
| ALGD-C2-KAN-35 | `ProjectEpisteme.AlgD.Kan.lan_yoneda_coyoneda` | new-proved |
| ALGD-C2-KAN-36 | `ProjectEpisteme.AlgD.Kan.unit_isIso_of_fullyFaithful` | existing |
| ALGD-C2-KAN-38 | `ProjectEpisteme.AlgD.Kan.fullyFaithful_of_isIso_unit` | new-proved |
| ALGD-C2-KAN-39 | `ProjectEpisteme.AlgD.Kan.restrictYonedaUnit_app_app` | new-proved |
| ALGD-C2-KAN-40 | `ProjectEpisteme.AlgD.Kan.fullyFaithful_iff_isIso_unit` | new-proved |
| ALGD-C2-KAN-41 | `ProjectEpisteme.AlgD.Kan.lan_fullyFaithful_tfae` | bridged |
| ALGD-C2-KAN-D09 | `ProjectEpisteme.AlgD.Kan.IsStronglyGenerating` | new-proved |
| ALGD-C2-KAN-D10 | `ProjectEpisteme.AlgD.Kan.isDense_iff` | existing |
| ALGD-C2-KAN-42 | `ProjectEpisteme.AlgD.Kan.yoneda_isDense` | existing |
| ALGD-C2-KAN-43 | `ProjectEpisteme.AlgD.Kan.isDense_tfae` | new-proved |
| ALGD-C2-KAN-44 | `ProjectEpisteme.AlgD.Kan.isStronglyGenerating_of_isDense` | new-proved |
| ALGD-C2-KAN-45 | `ProjectEpisteme.AlgD.Kan.universal_adjunction` | new-proved |
| ALGD-C2-KAN-46 | `ProjectEpisteme.AlgD.Kan.adjunction_eq_universal` | new-proved |
| ALGD-C2-KAN-47 | `ProjectEpisteme.AlgD.Kan.types_adjunction` | new-proved |
| ALGD-C2-KAN-48 | `ProjectEpisteme.AlgD.Kan.types_op_adjunction` | new-proved |
| ALGD-C2-KAN-49 | `ProjectEpisteme.AlgD.Kan.limit_iso_hom_const` | existing |
| ALGD-C2-KAN-50 | `ProjectEpisteme.AlgD.Kan.presheaf_functors_as_kanExtensions` | new-proved |
| ALGD-C2-KAN-D12 | `ProjectEpisteme.AlgD.Kan.IsSmallProjective` | new-proved |
| ALGD-C2-KAN-51 | `ProjectEpisteme.AlgD.Kan.presheafCategory_iff` | new-proved |
| ALGD-C2-KAN-54 | `ProjectEpisteme.AlgD.Kan.over_presheaf_equivalence` | existing |
| ALGD-C2-LOG-R01 | `ProjectEpisteme.AlgD.Log.logMul_distrib_comm` | bridged |
| ALGD-C2-LOG-R02 | `ProjectEpisteme.AlgD.Log.sum_prod_distrib` | new-proved |
| ALGD-C2-LOG-01 | `ProjectEpisteme.AlgD.Log.natTrans_correspondence` | bridged |
| ALGD-C2-LOG-D01 | `ProjectEpisteme.AlgD.Log.Adj` | new-proved |
| ALGD-C2-LOG-D02 | `ProjectEpisteme.AlgD.Log.Ast` | new-proved |
| ALGD-C2-LOG-02 | `ProjectEpisteme.AlgD.Log.astSwap_isIso` | new-proved |
| ALGD-C2-LOG-03 | `ProjectEpisteme.AlgD.Log.ast_prod_equiv` | new-proved |
| ALGD-C2-LOG-D03 | `ProjectEpisteme.AlgD.Log.LogPow` | new-proved |
| ALGD-C2-LOG-04 | `ProjectEpisteme.AlgD.Log.logPow_prod_equiv` | new-proved |
| ALGD-C2-LOG-05 | `ProjectEpisteme.AlgD.Log.logPow_punit_equiv` | new-proved |
| ALGD-C2-LOG-06 | `ProjectEpisteme.AlgD.Log.logPow_pempty` | new-proved |
| ALGD-C2-LOG-07 | `ProjectEpisteme.AlgD.Log.logPow_functor_equiv` | new-proved |
| ALGD-C2-LOG-R03 | `ProjectEpisteme.AlgD.Log.restrictYoneda_isEquivalence` | new-proved |
| ALGD-C2-LOG-08 | `ProjectEpisteme.AlgD.Log.set_logPow_equiv` | new-proved |
| ALGD-C2-PROF-D01 | `ProjectEpisteme.AlgD.Prof.span_cospan` | bridged |
| ALGD-C2-PROF-D02 | `ProjectEpisteme.AlgD.Prof.Span` | bridged |
| ALGD-C2-PROF-D03 | `ProjectEpisteme.AlgD.Prof.Cospan` | bridged |
| ALGD-C2-PROF-R01 | `ProjectEpisteme.AlgD.Prof.commaSpan` | bridged |
| ALGD-C2-PROF-01 | `ProjectEpisteme.AlgD.Prof.commaFunctor` | new-proved |
| ALGD-C2-PROF-D04 | `ProjectEpisteme.AlgD.Prof.kappaBar` | new-proved |
| ALGD-C2-PROF-02 | `ProjectEpisteme.AlgD.Prof.cocomma_universal` | new-proved |
| ALGD-C2-PROF-D05 | `ProjectEpisteme.AlgD.Prof.profunctor_def` | existing |
| ALGD-C2-PROF-D06 | `ProjectEpisteme.AlgD.Prof.profEquiv` | bridged |
| ALGD-C2-PROF-D07 | `ProjectEpisteme.AlgD.Prof.profComp` | new-proved |
| ALGD-C2-PROF-D08 | `ProjectEpisteme.AlgD.Prof.profunctor_id_def` | existing |
| ALGD-C2-PROF-R02 | `ProjectEpisteme.AlgD.Prof.profComp_id` | new-proved |
| ALGD-C2-PROF-03 | `ProjectEpisteme.AlgD.Prof.profCompIsoComp` | new-proved |
| ALGD-C2-PROF-D09 | `ProjectEpisteme.AlgD.Prof.toProfunctor_obj_obj` | existing |
| ALGD-C2-PROF-R03 | `ProjectEpisteme.AlgD.Prof.toProfunctor_eq_and_toProfunctorRev_iso` | new-proved |
| ALGD-C2-PROF-R04 | `ProjectEpisteme.AlgD.Prof.profComp_toProfunctor` | new-proved |
| ALGD-C2-PROF-D10 | `ProjectEpisteme.AlgD.Prof.phiObj` | new-proved |
| ALGD-C2-PROF-R05 | `ProjectEpisteme.AlgD.Prof.phiObj_iso` | new-proved |
| ALGD-C2-PROF-04 | `ProjectEpisteme.AlgD.Prof.phiFunctor` | new-proved |
| ALGD-C2-PROF-D11 | `ProjectEpisteme.AlgD.Prof.sigmaObj` | new-proved |
| ALGD-C2-PROF-05 | `ProjectEpisteme.AlgD.Prof.sigmaFunctor` | new-proved |
| ALGD-C2-PROF-06 | `ProjectEpisteme.AlgD.Prof.sigma_phi_adjunction` | new-proved |
| ALGD-C2-PROF-R06 | `ProjectEpisteme.AlgD.Prof.sigmaFullyFaithful` | new-proved |
| ALGD-C2-PROF-R07 | `ProjectEpisteme.AlgD.Prof.profComp_toProfunctor_iso` | new-proved |
| ALGD-C2-PROF-D12 | `ProjectEpisteme.AlgD.Prof.psiObj` | new-proved |
| ALGD-C2-PROF-07 | `ProjectEpisteme.AlgD.Prof.psiFunctor` | new-proved |
| ALGD-C2-PROF-D13 | `ProjectEpisteme.AlgD.Prof.lambdaFunctor` | new-proved |
| ALGD-C2-PROF-R08 | `ProjectEpisteme.AlgD.Prof.cpHomEquiv` | new-proved |
| ALGD-C2-PROF-08 | `ProjectEpisteme.AlgD.Prof.lambdaFullyFaithful` | new-proved |
| ALGD-C2-PROF-09 | `ProjectEpisteme.AlgD.Prof.phiLambdaIso` | new-proved |
| ALGD-C2-PROF-10 | `ProjectEpisteme.AlgD.Prof.omega` | new-proved |
| ALGD-C2-PROF-R09 | `ProjectEpisteme.AlgD.Prof.omegaPoint` | new-proved |
| ALGD-C2-PROF-11 | `ProjectEpisteme.AlgD.Prof.isPointwise_iff_comma` | new-proved |
| ALGD-C2-PROF-12 | `ProjectEpisteme.AlgD.Prof.psi_lambda_adjunction` | new-proved |
| ALGD-C2-PROF-D14 | `ProjectEpisteme.AlgD.Prof.upFunctor` | new-proved |
| ALGD-C2-PROF-R10 | `ProjectEpisteme.AlgD.Prof.upDownAdj` | new-proved |
| ALGD-C2-PROF-13 | `ProjectEpisteme.AlgD.Prof.commaFunctor_isRightAdjoint` | new-proved |
| ALGD-C2-PROF-R11 | `ProjectEpisteme.AlgD.Prof.upDown_idempotent` | new-proved |
| ALGD-C2-PROF-D15 | `ProjectEpisteme.AlgD.Prof.CommaSub` | new-proved |
| ALGD-C2-PROF-R12 | `ProjectEpisteme.AlgD.Prof.comma_prof_cocomma` | new-proved |
| ALGD-C2-SHEAF2-01 | `ProjectEpisteme.AlgD.Kan.commutesWith_of_preservesColimit` | existing |
| ALGD-C2-SHEAF2-02 | `ProjectEpisteme.AlgD.Kan.unit_isIso_of_fullyFaithful` | existing |
| ALGD-C2-SHEAF2-03 | `ProjectEpisteme.AlgD.Kan.universal_adjunction` | new-proved |
| ALGD-C2-SHEAF2-04 | `ProjectEpisteme.AlgD.Kan.restrictYoneda_isPointwise` | new-proved |
| ALGD-C2-SHEAF2-05 | `ProjectEpisteme.AlgD.Kan.yoneda_lan_yoneda` | existing |
| ALGD-C2-SHEAF2-06 | `ProjectEpisteme.AlgD.Kan.presheaf_colimit_of_representables` | existing |
| ALGD-C2-SHEAF2-07 | `ProjectEpisteme.AlgD.Kan.over_presheaf_equivalence` | existing |
| ALGD-C2-SHEAF2-D01 | `ProjectEpisteme.AlgD.Sheaf2.presheaf_def` | existing |
| ALGD-C2-SHEAF2-R01 | `ProjectEpisteme.AlgD.Kan.pullback_pushforward` | existing |
| ALGD-C2-SHEAF2-08 | `ProjectEpisteme.AlgD.Kan.pullback_obj_iso_colimit` | bridged |
| ALGD-C2-SHEAF2-D02 | `ProjectEpisteme.AlgD.Sheaf2.stalkFunctor_iso_pullback` | bridged |
| ALGD-C2-SHEAF2-R02 | `ProjectEpisteme.AlgD.Sheaf2.stalk_quotient` | bridged |
| ALGD-C2-SHEAF2-D03 | `TopCat.Presheaf.germ` | existing |
| ALGD-C2-SHEAF2-09 | `ProjectEpisteme.AlgD.Sheaf2.real_germ_eq_iff` | new-proved |
| ALGD-C2-SHEAF2-10 | `ProjectEpisteme.AlgD.Sheaf2.stalk_yoneda` | new-proved |
| ALGD-C2-SHEAF2-R03 | `ProjectEpisteme.AlgD.Sheaf2.stalk_map_germ` | existing |
| ALGD-C2-SHEAF2-R04 | `ProjectEpisteme.AlgD.Sheaf2.stalk_yonedaEquiv` | new-proved |
| ALGD-C2-SHEAF2-D04 | `ProjectEpisteme.AlgD.Sheaf2.toOver` | new-proved |
| ALGD-C2-SHEAF2-R05 | `ProjectEpisteme.AlgD.Sheaf2.universal_adjunction_exists` | existing |
| ALGD-C2-SHEAF2-11 | `ProjectEpisteme.AlgD.Sheaf2.sections_spec` | bridged |
| ALGD-C2-SHEAF2-R06 | `ProjectEpisteme.AlgD.Sheaf2.lan_colimit_spec` | bridged |
| ALGD-C2-SHEAF2-D05 | `ProjectEpisteme.AlgD.Sheaf2.fiberFunctor` | new-proved |
| ALGD-C2-SHEAF2-R07 | `ProjectEpisteme.AlgD.Sheaf2.fiber_kanExtensions` | new-proved |
| ALGD-C2-SHEAF2-12 | `ProjectEpisteme.AlgD.Sheaf2.stalk_iso_fiber` | new-proved |
| ALGD-C2-SHEAF2-R08 | `ProjectEpisteme.AlgD.Sheaf2.lan_bijection` | new-proved |
| ALGD-C2-SHEAF2-R09 | `ProjectEpisteme.AlgD.Sheaf2.lan_homeomorph` | new-proved |
| ALGD-C2-SHEAF2-13 | `ProjectEpisteme.AlgD.Sheaf2.unit_eq_leg` | new-proved |
| ALGD-C2-SHEAF2-14 | `ProjectEpisteme.AlgD.Sheaf2.isSheaf_iff_isIso_unit` | new-proved |
| ALGD-C2-SHEAF2-D06 | `ProjectEpisteme.AlgD.Sheaf2.IsEtaleBundle` | new-proved |
| ALGD-C2-SHEAF2-15 | `ProjectEpisteme.AlgD.Sheaf2.sheaf_equiv_etale` | new-proved |
| ALGD-C2-SHEAF2-16 | `ProjectEpisteme.AlgD.Sheaf2.etale_tfae` | new-proved |
| ALGD-C2-SHEAF2-17 | `ProjectEpisteme.AlgD.Sheaf2.counit_leg` | new-proved |
| ALGD-C2-SHEAF2-18 | `ProjectEpisteme.AlgD.Sheaf2.sections_isSheaf` | new-proved |
| ALGD-C2-SHEAF2-R10 | `ProjectEpisteme.AlgD.Sheaf2.sheafification_spec` | new-proved |
| ALGD-C2-SHEAF2-D07 | `ProjectEpisteme.AlgD.Sheaf2.sheafification` | new-proved |
| ALGD-C2-SHEAF2-19 | `ProjectEpisteme.AlgD.Sheaf2.sheafify_universal` | existing |
| ALGD-C2-SHEAF2-20 | `ProjectEpisteme.AlgD.Sheaf2.sheafify_stalk` | bridged |
| ALGD-C2-SHEAF2-21 | `ProjectEpisteme.AlgD.Sheaf2.constant_sheaf` | new-proved |
| ALGD-C2-SHEAF2-22 | `ProjectEpisteme.AlgD.Sheaf2.locallyConstant_iff` | new-proved |
| ALGD-C2-SHEAF2-D08 | `ProjectEpisteme.AlgD.Sheaf2.restrict_obj` | bridged |
| ALGD-C2-SHEAF2-D09 | `ProjectEpisteme.AlgD.Sheaf2.IsLocallyConstantSheaf` | new-proved |
| ALGD-C2-SHEAF2-D10 | `ProjectEpisteme.AlgD.Sheaf2.isCoveringMapSrc_iff` | bridged |
| ALGD-C2-SHEAF2-R11 | `ProjectEpisteme.AlgD.Sheaf2.isEtaleBundle_of_isCoveringMap` | new-proved |
| ALGD-C2-SHEAF2-23 | `ProjectEpisteme.AlgD.Sheaf2.isLocallyConstantSheaf_iff` | new-proved |
| ALGD-C2-SHEAF2-24 | `ProjectEpisteme.AlgD.Sheaf2.skyscraper_spec` | bridged |
| ALGD-C2-SIMPLEX-D01 | `ProjectEpisteme.AlgD.Simplex.toCat_fullSubcategory` | bridged |
| ALGD-C2-SIMPLEX-D02 | `ProjectEpisteme.AlgD.Simplex.sSet_stdSimplex` | bridged |
| ALGD-C2-SIMPLEX-R01 | `ProjectEpisteme.AlgD.Simplex.isColimit_stdSimplex` | existing |
| ALGD-C2-SIMPLEX-D03 | `ProjectEpisteme.AlgD.Simplex.realization_singular` | bridged |
| ALGD-C2-SIMPLEX-R02 | `ProjectEpisteme.AlgD.Simplex.realization_stdSimplex` | existing |
| ALGD-C2-SIMPLEX-D04 | `ProjectEpisteme.AlgD.Simplex.nerve_adjunction` | bridged |
| ALGD-C2-SIMPLEX-D05 | `ProjectEpisteme.AlgD.Simplex.δ_σ_spec` | bridged |
| ALGD-C2-SIMPLEX-01 | `ProjectEpisteme.AlgD.Simplex.mem_of_δ_σ` | existing |
| ALGD-C2-SIMPLEX-02 | `ProjectEpisteme.AlgD.Simplex.cosimplicial_identities` | existing |
| ALGD-C2-SIMPLEX-R03 | `ProjectEpisteme.AlgD.Simplex.simplicial_identities` | new-proved |
| ALGD-C2-SIMPLEX-D06 | `ProjectEpisteme.AlgD.Simplex.generated_spec` | bridged |
| ALGD-C2-SIMPLEX-03 | `ProjectEpisteme.AlgD.Simplex.generated_obj` | new-proved |
| ALGD-C2-SIMPLEX-04 | `ProjectEpisteme.AlgD.Simplex.hom_ext_of_generated` | new-proved |
| ALGD-C2-SIMPLEX-05 | `ProjectEpisteme.AlgD.Simplex.stdSimplex_generated` | new-proved |
| ALGD-C2-SIMPLEX-06 | `ProjectEpisteme.AlgD.Simplex.face_generated` | bridged |
| ALGD-C2-SIMPLEX-D07 | `ProjectEpisteme.AlgD.Simplex.boundary_eq_generated` | bridged |
| ALGD-C2-SIMPLEX-D08 | `ProjectEpisteme.AlgD.Simplex.horn_eq_generated` | bridged |
| ALGD-C2-SIMPLEX-07 | `ProjectEpisteme.AlgD.Simplex.IsDownClosed` | new-proved |
| ALGD-C2-SIMPLEX-D09 | `ProjectEpisteme.AlgD.Simplex.simplexSub_spec` | bridged |
| ALGD-C2-SIMPLEX-08 | `ProjectEpisteme.AlgD.Simplex.realMap_face` | new-proved |
| ALGD-C2-SIMPLEX-09 | `ProjectEpisteme.AlgD.Simplex.realMap_homOfLE` | new-proved |
| ALGD-C2-SIMPLEX-10 | `ProjectEpisteme.AlgD.Simplex.realMap_simplexSub` | new-proved |
| ALGD-C2-SIMPLEX-11 | `ProjectEpisteme.AlgD.Simplex.boundary_realization_sphere` | new-proved |
| ALGD-C2-SIMPLEX-D10 | `ProjectEpisteme.AlgD.Simplex.kanComplex_iff` | bridged |
| ALGD-C2-SIMPLEX-12 | `ProjectEpisteme.AlgD.Simplex.sing_kanComplex` | new-proved |
| ALGD-C2-SIMPLEX-R04 | `ProjectEpisteme.AlgD.Simplex.nerve_faces` | existing |
| ALGD-C2-SIMPLEX-R05 | `ProjectEpisteme.AlgD.Simplex.simplex_pictures` | new-proved |
| ALGD-C2-SIMPLEX-D11 | `ProjectEpisteme.AlgD.Simplex.gamma_spec` | bridged |
| ALGD-C2-SIMPLEX-R06 | `ProjectEpisteme.AlgD.Simplex.gamma_composite` | new-proved |
| ALGD-C2-SIMPLEX-13 | `ProjectEpisteme.AlgD.Simplex.nerve_hom_ext` | bridged |
| ALGD-C2-SIMPLEX-14 | `ProjectEpisteme.AlgD.Simplex.nerve_three_simplex` | new-proved |
| ALGD-C2-SIMPLEX-15 | `ProjectEpisteme.AlgD.Simplex.horn_three_examples` | new-proved |
| ALGD-C2-SIMPLEX-17 | `ProjectEpisteme.AlgD.Simplex.nerve_horn_hom_ext` | bridged |
| ALGD-C2-SIMPLEX-D12 | `ProjectEpisteme.AlgD.Simplex.IsAbsoluteColimit` | new-proved |
| ALGD-C2-SIMPLEX-18 | `ProjectEpisteme.AlgD.Simplex.isAbsolutePushout_of_sections` | new-proved |
| ALGD-C2-SIMPLEX-D13 | `ProjectEpisteme.AlgD.Simplex.degenerate_spec` | bridged |
| ALGD-C2-SIMPLEX-19 | `ProjectEpisteme.AlgD.Simplex.eilenberg_zilber` | existing |
| ALGD-C2-SIMPLEX-D14 | `ProjectEpisteme.AlgD.Simplex.hasDimension_spec` | bridged |
| ALGD-C2-SIMPLEX-20 | `ProjectEpisteme.AlgD.Simplex.hasDimensionLE_of_generated` | new-proved |
| ALGD-C2-SIMPLEX-21 | `ProjectEpisteme.AlgD.Simplex.stdSimplex_hasDimension` | new-proved |
| ALGD-C2-SIMPLEX-22 | `ProjectEpisteme.AlgD.Simplex.degenerate_map` | existing |
| ALGD-C2-SIMPLEX-23 | `ProjectEpisteme.AlgD.Simplex.nonDegenerate_map_of_bijective` | new-proved |
| ALGD-C2-SIMPLEX-24 | `ProjectEpisteme.AlgD.Simplex.hasDimension_iff_of_iso` | existing |
| ALGD-C2-SIMPLEX-25 | `ProjectEpisteme.AlgD.Simplex.hasDimensionLE_of_isColimit` | existing |
| ALGD-C2-SIMPLEX-26 | `ProjectEpisteme.AlgD.Simplex.prod_degenerate_iff` | new-proved |
| ALGD-C2-SIMPLEX-27 | `ProjectEpisteme.AlgD.Simplex.hasDimensionLE_prod` | existing |
| ALGD-C2-SIMPLEX-28 | `ProjectEpisteme.AlgD.Simplex.stdSimplex_one_prod_one` | new-proved |
| ALGD-C2-SIMPLEX-29 | `ProjectEpisteme.AlgD.Simplex.stdSimplex_one_prod_two` | new-proved |
| ALGD-C2-SIMPLEX-D15 | `ProjectEpisteme.AlgD.Simplex.truncation_spec` | bridged |
| ALGD-C2-SIMPLEX-R07 | `ProjectEpisteme.AlgD.Simplex.sk_cosk_idempotent` | new-proved |
| ALGD-C2-SIMPLEX-30 | `ProjectEpisteme.AlgD.Simplex.isIso_skAdj_counit_app_app` | new-proved |
| ALGD-C2-SIMPLEX-31 | `ProjectEpisteme.AlgD.Simplex.sk_hasDimensionLE` | new-proved |
| ALGD-C2-SIMPLEX-32 | `ProjectEpisteme.AlgD.Simplex.mono_skCounit` | new-proved |
| ALGD-C2-SIMPLEX-D16 | `ProjectEpisteme.AlgD.Simplex.isSkeletal_iff` | new-proved |
| ALGD-C2-SIMPLEX-34 | `ProjectEpisteme.AlgD.Simplex.isSkeletal_iff` | new-proved |
| ALGD-C2-SIMPLEX-35 | `ProjectEpisteme.AlgD.Simplex.isSkeletal_iff_hasDimensionLE` | new-proved |
| ALGD-C2-SIMPLEX-36 | `ProjectEpisteme.AlgD.Simplex.isIso_of_bijective_le` | new-proved |
| ALGD-C2-SIMPLEX-37 | `ProjectEpisteme.AlgD.Simplex.sk_eq_generated` | new-proved |
| ALGD-C2-SIMPLEX-R08 | `ProjectEpisteme.AlgD.Simplex.sk_chain` | new-proved |
| ALGD-C2-SIMPLEX-38 | `ProjectEpisteme.AlgD.Simplex.range_skCounit_stdSimplex` | new-proved |
| ALGD-C2-SIMPLEX-39 | `ProjectEpisteme.AlgD.Simplex.exists_factor_skCounit` | new-proved |
| ALGD-C2-SIMPLEX-40 | `ProjectEpisteme.AlgD.Simplex.isPushout_of_app` | new-proved |
| ALGD-C2-SIMPLEX-41 | `ProjectEpisteme.AlgD.Simplex.sk_isPushout` | bridged |
| ALGD-C2-SIMPLEX-42 | `ProjectEpisteme.AlgD.Simplex.square_boundary` | new-proved |
| ALGD-C2-SIMPLEX-R09 | `ProjectEpisteme.AlgD.Simplex.cosk_obj_equiv` | new-proved |
| ALGD-C2-SIMPLEX-44 | `ProjectEpisteme.AlgD.Simplex.coskAdj_unit_app_app_eq` | new-proved |
| ALGD-C2-SIMPLEX-45 | `ProjectEpisteme.AlgD.Simplex.isIso_coskAdj_unit_app_app` | new-proved |
| ALGD-C2-SIMPLEX-D17 | `ProjectEpisteme.AlgD.Simplex.isCoskeletal_iff_isIso` | bridged |
| ALGD-C2-SIMPLEX-46 | `ProjectEpisteme.AlgD.Simplex.isCoskeletal_iff_exists` | new-proved |
| ALGD-C2-SIMPLEX-47 | `ProjectEpisteme.AlgD.Simplex.nerve_isCoskeletal` | existing |
| ALGD-C2-SIMPLEX-48 | `ProjectEpisteme.AlgD.Simplex.existsUnique_horn_filler` | new-proved |
| ALGD-C2-SIMPLEX-49 | `ProjectEpisteme.AlgD.Simplex.nerve_iff` | new-proved |
| ALGD-C2-SIMPLEX-R10 | `ProjectEpisteme.AlgD.Simplex.nerve_iff_of_isCoskeletal` | new-proved |
| ALGD-C2-SIMPLEX-D18 | `ProjectEpisteme.AlgD.Simplex.quasicategory_iff` | bridged |
| ALGD-C2-SIMPLEX-R11 | `ProjectEpisteme.AlgD.Simplex.quasicategory_of_kanComplex_of_nerve` | existing |
| ALGD-SUP-KANSHORT-D02 | `ProjectEpisteme.AlgD.CatEquivalence.natTrans_iff` | existing |
| ALGD-SUP-KANSHORT-D03 | `ProjectEpisteme.AlgD.Nat.vcomp_app` | existing |
| ALGD-SUP-KANSHORT-D04 | `ProjectEpisteme.AlgD.Nat.functorCategory_hom_id_comp` | existing |
| ALGD-SUP-KANSHORT-D05 | `ProjectEpisteme.AlgD.Nat.whiskerRight_app` | existing |
| ALGD-SUP-KANSHORT-D06 | `ProjectEpisteme.AlgD.Nat.whiskerLeft_app` | existing |
| ALGD-SUP-KANSHORT-D07 | `ProjectEpisteme.AlgD.Nat.horizontal_composites_eq` | bridged |
| ALGD-SUP-KANSHORT-D08 | `ProjectEpisteme.AlgD.Yoneda.homFunctor_obj_map` | existing |
| ALGD-SUP-KANSHORT-R01 | `ProjectEpisteme.AlgD.Yoneda.homFunctor_map_id_comp` | existing |
| ALGD-SUP-KANSHORT-D09 | `CategoryTheory.yoneda` | existing |
| ALGD-SUP-KANSHORT-D10 | `CategoryTheory.yoneda` | existing |
| ALGD-SUP-KANSHORT-03 | `ProjectEpisteme.AlgD.Yoneda.yoneda_bijective` | existing |
| ALGD-SUP-KANSHORT-04 | `ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_yoneda_iso` | existing |
| ALGD-SUP-KANSHORT-05 | `ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_natural_equiv_hom_to` | bridged |
| ALGD-SUP-KANSHORT-06 | `ProjectEpisteme.AlgD.Yoneda.nonempty_iso_of_natural_equiv_hom_from` | bridged |
| ALGD-SUP-KANSHORT-D11 | `ProjectEpisteme.AlgD.CommaCategory.comma_category` | existing |
| ALGD-SUP-KANSHORT-07 | `ProjectEpisteme.AlgD.CommaCategory.comma_id_fromPUnit` | existing |
| ALGD-SUP-KANSHORT-D12 | `ProjectEpisteme.AlgD.CommaCategory.projections` | existing |
| ALGD-SUP-KANSHORT-08 | `ProjectEpisteme.AlgD.CommaCategory.universal_property` | new-proved |
| ALGD-SUP-KANSHORT-D14 | `ProjectEpisteme.AlgD.Limit.limit_iff_terminal_colimit_iff_initial` | bridged |
| ALGD-SUP-KANSHORT-D15 | `ProjectEpisteme.AlgD.Limit.completeness_definitions` | existing |
| ALGD-SUP-KANSHORT-R02 | `ProjectEpisteme.AlgD.Limit.types_colimit` | bridged |
| ALGD-SUP-KANSHORT-R03 | `AddCommGrpCat.hasColimitsOfSize` | existing |
| ALGD-SUP-KANSHORT-D16 | `ProjectEpisteme.AlgD.Limit.commutes_with_colimit_iff` | bridged |
| ALGD-SUP-KANSHORT-D17 | `ProjectEpisteme.AlgD.Adjoint.HomSetAdjunction` | bridged |
| ALGD-SUP-KANSHORT-09 | `ProjectEpisteme.AlgD.Adjoint.free_abelian_group` | bridged |
| ALGD-SUP-KANSHORT-10 | `ProjectEpisteme.AlgD.Kan.prodRightAdjunction` | new-proved |
| ALGD-SUP-KANSHORT-11 | `ProjectEpisteme.AlgD.Adjoint.counit_dual` | bridged |
| ALGD-SUP-KANSHORT-12 | `ProjectEpisteme.AlgD.Adjoint.leftAdjoint_preserves_colimit` | existing |
| ALGD-SUP-KANSHORT-D18 | `ProjectEpisteme.AlgD.Kan.isLeftKanExtension_iff` | bridged |
| ALGD-SUP-KANSHORT-D19 | `ProjectEpisteme.AlgD.Kan.isRightKanExtension_iff` | bridged |
| ALGD-SUP-KANSHORT-13 | `ProjectEpisteme.AlgD.Kan.colimit_iff_isLeftKanExtension` | bridged |
| ALGD-SUP-KANSHORT-14 | `ProjectEpisteme.AlgD.Kan.pointwise_leftKanExtension` | existing |
| ALGD-SUP-KANSHORT-15 | `ProjectEpisteme.AlgD.Kan.hasLeftKanExtension_of_cocomplete` | existing |
| ALGD-SUP-KANSHORT-R04 | `ProjectEpisteme.AlgD.Kan.lan_ran_adjunction` | existing |
| ALGD-SUP-KANSHORT-D21 | `ProjectEpisteme.AlgD.Nat.precomposition_obj_map` | existing |
| ALGD-SUP-KANSHORT-16 | `ProjectEpisteme.AlgD.Kan.pointwise_rightKanExtension` | existing |
| ALGD-SUP-KANSHORT-R05 | `ProjectEpisteme.AlgD.Kan.hasRightKanExtension_of_complete` | existing |
| ALGD-SUP-KANSHORT-R06 | `ProjectEpisteme.AlgD.Kan.lan_ran_adjunction` | existing |
| ALGD-SUP-KANSHORT-17 | `ProjectEpisteme.AlgD.Kan.preimage_adjoints` | bridged |
| ALGD-SUP-KANSHORT-18 | `ProjectEpisteme.AlgD.Kan.pullback_pushforward` | existing |
| ALGD-SUP-KANSHORT-19 | `ProjectEpisteme.AlgD.Kan.pullback_obj_iso_colimit` | bridged |
| ALGD-SUP-KANSHORT-R07 | `ProjectEpisteme.AlgD.Kan.leftKanExtension_not_pointwise` | new-proved |
| ALGD-SUP-KANSHORT-D22 | `ProjectEpisteme.AlgD.Kan.coconeAt_eq` | existing |
| ALGD-SUP-KANSHORT-20 | `ProjectEpisteme.AlgD.Kan.pointwise_tfae` | new-proved |
| ALGD-SUP-KANSHORT-21 | `ProjectEpisteme.AlgD.Kan.restrictYoneda_isPointwise` | new-proved |
| ALGD-SUP-KANSHORT-22 | `ProjectEpisteme.AlgD.Kan.yoneda_lan_yoneda` | existing |
| ALGD-SUP-KANSHORT-23 | `ProjectEpisteme.AlgD.Kan.presheaf_colimit_of_representables` | existing |
| ALGD-SUP-KANSHORT-24 | `ProjectEpisteme.AlgD.Kan.universal_adjunction` | new-proved |
| ALGD-SUP-KANSHORT-25 | `ProjectEpisteme.AlgD.Kan.adjunction_eq_universal` | new-proved |
| ALGD-SUP-KANSHORT-26 | `ProjectEpisteme.AlgD.Kan.types_adjunction` | new-proved |
| ALGD-SUP-KANSHORT-27 | `ProjectEpisteme.AlgD.Kan.types_op_adjunction` | new-proved |
| ALGD-SUP-KANSHORT-28 | `ProjectEpisteme.AlgD.Kan.limit_iso_hom_const` | existing |
| ALGD-SUP-KANSHORT-29 | `ProjectEpisteme.AlgD.Sheaf2.sheaf_equiv_etale` | new-proved |
| ALGD-SUP-KANSHORT-D24 | `ProjectEpisteme.AlgD.Simplex.toCat_fullSubcategory` | bridged |
| ALGD-SUP-KANSHORT-D25 | `ProjectEpisteme.AlgD.Simplex.sSet_stdSimplex` | bridged |
| ALGD-SUP-KANSHORT-D26 | `ProjectEpisteme.AlgD.Simplex.sSet_stdSimplex` | bridged |
| ALGD-SUP-KANSHORT-R08 | `ProjectEpisteme.AlgD.Simplex.isColimit_stdSimplex` | existing |
| ALGD-SUP-KANSHORT-D27 | `ProjectEpisteme.AlgD.Simplex.realization_singular` | bridged |
| ALGD-SUP-KANSHORT-R09 | `ProjectEpisteme.AlgD.Simplex.realization_stdSimplex` | existing |
| ALGD-SUP-KANSHORT-D28 | `ProjectEpisteme.AlgD.Simplex.nerve_adjunction` | bridged |
<!-- END GENERATED: verified -->

Every project declaration depends only on `[propext, Classical.choice, Quot.sound]`. Two mechanisms check this: `checks/AxiomAudit.lean` covers the whole library and the mathlib declarations named above, and the `#guard_msgs` blocks in each source module cover the individual source items. `checks/LedgerDeclarations.lean` checks that each declaration named above exists and that the docstring of each project declaration starts with its ledger IDs.

## Known gaps flagged during cataloging

The first pass identified the following gaps in the pinned library and qualifications in the sources. The individual ledgers record which gaps have since been filled.

- **Isomorphisms of categories.** mathlib provides `IsoCat` and `Functor.IsIso`. NAT and COMMA show how to prove that a comparison functor is full, faithful and bijective on objects. LIMIT-05, -07 and -08, CONSTR-01 and -04–06, and INTRO-19 and -28 now have verified declarations.
- **Not in mathlib**
  - General subcategories. Used by CONSTR-D06 and -08, -10, -11.
  - Skeletons as full subcategories and their uniqueness (EQUIV-D07, -19, -20).
  - Kan lifts and absolute Kan extensions for functors (KAN-D04, -D07, -D08). They are verified as new work; mathlib has them only for bicategories.
  - The characterization of presheaf categories by small projective, strongly generating subcategories (KAN-51), and the hom-set form of pointwise Kan extensions (KAN-24, -25). Both are verified as new work.
  - Kan extensions along a composite (AFT-04, -05), the left-adjoint form of the general adjoint functor theorem (AFT-10), well-copowered categories through quotient objects (AFT-D06, -15, -17) and adjoint functors from small dense subcategories (AFT-24). They are verified as new work or bridges.
  - Fubini's theorem for ends and the interchange of ends and of coends (END-04, -R01), and the (co)end formulas for pointwise Kan extensions (END-09, -R06). They are verified as new work.
  - Absolute colimits and the absolute pushouts of 補題 18 (SIMPLEX-D12, -18), the subset generated by a set of simplices (SIMPLEX-D06, -03, -04), n-skeletal simplicial sets and the idempotency of Sk_n ⊣ Csk_n (SIMPLEX-D16, -R07, -34), and unique horn fillers in 2-coskeletal simplicial sets (SIMPLEX-48). They are verified as new work.
  - In SIMPLEX: \|∂Δ^n\| ≅ S^{n−1} (SIMPLEX-08–11), Sing(S) is a Kan complex (SIMPLEX-12), Sk_n X ≅ X.skeleton (n + 1) and dim(Sk_n X) ≤ n (SIMPLEX-31, -37), and the characterization of nerves by unique inner horn fillers (SIMPLEX-49). They are verified as new work; three of them are TODOs in mathlib.
  - In SHEAF2: the étale space as the pointwise left Kan extension y†F (SHEAF2-R06–R09, -12, -13), sheaves as the presheaves with η_P invertible (SHEAF2-14), the equivalence Sh(X) ≃ Etale(X) (SHEAF2-15), the characterization of étale bundles (SHEAF2-16), the sheafification adjunction L = F†y ∘ y†F (SHEAF2-R10) and locally constant sheaves as covering maps (SHEAF2-23). They are verified as new work; mathlib has the étale space (`TopCat.Presheaf.EtaleSpace`) with its topology, but not the adjunction or the equivalence.
  - The free lattice (ADJOINT-53), the category Ban_1 with ℓ¹ as its free object (ADJOINT-55), the category of unital commutative C*-algebras with the bundled Gelfand duality (EQUIV-03; a TODO in mathlib), the equivalence between the simplex category and its presentation by generators and relations (SIMPLEX-R03; announced in mathlib), and the codensity monad (ISBELL-03). They are verified as new work.
- **Topology and algebra prerequisites**
  - INTRO-10 now verifies π₁ as a functor on pointed spaces, and CONSTR-07 verifies the description of pointed spaces as an under category.
  - Seifert–van Kampen for groupoids (FUNDGPD-10, -11). Both rows are `blocked`. The subdivision argument for path classes is proved in `FundamentalGroupoidVanKampen.lean`; the functors on basepoint sets and the pushout statements are not.
  - UNIV-14 and LIMIT-11 now verify the p-adic integers as a limit in Set.
  - EQUIV-03 now verifies Gelfand–Naimark as an equivalence, with a new category of unital commutative C*-algebras and the comparison between characters and maximal ideals with the hull–kernel topology.
  - Algebraic examples in ADJOINT: 例 52 is `blocked`, since mathlib has no Henselization. 例 53 and 例 55 are verified with a new free lattice and a new category Ban_1 of Banach spaces and linear contractions.
- **Source issues**
  - Typos in adjoint.pdf, limit.pdf and nat.pdf (例 4).
  - A missing boundedness hypothesis in UNIV-13 and LIMIT-10.
  - A missing nonemptiness hypothesis in SHEAF 例 6.
  - A missing injectivity hypothesis in ADJOINT 例 51.
  - A missing commutativity hypothesis in ADJOINT 例 50.
  - A missing hypothesis in AFT 補題 5 (H must commute with F†E); the printed statement is refuted in Lean and the corrected one is verified.
  - In SIMPLEX: footnote 8 calls every element of X_0 degenerate (it means nondegenerate); 補題 13 needs n ≥ 1; 補題 18 lists an unused hypothesis.
  - In SHEAF2: 例 9 omits x ∈ W from the germ relation; in 命題 16 (3)⇒(1) the open set O′ := O ∩ f⁻¹(V) need not lie in s(V) (it must also require s(f(b)) ∈ O), and the open map there is ε_f, not h.
