# OEIS Contributions — Mus'ab Banat

Clean, self-contained programs, verified b-files, and explicit certificate files for my extensions to the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/).

- **Sequences covered:** 51 (43 published, 3 proposed, 5 ready)
- **New verified terms:** +6,073
- **Verification standard:** Every extension is cross-checked by independent methods (dual solvers, exhaustive small-`n` verification, published OEIS prefixes, and complement identities where applicable).

## Directory Layout

Each folder `Axxxxxx/` contains:
- `bxxxxxx.txt` — ASCII OEIS b-file with attribution and trailing blank line.
- `axxxxxx.txt` — explicit witness/certificate file (when applicable).
- Standalone solver source file(s) (`.cpp` / `.py`) and, where available, tested PARI/GP scripts (`.gp`).

## Compiling C++ Solvers

Most C++ solvers compile directly with `g++ -O3` (add `-fopenmp` if the file uses OpenMP):

```bash
g++ -O3 A322367/disconnected_partitions_a322367.cpp -o /tmp/a322367
g++ -O3 -fopenmp A382427/constant_blocks_a382427_a382301.cpp -o /tmp/a382427
g++ -O3 A322390/vconn1_partitions_a322390.cpp -o /tmp/a322390
g++ -O3 A322335/twoedge_and_econn1_a322335_a322391.cpp -o /tmp/a322335
g++ -O3 A384392/max_refined_a384392.cpp -o /tmp/a384392
g++ -O3 A384318/max_ref_strict_a384318_a384319.cpp -o /tmp/a384318
g++ -O3 A384317/disjoint_strict_a384317_a383710.cpp -o /tmp/a384317
```

## Index of Sequences

| Sequence | Status | Previous | Extended | Wave | Files |
| :--- | :--- | :--- | :--- | :---: | :--- |
| [A020328](https://oeis.org/A020328) | Published | 1..12 | 1..20 (+8) | 4 | [`b020328.txt`](A020328/b020328.txt), [`five_reciprocals_a020328.cpp`](A020328/five_reciprocals_a020328.cpp) |
| [A038034](https://oeis.org/A038034) | Published | 1..34 | 1..90 (+56) | 5 | [`b038034.txt`](A038034/b038034.txt), [`egf_padic_compositions.cpp`](A038034/egf_padic_compositions.cpp) |
| [A092667](https://oeis.org/A092667) | Published | 1..34 | 1..90 (+56) | 6 | [`b092667.txt`](A092667/b092667.txt), [`egf_padic_compositions.cpp`](A092667/egf_padic_compositions.cpp) |
| [A100871](https://oeis.org/A100871) | Published | 1..62 | 1..200 (+138) | 1 | [`b100871.txt`](A100871/b100871.txt), [`a100871.txt`](A100871/a100871.txt), [`min_denom_sum.cpp`](A100871/min_denom_sum.cpp) |
| [A107754](https://oeis.org/A107754) | Published | 1..32 | 1..44 (+12) | 6 | [`b107754.txt`](A107754/b107754.txt), [`roots_of_unity_a107754.cpp`](A107754/roots_of_unity_a107754.cpp) |
| [A107861](https://oeis.org/A107861) | Proposed | 1..32 | 1..69 (+37) | 7 | [`b107861.txt`](A107861/b107861.txt), [`roots_distinct_a107861.py`](A107861/roots_distinct_a107861.py) |
| [A108417](https://oeis.org/A108417) | Published | 0..24 | 0..31 (+7) | 6 | [`b108417.txt`](A108417/b108417.txt), [`roots_abs1_a108417.cpp`](A108417/roots_abs1_a108417.cpp) |
| [A213062](https://oeis.org/A213062) | Published | 1..24 | 1..40 (+16) | 2 | [`b213062.txt`](A213062/b213062.txt), [`a213062.txt`](A213062/a213062.txt), [`min_unit_sum_1.cpp`](A213062/min_unit_sum_1.cpp) |
| [A227847](https://oeis.org/A227847) | Published | 1..16 | 1..19 (+3) | 6 | [`b227847.txt`](A227847/b227847.txt), [`scess_pair_a227847.cpp`](A227847/scess_pair_a227847.cpp) |
| [A237586](https://oeis.org/A237586) | Published | 1..7 | 1..50 (+43) | 9 | [`b237586.txt`](A237586/b237586.txt), [`a237586_1.txt`](A237586/a237586_1.txt), [`coprime_grid_a237586.cpp`](A237586/coprime_grid_a237586.cpp) |
| [A293627](https://oeis.org/A293627) | Published | 1..22 | 1..65 (+43) | 7 | [`b293627.txt`](A293627/b293627.txt), [`knapsack_fact_a293627.cpp`](A293627/knapsack_fact_a293627.cpp) |
| [A294150](https://oeis.org/A294150) | Published | 1..22 | 1..88 (+66) | 9 | [`b294150.txt`](A294150/b294150.txt), [`knapsack_both_a294150.cpp`](A294150/knapsack_both_a294150.cpp) |
| [A318403](https://oeis.org/A318403) | Published | 0..12 | 0..55 (+43) | 11 | [`b318403.txt`](A318403/b318403.txt), [`connected_clutters_a318403.cpp`](A318403/connected_clutters_a318403.cpp) |
| [A318915](https://oeis.org/A318915) | Published | 0..30 | 0..70 (+40) | 10 | [`b318915.txt`](A318915/b318915.txt), [`joining_partitions_a318915.cpp`](A318915/joining_partitions_a318915.cpp) |
| [A320052](https://oeis.org/A320052) | Published | 0..12 | 0..56 (+44) | 8 | [`b320052.txt`](A320052/b320052.txt), [`prodsum_a320052.cpp`](A320052/prodsum_a320052.cpp) |
| [A320053](https://oeis.org/A320053) | Published | 0..12 | 0..70 (+58) | 10 | [`b320053.txt`](A320053/b320053.txt), [`spanning_sumprod_a320053.cpp`](A320053/spanning_sumprod_a320053.cpp) |
| [A320054](https://oeis.org/A320054) | Published | 0..12 | 0..70 (+58) | 10 | [`b320054.txt`](A320054/b320054.txt), [`spanning_prodsum_a320054.cpp`](A320054/spanning_prodsum_a320054.cpp) |
| [A320423](https://oeis.org/A320423) | Published | 0..30 | 0..47 (+17) | 9 | [`b320423.txt`](A320423/b320423.txt), [`coprime_partitions_a320423.cpp`](A320423/coprime_partitions_a320423.cpp) |
| [A321419](https://oeis.org/A321419) | Published | 0..15 | 0..160 (+145) | 8 | [`b321419.txt`](A321419/b321419.txt), [`cyclotomic_zero_a321419.py`](A321419/cyclotomic_zero_a321419.py) |
| [A322335](https://oeis.org/A322335) | Proposed | 1..45 | 1..140 (+95) | 13 | [`b322335.txt`](A322335/b322335.txt), [`twoedge_and_econn1_a322335_a322391.cpp`](A322335/twoedge_and_econn1_a322335_a322391.cpp), [`A322335.gp`](A322335/A322335.gp) |
| [A322367](https://oeis.org/A322367) | Published | 0..30 | 0..180 (+150) | 12 | [`b322367.txt`](A322367/b322367.txt), [`disconnected_partitions_a322367.cpp`](A322367/disconnected_partitions_a322367.cpp), [`A322367.gp`](A322367/A322367.gp) |
| [A322387](https://oeis.org/A322387) | Published | 1..42 | 1..160 (+118) | 12 | [`b322387.txt`](A322387/b322387.txt), [`twovconn_partitions_a322387.cpp`](A322387/twovconn_partitions_a322387.cpp), [`A322387.gp`](A322387/A322387.gp) |
| [A322390](https://oeis.org/A322390) | Published | 1..40 | 1..160 (+120) | 13 | [`b322390.txt`](A322390/b322390.txt), [`vconn1_partitions_a322390.cpp`](A322390/vconn1_partitions_a322390.cpp), [`A322390.gp`](A322390/A322390.gp) |
| [A322391](https://oeis.org/A322391) | Ready | 1..30 | 1..140 (+110) | 13 | [`b322391.txt`](A322391/b322391.txt), [`twoedge_and_econn1_a322335_a322391.cpp`](A322391/twoedge_and_econn1_a322335_a322391.cpp), [`A322391.gp`](A322391/A322391.gp) |
| [A325620](https://oeis.org/A325620) | Published | 1..60 | 1..1000 (+940) | 8 | [`b325620.txt`](A325620/b325620.txt), [`factorial_int_a325620.py`](A325620/factorial_int_a325620.py) |
| [A326033](https://oeis.org/A326033) | Published | 1..60 | 1..160 (+100) | 10 | [`b326033.txt`](A326033/b326033.txt), [`maximal_knapsack_a326033.cpp`](A326033/maximal_knapsack_a326033.cpp) |
| [A329632](https://oeis.org/A329632) | Published | 0..40 | 0..200 (+160) | 11 | [`b329632.txt`](A329632/b329632.txt), [`connected_indivisible_a329632.cpp`](A329632/connected_indivisible_a329632.cpp) |
| [A365660](https://oeis.org/A365660) | Published | 0..43 | 0..65 (+22) | 7 | [`b365660.txt`](A365660/b365660.txt), [`submultiset_a365660.cpp`](A365660/submultiset_a365660.cpp) |
| [A366127](https://oeis.org/A366127) | Published | 1..11 | 1..1000 (+989) | 11 | [`b366127.txt`](A366127/b366127.txt), [`incomplete_multisets_a366127.cpp`](A366127/incomplete_multisets_a366127.cpp) |
| [A366129](https://oeis.org/A366129) | Published | 1..42 | 1..1000 (+958) | 11 | [`b366129.txt`](A366129/b366129.txt), [`incomplete_sets_a366129.cpp`](A366129/incomplete_sets_a366129.cpp) |
| [A366130](https://oeis.org/A366130) | Published | 0..32 | 0..84 (+52) | 5 | [`b366130.txt`](A366130/b366130.txt), [`subset_sum_nplus1_a366130.cpp`](A366130/subset_sum_nplus1_a366130.cpp) |
| [A377284](https://oeis.org/A377284) | Published | 1..8 | 1..12 (+4) | 1 | [`b377284.txt`](A377284/b377284.txt), [`padic_partitions.py`](A377284/padic_partitions.py), [`crt_padic_verify.cpp`](A377284/crt_padic_verify.cpp) |
| [A378269](https://oeis.org/A378269) | Published | 1..34 | 1..100 (+66) | 3 | [`b378269.txt`](A378269/b378269.txt), [`padic_partitions.py`](A378269/padic_partitions.py), [`crt_padic_verify.cpp`](A378269/crt_padic_verify.cpp) |
| [A378270](https://oeis.org/A378270) | Published | 1..24 | 1..76 (+52) | 2 | [`b378270.txt`](A378270/b378270.txt), [`padic_partitions.py`](A378270/padic_partitions.py), [`crt_padic_verify.cpp`](A378270/crt_padic_verify.cpp) |
| [A378271](https://oeis.org/A378271) | Published | 1..13 | 1..44 (+31) | 1 | [`b378271.txt`](A378271/b378271.txt), [`padic_partitions.py`](A378271/padic_partitions.py), [`crt_padic_verify.cpp`](A378271/crt_padic_verify.cpp) |
| [A379527](https://oeis.org/A379527) | Published | 1..16 | 1..34 (+18) | 3 | [`b379527.txt`](A379527/b379527.txt), [`compositions_solver.cpp`](A379527/compositions_solver.cpp) |
| [A379528](https://oeis.org/A379528) | Published | 1..13 | 1..24 (+11) | 5 | [`b379528.txt`](A379528/b379528.txt), [`egf_padic_compositions.cpp`](A379528/egf_padic_compositions.cpp) |
| [A379562](https://oeis.org/A379562) | Published | 1..5 | 1..13 (+8) | 3 | [`b379562.txt`](A379562/b379562.txt), [`compositions_solver.cpp`](A379562/compositions_solver.cpp) |
| [A382301](https://oeis.org/A382301) | Published | 0..25 | 0..85 (+60) | 12 | [`b382301.txt`](A382301/b382301.txt), [`constant_blocks_a382427_a382301.cpp`](A382301/constant_blocks_a382427_a382301.cpp), [`A382301.gp`](A382301/A382301.gp) |
| [A382427](https://oeis.org/A382427) | Published | 0..25 | 0..85 (+60) | 12 | [`b382427.txt`](A382427/b382427.txt), [`constant_blocks_a382427_a382301.cpp`](A382427/constant_blocks_a382427_a382301.cpp), [`A382427.gp`](A382427/A382427.gp) |
| [A383710](https://oeis.org/A383710) | Ready | 0..20 | 0..80 (+60) | 14 | [`b383710.txt`](A383710/b383710.txt), [`disjoint_strict_a384317_a383710.cpp`](A383710/disjoint_strict_a384317_a383710.cpp), [`A383710.gp`](A383710/A383710.gp) |
| [A384317](https://oeis.org/A384317) | Ready | 0..30 | 0..80 (+50) | 14 | [`b384317.txt`](A384317/b384317.txt), [`disjoint_strict_a384317_a383710.cpp`](A384317/disjoint_strict_a384317_a383710.cpp), [`A384317.gp`](A384317/A384317.gp) |
| [A384318](https://oeis.org/A384318) | Ready | 0..30 | 0..300 (+270) | 14 | [`b384318.txt`](A384318/b384318.txt), [`max_ref_strict_a384318_a384319.cpp`](A384318/max_ref_strict_a384318_a384319.cpp), [`A384318.gp`](A384318/A384318.gp) |
| [A384319](https://oeis.org/A384319) | Ready | 0..30 | 0..300 (+270) | 14 | [`b384319.txt`](A384319/b384319.txt), [`max_ref_strict_a384318_a384319.cpp`](A384319/max_ref_strict_a384318_a384319.cpp), [`A384319.gp`](A384319/A384319.gp) |
| [A384392](https://oeis.org/A384392) | Proposed | 0..30 | 0..200 (+170) | 13 | [`b384392.txt`](A384392/b384392.txt), [`max_refined_a384392.cpp`](A384392/max_refined_a384392.cpp), [`A384392.gp`](A384392/A384392.gp) |
| [A386820](https://oeis.org/A386820) | Published | 1..79 | 1..180 (+101) | 4 | [`b386820.txt`](A386820/b386820.txt), [`a386820.txt`](A386820/a386820.txt), [`erdos_319_a386820.cpp`](A386820/erdos_319_a386820.cpp) |
| [A389572](https://oeis.org/A389572) | Published | 1..24 | 1..62 (+38) | 8 | [`b389572.txt`](A389572/b389572.txt), [`a389572.txt`](A389572/a389572.txt), [`coprime_sq_a389572.cpp`](A389572/coprime_sq_a389572.cpp) |
| [A390393](https://oeis.org/A390393) | Published | 1..59 | 1..75 (+16) | 4 | [`b390393.txt`](A390393/b390393.txt), [`a390393.txt`](A390393/a390393.txt), [`erdos_300_a390393.cpp`](A390393/erdos_300_a390393.cpp) |
| [A391592](https://oeis.org/A391592) | Published | 1..54 | 1..74 (+20) | 5 | [`b391592.txt`](A391592/b391592.txt), [`a391592.txt`](A391592/a391592.txt), [`erdos_321_a391592.cpp`](A391592/erdos_321_a391592.cpp) |
| [A392387](https://oeis.org/A392387) | Published | 2..34 | 2..90 (+56) | 9 | [`b392387.txt`](A392387/b392387.txt), [`heisenberg_nullspace_a392387.cpp`](A392387/heisenberg_nullspace_a392387.cpp) |
| [A402159](https://oeis.org/A402159) | Published | 3..29 | 3..37 (+8) | 3 | [`b402159.txt`](A402159/b402159.txt), [`erdos_284_a402159.py`](A402159/erdos_284_a402159.py) |

---

## Authorship & AI Assistance Disclosure

- **Author:** Mus'ab Banat (Independent Researcher, ORCID: [0000-0001-9132-3849](https://orcid.org/0000-0001-9132-3849)).
- **AI Assistance Disclosure:** This repository and its accompanying documentation were developed by the sole human author with documented assistance from AI coding and mathematical-research assistants (*Google Antigravity* and *Google Gemini*) for code/script drafting, Lean 4 proof-tactic exploration, verification automation, and manuscript preparation. All mathematical claims, scope boundaries, limitations, and formal kernel audits are explicitly separated and independently reviewed.
