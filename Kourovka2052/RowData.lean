module

public import Kourovka2052.Program

@[expose] public section
namespace Kourovka2052
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
set_option linter.style.longLine false

theorem c3 : Good 3 [3] := primeRow (p:=3) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c5 : Good 5 [5] := primeRow (p:=5) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c7 : Good 7 [7] := primeRow (p:=7) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c9 : Good 9 [9] := primeRow (p:=3) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c11 : Good 11 [11] := primeRow (p:=11) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c13 : Good 13 [13] := primeRow (p:=13) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c15 : Good 15 [15] :=
  certify_ok (q:=5) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c17 : Good 17 [17] := primeRow (p:=17) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c19 : Good 19 [19] := primeRow (p:=19) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c21 : Good 21 [5, 21] :=
  certify_ok (q:=7) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c23 : Good 23 [23] := primeRow (p:=23) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c25 : Good 25 [25] := primeRow (p:=5) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c27 : Good 27 [27, 11] := primeRow (p:=3) (e:=3) (by decide +kernel) (by decide +kernel)
theorem c31 : Good 31 [31] := primeRow (p:=31) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c33 : Good 33 [33] :=
  certify_ok (q:=11) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c35 : Good 35 [35] :=
  certify_ok (q:=7) (e:=1) (h:=5) (r:=0) (consOk c5 nilOk) (by decide +kernel)
theorem c37 : Good 37 [37] := primeRow (p:=37) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c39 : Good 39 [7, 39] :=
  certify_ok (q:=13) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c43 : Good 43 [43] := primeRow (p:=43) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c45 : Good 45 [45] :=
  certify_ok (q:=5) (e:=1) (h:=9) (r:=0) (consOk c9 nilOk) (by decide +kernel)
theorem c49 : Good 49 [49] := primeRow (p:=7) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c51 : Good 51 [51] :=
  certify_ok (q:=17) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c55 : Good 55 [7, 55] :=
  certify_ok (q:=11) (e:=1) (h:=5) (r:=0) (consOk c5 nilOk) (by decide +kernel)
theorem c57 : Good 57 [9, 57] :=
  certify_ok (q:=19) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c61 : Good 61 [61] := primeRow (p:=61) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c63 : Good 63 [15, 63] :=
  certify_ok (q:=7) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c65 : Good 65 [65] :=
  certify_ok (q:=13) (e:=1) (h:=5) (r:=0) (consOk c5 nilOk) (by decide +kernel)
theorem c67 : Good 67 [67] := primeRow (p:=67) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c75 : Good 75 [11, 75] :=
  certify_ok (q:=5) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c25 nilOk)) (by decide +kernel)
theorem c93 : Good 93 [13, 93] :=
  certify_ok (q:=31) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c99 : Good 99 [99] :=
  certify_ok (q:=11) (e:=1) (h:=9) (r:=0) (consOk c9 nilOk) (by decide +kernel)
theorem c103 : Good 103 [103] := primeRow (p:=103) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c105 : Good 105 [25, 105] :=
  certify_ok (q:=7) (e:=1) (h:=15) (r:=0) (consOk c5 (consOk c15 nilOk)) (by decide +kernel)
theorem c111 : Good 111 [15, 111] :=
  certify_ok (q:=37) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c117 : Good 117 [21, 117] :=
  certify_ok (q:=13) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c121 : Good 121 [121] := primeRow (p:=11) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c125 : Good 125 [125, 29] := primeRow (p:=5) (e:=3) (by decide +kernel) (by decide +kernel)
theorem c129 : Good 129 [17, 129] :=
  certify_ok (q:=43) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c135 : Good 135 [55, 135] :=
  certify_ok (q:=5) (e:=1) (h:=27) (r:=0) (consOk c27 nilOk) (by decide +kernel)
theorem c147 : Good 147 [19, 35, 147] :=
  certify_ok (q:=7) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c7 (consOk c49 nilOk))) (by decide +kernel)
theorem c153 : Good 153 [153] :=
  certify_ok (q:=17) (e:=1) (h:=9) (r:=0) (consOk c9 nilOk) (by decide +kernel)
theorem c155 : Good 155 [11, 155] :=
  certify_ok (q:=31) (e:=1) (h:=5) (r:=0) (consOk c5 nilOk) (by decide +kernel)
theorem c163 : Good 163 [163] := primeRow (p:=163) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c165 : Good 165 [21, 165] :=
  certify_ok (q:=11) (e:=1) (h:=15) (r:=0) (consOk c3 (consOk c15 nilOk)) (by decide +kernel)
theorem c169 : Good 169 [169] := primeRow (p:=13) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c171 : Good 171 [11, 27, 171] :=
  certify_ok (q:=19) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c189 : Good 189 [29, 45, 77, 189] :=
  certify_ok (q:=7) (e:=1) (h:=27) (r:=0) (consOk c9 (consOk c27 nilOk)) (by decide +kernel)
theorem c195 : Good 195 [35, 195] :=
  certify_ok (q:=13) (e:=1) (h:=15) (r:=0) (consOk c5 (consOk c15 nilOk)) (by decide +kernel)
theorem c201 : Good 201 [25, 201] :=
  certify_ok (q:=67) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c215 : Good 215 [215] :=
  certify_ok (q:=43) (e:=1) (h:=5) (r:=0) (consOk c5 nilOk) (by decide +kernel)
theorem c225 : Good 225 [33, 225] :=
  certify_ok (q:=5) (e:=2) (h:=9) (r:=3) (consOk c3 (consOk c9 (consOk c25 nilOk))) (by decide +kernel)
theorem c237 : Good 237 [29, 237] :=
  certify_ok (q:=79) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c271 : Good 271 [271] := primeRow (p:=271) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c273 : Good 273 [33, 49, 65, 273] :=
  certify_ok (q:=13) (e:=1) (h:=21) (r:=0) (consOk c7 (consOk c21 nilOk)) (by decide +kernel)
theorem c275 : Good 275 [35, 275] :=
  certify_ok (q:=11) (e:=1) (h:=25) (r:=0) (consOk c5 (consOk c25 nilOk)) (by decide +kernel)
theorem c279 : Good 279 [39, 279] :=
  certify_ok (q:=31) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c287 : Good 287 [287] :=
  certify_ok (q:=41) (e:=1) (h:=7) (r:=0) (consOk c7 nilOk) (by decide +kernel)
theorem c289 : Good 289 [289] := primeRow (p:=17) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c297 : Good 297 [121, 297] :=
  certify_ok (q:=11) (e:=1) (h:=27) (r:=0) (consOk c27 nilOk) (by decide +kernel)
theorem c307 : Good 307 [307] := primeRow (p:=307) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c309 : Good 309 [37, 309] :=
  certify_ok (q:=103) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c313 : Good 313 [313] := primeRow (p:=313) (e:=1) (by decide +kernel) (by decide +kernel)
theorem c315 : Good 315 [75, 315] :=
  certify_ok (q:=7) (e:=1) (h:=45) (r:=0) (consOk c15 (consOk c45 nilOk)) (by decide +kernel)
theorem c325 : Good 325 [325] :=
  certify_ok (q:=13) (e:=1) (h:=25) (r:=0) (consOk c25 nilOk) (by decide +kernel)
theorem c327 : Good 327 [39, 327] :=
  certify_ok (q:=109) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c333 : Good 333 [13, 45, 333] :=
  certify_ok (q:=37) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c335 : Good 335 [335] :=
  certify_ok (q:=67) (e:=1) (h:=5) (r:=0) (consOk c5 nilOk) (by decide +kernel)
theorem c343 : Good 343 [343, 55] := primeRow (p:=7) (e:=3) (by decide +kernel) (by decide +kernel)
theorem c361 : Good 361 [361] := primeRow (p:=19) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c363 : Good 363 [43, 363] :=
  certify_ok (q:=11) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c121 nilOk)) (by decide +kernel)
theorem c375 : Good 375 [23, 55, 87, 375] :=
  certify_ok (q:=5) (e:=3) (h:=3) (r:=3) (consOk c3 (consOk c5 (consOk c125 nilOk))) (by decide +kernel)
theorem c387 : Good 387 [51, 387] :=
  certify_ok (q:=43) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c403 : Good 403 [403] :=
  certify_ok (q:=31) (e:=1) (h:=13) (r:=0) (consOk c13 nilOk) (by decide +kernel)
theorem c405 : Good 405 [5, 21, 85, 165, 405] :=
  certify_ok (q:=3) (e:=4) (h:=5) (r:=5) (consOk c5 nilOk) (by decide +kernel)
theorem c441 : Good 441 [25, 57, 105, 441] :=
  certify_ok (q:=7) (e:=2) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c465 : Good 465 [17, 33, 65, 465] :=
  certify_ok (q:=31) (e:=1) (h:=15) (r:=0) (consOk c3 (consOk c5 (consOk c15 nilOk))) (by decide +kernel)
theorem c489 : Good 489 [57, 489] :=
  certify_ok (q:=163) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c495 : Good 495 [63, 495] :=
  certify_ok (q:=11) (e:=1) (h:=45) (r:=0) (consOk c9 (consOk c45 nilOk)) (by decide +kernel)
theorem c507 : Good 507 [59, 91, 507] :=
  certify_ok (q:=13) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c13 (consOk c169 nilOk))) (by decide +kernel)
theorem c525 : Good 525 [61, 77, 125, 525] :=
  certify_ok (q:=7) (e:=1) (h:=75) (r:=0) (consOk c25 (consOk c75 nilOk)) (by decide +kernel)
theorem c529 : Good 529 [529] := primeRow (p:=23) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c559 : Good 559 [559] :=
  certify_ok (q:=43) (e:=1) (h:=13) (r:=0) (consOk c13 nilOk) (by decide +kernel)
theorem c567 : Good 567 [7, 39, 55, 71, 87, 119, 135, 231, 567] :=
  certify_ok (q:=7) (e:=1) (h:=81) (r:=0) (consOk c27 nilOk) (by decide +kernel)
theorem c585 : Good 585 [105, 585] :=
  certify_ok (q:=13) (e:=1) (h:=45) (r:=0) (consOk c15 (consOk c45 nilOk)) (by decide +kernel)
theorem c605 : Good 605 [29, 77, 605] :=
  certify_ok (q:=11) (e:=2) (h:=5) (r:=5) (consOk c5 (consOk c11 (consOk c121 nilOk))) (by decide +kernel)
theorem c645 : Good 645 [85, 645] :=
  certify_ok (q:=43) (e:=1) (h:=15) (r:=0) (consOk c5 (consOk c15 nilOk)) (by decide +kernel)
theorem c675 : Good 675 [83, 99, 275, 675] :=
  certify_ok (q:=5) (e:=2) (h:=27) (r:=3) (consOk c9 (consOk c25 (consOk c27 nilOk))) (by decide +kernel)
theorem c703 : Good 703 [703] :=
  certify_ok (q:=37) (e:=1) (h:=19) (r:=0) (consOk c19 nilOk) (by decide +kernel)
theorem c711 : Good 711 [87, 711] :=
  certify_ok (q:=79) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c715 : Good 715 [91, 715] :=
  certify_ok (q:=13) (e:=1) (h:=55) (r:=0) (consOk c55 nilOk) (by decide +kernel)
theorem c741 : Good 741 [85, 117, 133, 741] :=
  certify_ok (q:=19) (e:=1) (h:=39) (r:=0) (consOk c13 (consOk c39 nilOk)) (by decide +kernel)
theorem c775 : Good 775 [55, 775] :=
  certify_ok (q:=31) (e:=1) (h:=25) (r:=0) (consOk c5 (consOk c25 nilOk)) (by decide +kernel)
theorem c791 : Good 791 [23, 791] :=
  certify_ok (q:=113) (e:=1) (h:=7) (r:=0) (consOk c7 nilOk) (by decide +kernel)
theorem c813 : Good 813 [93, 813] :=
  certify_ok (q:=271) (e:=1) (h:=3) (r:=0) (consOk c3 nilOk) (by decide +kernel)
theorem c817 : Good 817 [817] :=
  certify_ok (q:=43) (e:=1) (h:=19) (r:=0) (consOk c19 nilOk) (by decide +kernel)
theorem c819 : Good 819 [35, 99, 147, 195, 819] :=
  certify_ok (q:=13) (e:=1) (h:=63) (r:=0) (consOk c21 (consOk c63 nilOk)) (by decide +kernel)
theorem c825 : Good 825 [105, 121, 825] :=
  certify_ok (q:=11) (e:=1) (h:=75) (r:=0) (consOk c15 (consOk c75 nilOk)) (by decide +kernel)
theorem c837 : Good 837 [101, 117, 341, 837] :=
  certify_ok (q:=31) (e:=1) (h:=27) (r:=0) (consOk c9 (consOk c27 nilOk)) (by decide +kernel)
theorem c841 : Good 841 [841] := primeRow (p:=29) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c855 : Good 855 [55, 135, 855] :=
  certify_ok (q:=19) (e:=1) (h:=45) (r:=0) (consOk c5 (consOk c15 (consOk c45 nilOk))) (by decide +kernel)
theorem c861 : Good 861 [205, 861] :=
  certify_ok (q:=41) (e:=1) (h:=21) (r:=0) (consOk c21 nilOk) (by decide +kernel)
theorem c867 : Good 867 [99, 867] :=
  certify_ok (q:=17) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c289 nilOk)) (by decide +kernel)
theorem c871 : Good 871 [871] :=
  certify_ok (q:=67) (e:=1) (h:=13) (r:=0) (consOk c13 nilOk) (by decide +kernel)
theorem c873 : Good 873 [105, 873] :=
  certify_ok (q:=97) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c875 : Good 875 [203, 875] :=
  certify_ok (q:=7) (e:=1) (h:=125) (r:=0) (consOk c125 nilOk) (by decide +kernel)
theorem c891 : Good 891 [11, 187, 363, 891] :=
  certify_ok (q:=11) (e:=1) (h:=81) (r:=0) nilOk (by decide +kernel)
theorem c925 : Good 925 [925] :=
  certify_ok (q:=37) (e:=1) (h:=25) (r:=0) (consOk c25 nilOk) (by decide +kernel)
theorem c931 : Good 931 [931] :=
  certify_ok (q:=19) (e:=1) (h:=49) (r:=0) (consOk c49 nilOk) (by decide +kernel)
theorem c945 : Good 945 [145, 225, 385, 945] :=
  certify_ok (q:=7) (e:=1) (h:=135) (r:=0) (consOk c45 (consOk c135 nilOk)) (by decide +kernel)
theorem c961 : Good 961 [961] := primeRow (p:=31) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c975 : Good 975 [111, 143, 175, 975] :=
  certify_ok (q:=13) (e:=1) (h:=75) (r:=0) (consOk c25 (consOk c75 nilOk)) (by decide +kernel)
theorem c981 : Good 981 [21, 117, 981] :=
  certify_ok (q:=109) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c999 : Good 999 [23, 39, 119, 135, 407, 999] :=
  certify_ok (q:=37) (e:=1) (h:=27) (r:=0) (consOk c3 (consOk c9 (consOk c27 nilOk))) (by decide +kernel)
theorem c1005 : Good 1005 [125, 1005] :=
  certify_ok (q:=67) (e:=1) (h:=15) (r:=0) (consOk c5 (consOk c15 nilOk)) (by decide +kernel)
theorem c1081 : Good 1081 [25, 1081] :=
  certify_ok (q:=47) (e:=1) (h:=23) (r:=0) (consOk c23 nilOk) (by decide +kernel)
theorem c1089 : Good 1089 [129, 1089] :=
  certify_ok (q:=11) (e:=2) (h:=9) (r:=3) (consOk c3 (consOk c9 (consOk c121 nilOk))) (by decide +kernel)
theorem c1125 : Good 1125 [69, 165, 261, 1125] :=
  certify_ok (q:=5) (e:=3) (h:=9) (r:=3) (consOk c3 (consOk c5 (consOk c9 (consOk c125 nilOk)))) (by decide +kernel)
theorem c1147 : Good 1147 [1147] :=
  certify_ok (q:=37) (e:=1) (h:=31) (r:=0) (consOk c31 nilOk) (by decide +kernel)
theorem c1155 : Good 1155 [35, 147, 275, 1155] :=
  certify_ok (q:=11) (e:=1) (h:=105) (r:=0) (consOk c21 (consOk c105 nilOk)) (by decide +kernel)
theorem c1159 : Good 1159 [1159] :=
  certify_ok (q:=61) (e:=1) (h:=19) (r:=0) (consOk c19 nilOk) (by decide +kernel)
theorem c1161 : Good 1161 [137, 153, 473, 1161] :=
  certify_ok (q:=43) (e:=1) (h:=27) (r:=0) (consOk c9 (consOk c27 nilOk)) (by decide +kernel)
theorem c1209 : Good 1209 [137, 169, 217, 1209] :=
  certify_ok (q:=31) (e:=1) (h:=39) (r:=0) (consOk c13 (consOk c39 nilOk)) (by decide +kernel)
theorem c1215 : Good 1215 [15, 31, 63, 95, 175, 255, 335, 415, 495, 1215] :=
  certify_ok (q:=3) (e:=5) (h:=5) (r:=5) (consOk c3 (consOk c5 nilOk)) (by decide +kernel)
theorem c1225 : Good 1225 [1225] :=
  certify_ok (q:=7) (e:=2) (h:=25) (r:=1) (consOk c25 (consOk c49 nilOk)) (by decide +kernel)
theorem c1287 : Good 1287 [231, 1287] :=
  certify_ok (q:=13) (e:=1) (h:=99) (r:=0) (consOk c33 (consOk c99 nilOk)) (by decide +kernel)
theorem c1323 : Good 1323 [59, 75, 155, 171, 203, 315, 539, 1323] :=
  certify_ok (q:=7) (e:=2) (h:=27) (r:=0) (consOk c3 (consOk c9 (consOk c27 nilOk))) (by decide +kernel)
theorem c1331 : Good 1331 [1331, 131] := primeRow (p:=11) (e:=3) (by decide +kernel) (by decide +kernel)
theorem c1333 : Good 1333 [1333] :=
  certify_ok (q:=43) (e:=1) (h:=31) (r:=0) (consOk c31 nilOk) (by decide +kernel)
theorem c1369 : Good 1369 [1369] := primeRow (p:=37) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c1395 : Good 1395 [51, 99, 195, 1395] :=
  certify_ok (q:=31) (e:=1) (h:=45) (r:=0) (consOk c3 (consOk c9 (consOk c15 (consOk c45 nilOk)))) (by decide +kernel)
theorem c1435 : Good 1435 [91, 1435] :=
  certify_ok (q:=41) (e:=1) (h:=35) (r:=0) (consOk c7 (consOk c35 nilOk)) (by decide +kernel)
theorem c1445 : Good 1445 [1445] :=
  certify_ok (q:=17) (e:=2) (h:=5) (r:=1) (consOk c5 (consOk c289 nilOk)) (by decide +kernel)
theorem c1467 : Good 1467 [27, 171, 1467] :=
  certify_ok (q:=163) (e:=1) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c1485 : Good 1485 [77, 189, 605, 1485] :=
  certify_ok (q:=11) (e:=1) (h:=135) (r:=0) (consOk c27 (consOk c135 nilOk)) (by decide +kernel)
theorem c1561 : Good 1561 [1561] :=
  certify_ok (q:=223) (e:=1) (h:=7) (r:=0) (consOk c7 nilOk) (by decide +kernel)
theorem c1573 : Good 1573 [1573] :=
  certify_ok (q:=13) (e:=1) (h:=121) (r:=0) (consOk c121 nilOk) (by decide +kernel)
theorem c1575 : Good 1575 [55, 183, 231, 375, 1575] :=
  certify_ok (q:=7) (e:=1) (h:=225) (r:=0) (consOk c75 (consOk c225 nilOk)) (by decide +kernel)
theorem c1587 : Good 1587 [179, 1587] :=
  certify_ok (q:=23) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c529 nilOk)) (by decide +kernel)
theorem c1677 : Good 1677 [189, 221, 301, 1677] :=
  certify_ok (q:=43) (e:=1) (h:=39) (r:=0) (consOk c13 (consOk c39 nilOk)) (by decide +kernel)
theorem c1681 : Good 1681 [1681] := primeRow (p:=41) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c1701 : Good 1701 [5, 21, 53, 69, 85, 101, 117, 133, 149, 165, 197, 213, 229, 245, 261, 357, 405, 469, 581, 693, 1701] :=
  certify_ok (q:=7) (e:=1) (h:=243) (r:=0) nilOk (by decide +kernel)
theorem c1755 : Good 1755 [75, 155, 235, 315, 395, 475, 555, 635, 715, 1755] :=
  certify_ok (q:=5) (e:=1) (h:=351) (r:=0) nilOk (by decide +kernel)
theorem c1805 : Good 1805 [77, 1805] :=
  certify_ok (q:=19) (e:=2) (h:=5) (r:=5) (consOk c5 (consOk c361 nilOk)) (by decide +kernel)
theorem c1815 : Good 1815 [23, 87, 215, 231, 1815] :=
  certify_ok (q:=11) (e:=2) (h:=15) (r:=0) (consOk c3 (consOk c5 (consOk c15 nilOk))) (by decide +kernel)
theorem c1875 : Good 1875 [3, 19, 35, 51, 83, 99, 115, 147, 195, 211, 243, 275, 291, 339, 387, 435, 1875] :=
  certify_ok (q:=5) (e:=4) (h:=3) (r:=3) (consOk c3 (consOk c25 nilOk)) (by decide +kernel)
theorem c2109 : Good 2109 [237, 285, 333, 2109] :=
  certify_ok (q:=37) (e:=1) (h:=57) (r:=0) (consOk c19 (consOk c57 nilOk)) (by decide +kernel)
theorem c2133 : Good 2133 [245, 261, 869, 2133] :=
  certify_ok (q:=79) (e:=1) (h:=27) (r:=0) (consOk c9 (consOk c27 nilOk)) (by decide +kernel)
theorem c2145 : Good 2145 [49, 241, 273, 385, 2145] :=
  certify_ok (q:=13) (e:=1) (h:=165) (r:=0) (consOk c55 (consOk c165 nilOk)) (by decide +kernel)
theorem c2223 : Good 2223 [47, 63, 143, 255, 351, 399, 2223] :=
  certify_ok (q:=19) (e:=1) (h:=117) (r:=0) (consOk c13 (consOk c39 (consOk c117 nilOk))) (by decide +kernel)
theorem c2299 : Good 2299 [2299] :=
  certify_ok (q:=19) (e:=1) (h:=121) (r:=0) (consOk c121 nilOk) (by decide +kernel)
theorem c2325 : Good 2325 [85, 165, 261, 325, 341, 2325] :=
  certify_ok (q:=31) (e:=1) (h:=75) (r:=0) (consOk c5 (consOk c15 (consOk c25 (consOk c75 nilOk)))) (by decide +kernel)
theorem c2373 : Good 2373 [69, 565, 2373] :=
  certify_ok (q:=113) (e:=1) (h:=21) (r:=0) (consOk c3 (consOk c21 nilOk)) (by decide +kernel)
theorem c2375 : Good 2375 [551, 2375] :=
  certify_ok (q:=19) (e:=1) (h:=125) (r:=0) (consOk c125 nilOk) (by decide +kernel)
theorem c2451 : Good 2451 [275, 323, 387, 2451] :=
  certify_ok (q:=43) (e:=1) (h:=57) (r:=0) (consOk c19 (consOk c57 nilOk)) (by decide +kernel)
theorem c2457 : Good 2457 [57, 73, 89, 105, 217, 281, 297, 313, 329, 345, 361, 377, 441, 553, 585, 665, 777, 889, 1001, 2457] :=
  certify_ok (q:=7) (e:=1) (h:=351) (r:=0) (consOk c117 nilOk) (by decide +kernel)
theorem c2475 : Good 2475 [123, 315, 363, 2475] :=
  certify_ok (q:=11) (e:=1) (h:=225) (r:=0) (consOk c45 (consOk c225 nilOk)) (by decide +kernel)
theorem c2511 : Good 2511 [31, 127, 143, 287, 303, 351, 527, 1023, 2511] :=
  certify_ok (q:=31) (e:=1) (h:=81) (r:=0) (consOk c27 nilOk) (by decide +kernel)
theorem c2601 : Good 2601 [41, 297, 2601] :=
  certify_ok (q:=17) (e:=2) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c2613 : Good 2613 [293, 325, 469, 2613] :=
  certify_ok (q:=67) (e:=1) (h:=39) (r:=0) (consOk c13 (consOk c39 nilOk)) (by decide +kernel)
theorem c2619 : Good 2619 [299, 315, 1067, 2619] :=
  certify_ok (q:=97) (e:=1) (h:=27) (r:=0) (consOk c9 (consOk c27 nilOk)) (by decide +kernel)
theorem c2625 : Good 2625 [81, 113, 145, 161, 305, 337, 385, 609, 625, 2625] :=
  certify_ok (q:=7) (e:=1) (h:=375) (r:=0) (consOk c125 (consOk c375 nilOk)) (by decide +kernel)
theorem c2775 : Good 2775 [311, 375, 407, 2775] :=
  certify_ok (q:=37) (e:=1) (h:=75) (r:=0) (consOk c25 (consOk c75 nilOk)) (by decide +kernel)
theorem c2793 : Good 2793 [313, 329, 361, 441, 665, 2793] :=
  certify_ok (q:=19) (e:=1) (h:=147) (r:=0) (consOk c49 (consOk c147 nilOk)) (by decide +kernel)
theorem c2835 : Good 2835 [35, 131, 147, 195, 275, 355, 435, 595, 675, 1155, 2835] :=
  certify_ok (q:=7) (e:=1) (h:=405) (r:=0) (consOk c135 (consOk c405 nilOk)) (by decide +kernel)
theorem c2925 : Good 2925 [77, 333, 429, 525, 2925] :=
  certify_ok (q:=13) (e:=1) (h:=225) (r:=0) (consOk c75 (consOk c225 nilOk)) (by decide +kernel)
theorem c3375 : Good 3375 [127, 207, 319, 415, 495, 783, 1375, 3375] :=
  certify_ok (q:=5) (e:=3) (h:=27) (r:=3) (consOk c5 (consOk c9 (consOk c27 (consOk c125 nilOk)))) (by decide +kernel)
theorem c3441 : Good 3441 [385, 465, 481, 3441] :=
  certify_ok (q:=37) (e:=1) (h:=93) (r:=0) (consOk c31 (consOk c93 nilOk)) (by decide +kernel)
theorem c3465 : Good 3465 [105, 201, 441, 825, 3465] :=
  certify_ok (q:=11) (e:=1) (h:=315) (r:=0) (consOk c63 (consOk c315 nilOk)) (by decide +kernel)
theorem c3477 : Good 3477 [389, 437, 549, 3477] :=
  certify_ok (q:=61) (e:=1) (h:=57) (r:=0) (consOk c19 (consOk c57 nilOk)) (by decide +kernel)
theorem c3481 : Good 3481 [3481] := primeRow (p:=59) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c3483 : Good 3483 [43, 171, 187, 395, 411, 459, 731, 1419, 3483] :=
  certify_ok (q:=43) (e:=1) (h:=81) (r:=0) (consOk c27 nilOk) (by decide +kernel)
theorem c3549 : Good 3549 [29, 93, 397, 413, 429, 637, 845, 3549] :=
  certify_ok (q:=13) (e:=2) (h:=21) (r:=0) (consOk c3 (consOk c7 (consOk c21 nilOk))) (by decide +kernel)
theorem c3627 : Good 3627 [91, 411, 507, 651, 3627] :=
  certify_ok (q:=31) (e:=1) (h:=117) (r:=0) (consOk c39 (consOk c117 nilOk)) (by decide +kernel)
theorem c3645 : Good 3645 [45, 61, 77, 93, 125, 189, 205, 285, 365, 445, 525, 605, 685, 765, 845, 925, 1005, 1085, 1165, 1245, 1325, 1405, 1485, 3645] :=
  certify_ok (q:=3) (e:=6) (h:=5) (r:=5) (consOk c5 (consOk c9 nilOk)) (by decide +kernel)
theorem c3675 : Good 3675 [411, 427, 475, 539, 875, 3675] :=
  certify_ok (q:=7) (e:=2) (h:=75) (r:=3) (consOk c7 (consOk c25 (consOk c49 (consOk c75 nilOk)))) (by decide +kernel)
theorem c3721 : Good 3721 [3721] := primeRow (p:=61) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c3969 : Good 3969 [49, 97, 113, 129, 145, 161, 177, 193, 209, 225, 273, 385, 449, 465, 497, 513, 609, 833, 945, 1617, 3969] :=
  certify_ok (q:=7) (e:=2) (h:=81) (r:=0) (consOk c9 (consOk c27 nilOk)) (by decide +kernel)
theorem c3993 : Good 3993 [73, 393, 473, 3993] :=
  certify_ok (q:=11) (e:=3) (h:=3) (r:=3) (consOk c3 (consOk c11 (consOk c1331 nilOk))) (by decide +kernel)
theorem c3999 : Good 3999 [447, 527, 559, 3999] :=
  certify_ok (q:=43) (e:=1) (h:=93) (r:=0) (consOk c31 (consOk c93 nilOk)) (by decide +kernel)
theorem c4107 : Good 4107 [459, 555, 4107] :=
  certify_ok (q:=37) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c37 (consOk c1369 nilOk))) (by decide +kernel)
theorem c4305 : Good 4305 [65, 273, 1025, 4305] :=
  certify_ok (q:=41) (e:=1) (h:=105) (r:=0) (consOk c21 (consOk c105 nilOk)) (by decide +kernel)
theorem c4335 : Good 4335 [495, 4335] :=
  certify_ok (q:=17) (e:=2) (h:=15) (r:=3) (consOk c5 (consOk c15 (consOk c289 nilOk))) (by decide +kernel)
theorem c4455 : Good 4455 [7, 55, 87, 119, 183, 231, 327, 567, 935, 1815, 4455] :=
  certify_ok (q:=11) (e:=1) (h:=405) (r:=0) (consOk c405 nilOk) (by decide +kernel)
theorem c4489 : Good 4489 [4489] := primeRow (p:=67) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c4615 : Good 4615 [247, 4615] :=
  certify_ok (q:=71) (e:=1) (h:=65) (r:=0) (consOk c13 (consOk c65 nilOk)) (by decide +kernel)
theorem c4683 : Good 4683 [523, 539, 1115, 4683] :=
  certify_ok (q:=223) (e:=1) (h:=21) (r:=0) (consOk c7 (consOk c21 nilOk)) (by decide +kernel)
theorem c4719 : Good 4719 [527, 559, 847, 4719] :=
  certify_ok (q:=13) (e:=1) (h:=363) (r:=0) (consOk c121 (consOk c363 nilOk)) (by decide +kernel)
theorem c4725 : Good 4725 [149, 165, 533, 549, 581, 693, 725, 1125, 1925, 4725] :=
  certify_ok (q:=7) (e:=1) (h:=675) (r:=0) (consOk c225 (consOk c675 nilOk)) (by decide +kernel)
theorem c4761 : Good 4761 [537, 4761] :=
  certify_ok (q:=23) (e:=2) (h:=9) (r:=3) (consOk c3 (consOk c9 (consOk c529 nilOk))) (by decide +kernel)
theorem c4805 : Good 4805 [197, 341, 4805] :=
  certify_ok (q:=31) (e:=2) (h:=5) (r:=5) (consOk c5 (consOk c31 (consOk c961 nilOk))) (by decide +kernel)
theorem c4913 : Good 4913 [4913, 305] := primeRow (p:=17) (e:=3) (by decide +kernel) (by decide +kernel)
theorem c4965 : Good 4965 [37, 213, 565, 4965] :=
  certify_ok (q:=331) (e:=1) (h:=15) (r:=0) (consOk c3 (consOk c5 (consOk c15 nilOk))) (by decide +kernel)
theorem c5043 : Good 5043 [563, 5043] :=
  certify_ok (q:=41) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c1681 nilOk)) (by decide +kernel)
theorem c5415 : Good 5415 [39, 231, 615, 855, 5415] :=
  certify_ok (q:=19) (e:=2) (h:=15) (r:=0) (consOk c3 (consOk c5 (consOk c15 nilOk))) (by decide +kernel)
theorem c5445 : Good 5445 [69, 261, 645, 693, 5445] :=
  certify_ok (q:=11) (e:=2) (h:=45) (r:=0) (consOk c3 (consOk c9 (consOk c15 (consOk c45 nilOk)))) (by decide +kernel)
theorem c6435 : Good 6435 [147, 723, 819, 1155, 6435] :=
  certify_ok (q:=13) (e:=1) (h:=495) (r:=0) (consOk c165 (consOk c495 nilOk)) (by decide +kernel)
theorem c6727 : Good 6727 [6727] :=
  certify_ok (q:=31) (e:=2) (h:=7) (r:=1) (consOk c7 (consOk c961 nilOk)) (by decide +kernel)
theorem c6859 : Good 6859 [6859, 379] := primeRow (p:=19) (e:=3) (by decide +kernel) (by decide +kernel)
theorem c6875 : Good 6875 [11, 107, 155, 187, 203, 299, 347, 363, 395, 539, 715, 875, 891, 1067, 1243, 1419, 1595, 6875] :=
  certify_ok (q:=11) (e:=1) (h:=625) (r:=0) (consOk c125 nilOk) (by decide +kernel)
theorem c6889 : Good 6889 [6889] := primeRow (p:=83) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c6897 : Good 6897 [769, 817, 1089, 6897] :=
  certify_ok (q:=19) (e:=1) (h:=363) (r:=0) (consOk c121 (consOk c363 nilOk)) (by decide +kernel)
theorem c7119 : Good 7119 [159, 207, 1695, 7119] :=
  certify_ok (q:=113) (e:=1) (h:=63) (r:=0) (consOk c9 (consOk c63 nilOk)) (by decide +kernel)
theorem c7125 : Good 7125 [197, 229, 261, 437, 805, 837, 1045, 1125, 1653, 7125] :=
  certify_ok (q:=19) (e:=1) (h:=375) (r:=0) (consOk c125 (consOk c375 nilOk)) (by decide +kernel)
theorem c7203 : Good 7203 [3, 19, 35, 51, 67, 83, 99, 115, 131, 147, 163, 179, 195, 211, 227, 243, 259, 275, 291, 339, 387, 435, 483, 531, 579, 627, 675, 723, 771, 803, 819, 867, 915, 931, 963, 1011, 1043, 1059, 1107, 1155, 1715, 7203] :=
  certify_ok (q:=7) (e:=4) (h:=3) (r:=3) (consOk c3 (consOk c7 (consOk c49 (consOk c343 nilOk)))) (by decide +kernel)
theorem c7225 : Good 7225 [7225] :=
  certify_ok (q:=17) (e:=2) (h:=25) (r:=1) (consOk c25 (consOk c289 nilOk)) (by decide +kernel)
theorem c7353 : Good 7353 [137, 153, 473, 825, 969, 1161, 7353] :=
  certify_ok (q:=43) (e:=1) (h:=171) (r:=0) (consOk c57 (consOk c171 nilOk)) (by decide +kernel)
theorem c7371 : Good 7371 [43, 59, 75, 91, 107, 123, 139, 155, 171, 187, 203, 219, 235, 251, 267, 283, 299, 315, 331, 347, 363, 379, 395, 411, 427, 443, 459, 475, 491, 507, 523, 539, 555, 571, 587, 603, 619, 635, 651, 667, 683, 699, 715, 763, 827, 843, 859, 875, 891, 907, 923, 939, 955, 971, 987, 1003, 1019, 1035, 1051, 1067, 1083, 1099, 1115, 1131, 1211, 1323, 1435, 1547, 1659, 1755, 1771, 1883, 1995, 2107, 2219, 2331, 2443, 2555, 2667, 2779, 2891, 3003, 7371] :=
  certify_ok (q:=7) (e:=1) (h:=1053) (r:=0) nilOk (by decide +kernel)
theorem c7425 : Good 7425 [193, 369, 385, 913, 945, 1089, 3025, 7425] :=
  certify_ok (q:=11) (e:=1) (h:=675) (r:=0) (consOk c135 (consOk c675 nilOk)) (by decide +kernel)
theorem c7569 : Good 7569 [849, 7569] :=
  certify_ok (q:=29) (e:=2) (h:=9) (r:=3) (consOk c3 (consOk c9 (consOk c841 nilOk))) (by decide +kernel)
theorem c7581 : Good 7581 [845, 861, 893, 1197, 1805, 7581] :=
  certify_ok (q:=19) (e:=2) (h:=21) (r:=3) (consOk c7 (consOk c19 (consOk c21 (consOk c361 nilOk)))) (by decide +kernel)
theorem c7623 : Good 7623 [215, 855, 903, 1815, 7623] :=
  certify_ok (q:=11) (e:=2) (h:=63) (r:=3) (consOk c21 (consOk c63 (consOk c121 nilOk))) (by decide +kernel)
theorem c8505 : Good 8505 [25, 57, 73, 105, 201, 217, 233, 265, 345, 393, 425, 441, 505, 585, 665, 745, 825, 985, 1065, 1145, 1225, 1305, 1785, 2025, 2345, 2905, 3465, 8505] :=
  certify_ok (q:=7) (e:=1) (h:=1215) (r:=0) (consOk c405 (consOk c1215 nilOk)) (by decide +kernel)
theorem c8775 : Good 8775 [183, 199, 215, 231, 375, 775, 983, 999, 1015, 1031, 1047, 1063, 1079, 1175, 1287, 1575, 1975, 2375, 2775, 3175, 3575, 8775] :=
  certify_ok (q:=5) (e:=2) (h:=351) (r:=3) (consOk c25 (consOk c117 nilOk)) (by decide +kernel)
theorem c10201 : Good 10201 [10201] := primeRow (p:=101) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c10647 : Good 10647 [87, 167, 231, 279, 295, 343, 455, 1191, 1239, 1287, 1911, 2535, 10647] :=
  certify_ok (q:=13) (e:=2) (h:=63) (r:=0) (consOk c3 (consOk c7 (consOk c9 (consOk c21 (consOk c63 nilOk))))) (by decide +kernel)
theorem c11163 : Good 11163 [1243, 1403, 11163] :=
  certify_ok (q:=61) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c61 (consOk c3721 nilOk))) (by decide +kernel)
theorem c11583 : Good 11583 [143, 319, 495, 671, 847, 1023, 1199, 1375, 1551, 1727, 1903, 2079, 2255, 2431, 2607, 2783, 2959, 3135, 3311, 3487, 3663, 3839, 4015, 4191, 4367, 4543, 4719, 11583] :=
  certify_ok (q:=11) (e:=1) (h:=1053) (r:=0) nilOk (by decide +kernel)
theorem c11907 : Good 11907 [19, 35, 131, 147, 163, 179, 195, 211, 227, 243, 259, 275, 291, 307, 323, 339, 355, 371, 387, 403, 419, 435, 467, 483, 499, 515, 531, 547, 563, 579, 595, 611, 627, 675, 707, 819, 931, 1043, 1155, 1331, 1347, 1363, 1379, 1395, 1491, 1539, 1603, 1715, 1827, 2499, 2835, 3283, 4067, 4851, 11907] :=
  certify_ok (q:=7) (e:=2) (h:=243) (r:=0) (consOk c27 nilOk) (by decide +kernel)
theorem c12753 : Good 12753 [177, 273, 1425, 1521, 2289, 12753] :=
  certify_ok (q:=109) (e:=1) (h:=117) (r:=0) (consOk c13 (consOk c39 (consOk c117 nilOk))) (by decide +kernel)
theorem c13081 : Good 13081 [13081] :=
  certify_ok (q:=127) (e:=1) (h:=103) (r:=0) (consOk c103 nilOk) (by decide +kernel)
theorem c13115 : Good 13115 [731, 13115] :=
  certify_ok (q:=61) (e:=1) (h:=215) (r:=0) (consOk c43 (consOk c215 nilOk)) (by decide +kernel)
theorem c13225 : Good 13225 [13225] :=
  certify_ok (q:=23) (e:=2) (h:=25) (r:=1) (consOk c25 (consOk c529 nilOk)) (by decide +kernel)
theorem c13467 : Good 13467 [1499, 1675, 13467] :=
  certify_ok (q:=67) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c67 (consOk c4489 nilOk))) (by decide +kernel)
theorem c13845 : Good 13845 [133, 741, 2485, 13845] :=
  certify_ok (q:=71) (e:=1) (h:=195) (r:=0) (consOk c39 (consOk c195 nilOk)) (by decide +kernel)
theorem c14049 : Good 14049 [385, 1569, 1617, 3345, 14049] :=
  certify_ok (q:=223) (e:=1) (h:=63) (r:=0) (consOk c21 (consOk c63 nilOk)) (by decide +kernel)
theorem c14061 : Good 14061 [1565, 1677, 1853, 14061] :=
  certify_ok (q:=109) (e:=1) (h:=129) (r:=0) (consOk c43 (consOk c129 nilOk)) (by decide +kernel)
theorem c14157 : Good 14157 [301, 1581, 1677, 2541, 14157] :=
  certify_ok (q:=13) (e:=1) (h:=1089) (r:=0) (consOk c363 (consOk c1089 nilOk)) (by decide +kernel)
theorem c14175 : Good 14175 [63, 175, 207, 223, 239, 255, 271, 287, 303, 319, 335, 351, 367, 383, 399, 415, 431, 447, 463, 479, 495, 511, 623, 655, 671, 687, 703, 719, 735, 751, 767, 783, 799, 815, 831, 847, 863, 879, 895, 911, 927, 943, 959, 975, 991, 1007, 1023, 1039, 1055, 1071, 1087, 1103, 1119, 1135, 1151, 1167, 1183, 1199, 1215, 1231, 1247, 1263, 1279, 1295, 1311, 1327, 1343, 1359, 1375, 1407, 1519, 1583, 1599, 1615, 1631, 1647, 1663, 1679, 1695, 1711, 1727, 1743, 1759, 1775, 1791, 1807, 1823, 1839, 1855, 1871, 1887, 1903, 1919, 1935, 1951, 1967, 1983, 1999, 2015, 2031, 2047, 2063, 2079, 2095, 2111, 2127, 2143, 2159, 2175, 2191, 2303, 2415, 2527, 2639, 2751, 2863, 2975, 3087, 3199, 3311, 3375, 3423, 3535, 3647, 3759, 3871, 3983, 4095, 4207, 4319, 4431, 4543, 4655, 4767, 4879, 4991, 5103, 5215, 5327, 5439, 5551, 5663, 5775, 14175] :=
  certify_ok (q:=7) (e:=1) (h:=2025) (r:=0) (consOk c675 nilOk) (by decide +kernel)
theorem c14283 : Good 14283 [1595, 1611, 5819, 14283] :=
  certify_ok (q:=23) (e:=2) (h:=27) (r:=3) (consOk c9 (consOk c27 (consOk c529 nilOk))) (by decide +kernel)
theorem c14415 : Good 14415 [79, 95, 127, 143, 527, 591, 1023, 1615, 2015, 14415] :=
  certify_ok (q:=31) (e:=2) (h:=15) (r:=0) (consOk c3 (consOk c5 (consOk c15 nilOk))) (by decide +kernel)
theorem c14739 : Good 14739 [147, 915, 1683, 14739] :=
  certify_ok (q:=17) (e:=3) (h:=3) (r:=3) (consOk c3 (consOk c17 (consOk c4913 nilOk))) (by decide +kernel)
theorem c20181 : Good 20181 [2245, 2261, 2325, 2821, 4805, 20181] :=
  certify_ok (q:=31) (e:=2) (h:=21) (r:=3) (consOk c7 (consOk c21 (consOk c31 (consOk c961 nilOk)))) (by decide +kernel)
theorem c20577 : Good 20577 [129, 177, 1089, 1137, 2289, 2337, 3249, 20577] :=
  certify_ok (q:=19) (e:=3) (h:=3) (r:=3) (consOk c3 (consOk c19 (consOk c361 (consOk c6859 nilOk)))) (by decide +kernel)
theorem c20625 : Good 20625 [33, 65, 145, 161, 193, 209, 225, 273, 321, 369, 385, 417, 465, 513, 561, 609, 849, 897, 913, 945, 993, 1041, 1089, 1137, 1185, 1265, 1617, 2145, 2321, 2625, 2673, 3025, 3201, 3729, 4257, 4785, 20625] :=
  certify_ok (q:=11) (e:=1) (h:=1875) (r:=0) (consOk c375 (consOk c1875 nilOk)) (by decide +kernel)
theorem c20667 : Good 20667 [2299, 20667] :=
  certify_ok (q:=83) (e:=2) (h:=3) (r:=3) (consOk c3 (consOk c6889 nilOk)) (by decide +kernel)
theorem c21675 : Good 21675 [2411, 2475, 3179, 21675] :=
  certify_ok (q:=17) (e:=2) (h:=75) (r:=3) (consOk c25 (consOk c75 (consOk c289 nilOk))) (by decide +kernel)
theorem c22707 : Good 22707 [2531, 2547, 9251, 22707] :=
  certify_ok (q:=29) (e:=2) (h:=27) (r:=3) (consOk c9 (consOk c27 (consOk c841 nilOk))) (by decide +kernel)
theorem c22743 : Good 22743 [295, 311, 327, 343, 407, 423, 455, 519, 551, 567, 615, 855, 1463, 2535, 2583, 2679, 3591, 5415, 22743] :=
  certify_ok (q:=19) (e:=2) (h:=63) (r:=0) (consOk c7 (consOk c21 (consOk c63 nilOk))) (by decide +kernel)
theorem c22869 : Good 22869 [629, 645, 2549, 2565, 2597, 2709, 3509, 5445, 9317, 22869] :=
  certify_ok (q:=11) (e:=2) (h:=189) (r:=3) (consOk c63 (consOk c121 (consOk c189 nilOk))) (by decide +kernel)
theorem c24825 : Good 24825 [185, 1065, 2761, 2825, 3641, 24825] :=
  certify_ok (q:=331) (e:=1) (h:=75) (r:=0) (consOk c5 (consOk c15 (consOk c25 (consOk c75 nilOk)))) (by decide +kernel)
theorem c25215 : Good 25215 [127, 1023, 1599, 2815, 25215] :=
  certify_ok (q:=41) (e:=2) (h:=15) (r:=0) (consOk c3 (consOk c5 (consOk c15 nilOk))) (by decide +kernel)
theorem c29929 : Good 29929 [29929] := primeRow (p:=173) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c38259 : Good 38259 [83, 99, 115, 131, 147, 163, 179, 195, 403, 483, 499, 515, 531, 547, 563, 579, 595, 611, 771, 787, 803, 819, 1635, 3379, 4259, 4275, 4291, 4307, 4323, 4339, 4355, 4563, 5123, 6867, 8611, 10355, 12099, 13843, 15587, 38259] :=
  certify_ok (q:=109) (e:=1) (h:=351) (r:=0) (consOk c13 (consOk c39 (consOk c117 nilOk))) (by decide +kernel)
theorem c39243 : Good 39243 [4363, 4635, 4699, 39243] :=
  certify_ok (q:=127) (e:=1) (h:=309) (r:=0) (consOk c103 (consOk c309 nilOk)) (by decide +kernel)
theorem c39345 : Good 39345 [257, 289, 817, 2193, 4385, 4945, 5185, 39345] :=
  certify_ok (q:=61) (e:=1) (h:=645) (r:=0) (consOk c43 (consOk c129 (consOk c215 (consOk c645 nilOk)))) (by decide +kernel)
theorem c39675 : Good 39675 [4411, 4475, 5819, 39675] :=
  certify_ok (q:=23) (e:=2) (h:=75) (r:=3) (consOk c25 (consOk c75 (consOk c529 nilOk))) (by decide +kernel)
theorem c40401 : Good 40401 [625, 4497, 5025, 40401] :=
  certify_ok (q:=67) (e:=2) (h:=9) (r:=0) (consOk c3 (consOk c9 nilOk)) (by decide +kernel)
theorem c42183 : Good 42183 [567, 663, 903, 4695, 5031, 5559, 42183] :=
  certify_ok (q:=109) (e:=1) (h:=387) (r:=0) (consOk c43 (consOk c129 (consOk c387 nilOk))) (by decide +kernel)
theorem c94249 : Good 94249 [94249] := primeRow (p:=307) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c96721 : Good 96721 [96721] := primeRow (p:=311) (e:=2) (by decide +kernel) (by decide +kernel)
theorem c97969 : Good 97969 [97969] := primeRow (p:=313) (e:=2) (by decide +kernel) (by decide +kernel)
end Kourovka2052
