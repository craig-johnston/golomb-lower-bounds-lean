import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32120 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step59826 : Forces 14 118 12 [1,3,10,0,0,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step102891 : Forces 14 118 13 [1,3,10,11,0,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step102892 : Forces 14 118 13 [1,3,10,11,12,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step102893 : Forces 14 118 13 [1,3,10,11,0,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step102894 : Forces 14 118 13 [1,3,10,11,0,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102895 : Forces 14 118 13 [1,3,10,11,0,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step59827 : Forces 14 118 12 [1,3,10,11,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102892⟩, True.intro⟩, step102893⟩, True.intro⟩, step102894⟩, True.intro⟩, step102895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102896 : Forces 14 118 13 [1,3,10,0,11,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step102897 : Forces 14 118 13 [1,3,10,12,11,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step176318 : Forces 14 118 16 [1,3,10,0,11,6,12,8,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176319 : Forces 14 118 16 [1,3,10,15,11,6,12,8,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step182349 : Forces 14 118 17 [1,3,10,0,11,6,12,8,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182350 : Forces 14 118 17 [1,3,10,16,11,6,12,8,15,9,0,5,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step182351 : Forces 14 118 17 [1,3,10,0,11,6,12,8,15,9,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step176320 : Forces 14 118 16 [1,3,10,0,11,6,12,8,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step182349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176321 : Forces 14 118 16 [1,3,10,0,11,6,12,8,0,9,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165991 : Forces 14 118 15 [1,3,10,0,11,6,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176320⟩, True.intro⟩, step176321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143169 : Forces 14 118 14 [1,3,10,0,11,6,12,8,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165991
  decide +kernel

theorem step102898 : Forces 14 118 13 [1,3,10,0,11,6,12,8,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143169
  decide +kernel

theorem step176322 : Forces 14 118 16 [1,3,10,0,11,6,0,8,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176323 : Forces 14 118 16 [1,3,10,15,11,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step176324 : Forces 14 118 16 [1,3,10,0,11,6,15,8,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176325 : Forces 14 118 16 [1,3,10,0,11,6,0,8,12,9,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165992 : Forces 14 118 15 [1,3,10,0,11,6,0,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176323⟩, True.intro⟩, True.intro⟩, step176324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143170 : Forces 14 118 14 [1,3,10,0,11,6,0,8,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165992
  decide +kernel

theorem step102899 : Forces 14 118 13 [1,3,10,0,11,6,0,8,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143170
  decide +kernel

theorem step102900 : Forces 14 118 13 [1,3,10,0,11,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59828 : Forces 14 118 12 [1,3,10,0,11,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102897⟩, True.intro⟩, True.intro⟩, step102898⟩, True.intro⟩, step102899⟩, True.intro⟩, step102900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102901 : Forces 14 118 13 [1,3,10,0,0,6,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step102902 : Forces 14 118 13 [1,3,10,12,0,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step102903 : Forces 14 118 13 [1,3,10,0,12,6,11,8,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step176326 : Forces 14 118 16 [1,3,10,0,0,6,11,8,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step176327 : Forces 14 118 16 [1,3,10,15,0,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step176328 : Forces 14 118 16 [1,3,10,0,15,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176329 : Forces 14 118 16 [1,3,10,0,0,6,11,8,12,9,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165993 : Forces 14 118 15 [1,3,10,0,0,6,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176327⟩, step176328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143171 : Forces 14 118 14 [1,3,10,0,0,6,11,8,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165993
  decide +kernel

theorem step102904 : Forces 14 118 13 [1,3,10,0,0,6,11,8,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143171
  decide +kernel

theorem step102905 : Forces 14 118 13 [1,3,10,0,0,6,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59829 : Forces 14 118 12 [1,3,10,0,0,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102902⟩, step102903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102904⟩, True.intro⟩, step102905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102906 : Forces 14 118 13 [1,3,10,0,0,6,0,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176330 : Forces 14 118 16 [1,3,10,12,0,6,0,8,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step182352 : Forces 14 118 17 [1,3,10,12,15,6,0,8,11,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182353 : Forces 14 118 17 [1,3,10,12,15,6,16,8,11,9,0,5,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step182354 : Forces 14 118 17 [1,3,10,12,15,6,0,8,11,9,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176331 : Forces 14 118 16 [1,3,10,12,15,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step182352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182355 : Forces 14 118 17 [1,3,10,12,0,6,15,8,11,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182356 : Forces 14 118 17 [1,3,10,12,16,6,15,8,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182357 : Forces 14 118 17 [1,3,10,12,0,6,15,8,11,9,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176332 : Forces 14 118 16 [1,3,10,12,0,6,15,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step182355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176333 : Forces 14 118 16 [1,3,10,12,0,6,0,8,11,9,15,5,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step165994 : Forces 14 118 15 [1,3,10,12,0,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step176330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176331⟩, True.intro⟩, step176332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143172 : Forces 14 118 14 [1,3,10,12,0,6,0,8,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165994
  decide +kernel

theorem step102907 : Forces 14 118 13 [1,3,10,12,0,6,0,8,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143172
  decide +kernel

theorem step176334 : Forces 14 118 16 [1,3,10,0,12,6,0,8,11,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176335 : Forces 14 118 16 [1,3,10,15,12,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182358 : Forces 14 118 17 [1,3,10,0,12,6,15,8,11,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182359 : Forces 14 118 17 [1,3,10,16,12,6,15,8,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182360 : Forces 14 118 17 [1,3,10,0,12,6,15,8,11,9,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176336 : Forces 14 118 16 [1,3,10,0,12,6,15,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step182358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176337 : Forces 14 118 16 [1,3,10,0,12,6,0,8,11,9,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step165995 : Forces 14 118 15 [1,3,10,0,12,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step176334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176335⟩, True.intro⟩, True.intro⟩, step176336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143173 : Forces 14 118 14 [1,3,10,0,12,6,0,8,11,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165995
  decide +kernel

theorem step102908 : Forces 14 118 13 [1,3,10,0,12,6,0,8,11,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143173
  decide +kernel

theorem step102909 : Forces 14 118 13 [1,3,10,0,0,6,12,8,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102910 : Forces 14 118 13 [1,3,10,0,0,6,0,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59830 : Forces 14 118 12 [1,3,10,0,0,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102907⟩, step102908⟩, True.intro⟩, step102909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59831 : Forces 14 118 12 [1,3,10,0,0,6,0,8,0,9,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32121 : Forces 14 118 11 [1,3,10,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59827⟩, step59828⟩, True.intro⟩, step59829⟩, True.intro⟩, step59830⟩, True.intro⟩, step59831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59832 : Forces 14 118 12 [1,3,0,10,0,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step102911 : Forces 14 118 13 [1,3,11,10,0,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step102912 : Forces 14 118 13 [1,3,11,10,12,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step143174 : Forces 14 118 14 [1,3,11,10,0,6,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step143175 : Forces 14 118 14 [1,3,11,10,13,6,12,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step143176 : Forces 14 118 14 [1,3,11,10,0,6,12,8,13,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step143177 : Forces 14 118 14 [1,3,11,10,0,6,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102913 : Forces 14 118 13 [1,3,11,10,0,6,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143176⟩, True.intro⟩, step143177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102914 : Forces 14 118 13 [1,3,11,10,0,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step102915 : Forces 14 118 13 [1,3,11,10,0,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step59833 : Forces 14 118 12 [1,3,11,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102912⟩, True.intro⟩, step102913⟩, True.intro⟩, step102914⟩, True.intro⟩, step102915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102916 : Forces 14 118 13 [1,3,0,10,11,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102917 : Forces 14 118 13 [1,3,12,10,11,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step143178 : Forces 14 118 14 [1,3,0,10,11,6,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143179 : Forces 14 118 14 [1,3,13,10,11,6,12,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step143180 : Forces 14 118 14 [1,3,0,10,11,6,12,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143181 : Forces 14 118 14 [1,3,0,10,11,6,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102918 : Forces 14 118 13 [1,3,0,10,11,6,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143180⟩, True.intro⟩, step143181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102919 : Forces 14 118 13 [1,3,0,10,11,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102920 : Forces 14 118 13 [1,3,0,10,11,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59834 : Forces 14 118 12 [1,3,0,10,11,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102918⟩, True.intro⟩, step102919⟩, True.intro⟩, step102920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102921 : Forces 14 118 13 [1,3,0,10,0,6,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102922 : Forces 14 118 13 [1,3,12,10,0,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step143182 : Forces 14 118 14 [1,3,0,10,12,6,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143183 : Forces 14 118 14 [1,3,13,10,12,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143184 : Forces 14 118 14 [1,3,0,10,12,6,11,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step143185 : Forces 14 118 14 [1,3,0,10,12,6,11,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102923 : Forces 14 118 13 [1,3,0,10,12,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143184⟩, True.intro⟩, step143185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143186 : Forces 14 118 14 [1,3,0,10,0,6,11,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143187 : Forces 14 118 14 [1,3,13,10,0,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143188 : Forces 14 118 14 [1,3,0,10,13,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143189 : Forces 14 118 14 [1,3,0,10,0,6,11,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102924 : Forces 14 118 13 [1,3,0,10,0,6,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step143186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143187⟩, True.intro⟩, step143188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102925 : Forces 14 118 13 [1,3,0,10,0,6,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59835 : Forces 14 118 12 [1,3,0,10,0,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102922⟩, True.intro⟩, step102923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102924⟩, True.intro⟩, step102925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102926 : Forces 14 118 13 [1,3,0,10,0,6,0,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143190 : Forces 14 118 14 [1,3,12,10,0,6,0,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143191 : Forces 14 118 14 [1,3,12,10,13,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143192 : Forces 14 118 14 [1,3,12,10,0,6,13,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143193 : Forces 14 118 14 [1,3,12,10,0,6,0,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102927 : Forces 14 118 13 [1,3,12,10,0,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step143190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143191⟩, True.intro⟩, step143192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102928 : Forces 14 118 13 [1,3,0,10,12,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step102929 : Forces 14 118 13 [1,3,0,10,0,6,12,8,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102930 : Forces 14 118 13 [1,3,0,10,0,6,0,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59836 : Forces 14 118 12 [1,3,0,10,0,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102927⟩, True.intro⟩, step102928⟩, True.intro⟩, step102929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102931 : Forces 14 118 13 [1,3,0,10,0,6,0,8,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step102932 : Forces 14 118 13 [1,3,12,10,0,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102933 : Forces 14 118 13 [1,3,0,10,12,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step102934 : Forces 14 118 13 [1,3,0,10,0,6,12,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step102935 : Forces 14 118 13 [1,3,0,10,0,6,0,8,12,9,11,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59837 : Forces 14 118 12 [1,3,0,10,0,6,0,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step102931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102932⟩, True.intro⟩, step102933⟩, True.intro⟩, step102934⟩, True.intro⟩, step102935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32122 : Forces 14 118 11 [1,3,0,10,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59833⟩, True.intro⟩, step59834⟩, True.intro⟩, step59835⟩, True.intro⟩, step59836⟩, True.intro⟩, step59837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59838 : Forces 14 118 12 [1,3,0,0,10,6,0,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step102936 : Forces 14 118 13 [1,3,11,0,10,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step102937 : Forces 14 118 13 [1,3,11,12,10,6,0,8,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step143194 : Forces 14 118 14 [1,3,11,0,10,6,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step143195 : Forces 14 118 14 [1,3,11,13,10,6,12,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step185492 : Forces 14 118 18 [1,3,11,0,10,6,12,8,13,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185493 : Forces 14 118 18 [1,3,11,17,10,6,12,8,13,9,0,5,2] [] Required := by
  refine collision 0 5 6 10 42 ?_
  decide +kernel

theorem step185494 : Forces 14 118 18 [1,3,11,0,10,6,12,8,13,9,17,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step182361 : Forces 14 118 17 [1,3,11,0,10,6,12,8,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step185492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176338 : Forces 14 118 16 [1,3,11,0,10,6,12,8,13,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step182361
  decide +kernel

theorem step165996 : Forces 14 118 15 [1,3,11,0,10,6,12,8,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176338
  decide +kernel

theorem step143196 : Forces 14 118 14 [1,3,11,0,10,6,12,8,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165996
  decide +kernel

theorem step143197 : Forces 14 118 14 [1,3,11,0,10,6,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102938 : Forces 14 118 13 [1,3,11,0,10,6,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143196⟩, True.intro⟩, step143197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143198 : Forces 14 118 14 [1,3,11,0,10,6,0,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143199 : Forces 14 118 14 [1,3,11,13,10,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143200 : Forces 14 118 14 [1,3,11,0,10,6,13,8,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step143201 : Forces 14 118 14 [1,3,11,0,10,6,0,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102939 : Forces 14 118 13 [1,3,11,0,10,6,0,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step143198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143199⟩, True.intro⟩, True.intro⟩, step143200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102940 : Forces 14 118 13 [1,3,11,0,10,6,0,8,0,9,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step59839 : Forces 14 118 12 [1,3,11,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102937⟩, True.intro⟩, True.intro⟩, step102938⟩, True.intro⟩, step102939⟩, True.intro⟩, step102940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102941 : Forces 14 118 13 [1,3,0,11,10,6,0,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102942 : Forces 14 118 13 [1,3,12,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143202 : Forces 14 118 14 [1,3,0,11,10,6,12,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143203 : Forces 14 118 14 [1,3,13,11,10,6,12,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step143204 : Forces 14 118 14 [1,3,0,11,10,6,12,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143205 : Forces 14 118 14 [1,3,0,11,10,6,12,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102943 : Forces 14 118 13 [1,3,0,11,10,6,12,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143204⟩, True.intro⟩, step143205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102944 : Forces 14 118 13 [1,3,0,11,10,6,0,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step102945 : Forces 14 118 13 [1,3,0,11,10,6,0,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step59840 : Forces 14 118 12 [1,3,0,11,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102943⟩, True.intro⟩, step102944⟩, True.intro⟩, step102945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102946 : Forces 14 118 13 [1,3,0,0,10,6,11,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102947 : Forces 14 118 13 [1,3,12,0,10,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143206 : Forces 14 118 14 [1,3,0,12,10,6,11,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143207 : Forces 14 118 14 [1,3,13,12,10,6,11,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step143208 : Forces 14 118 14 [1,3,0,12,10,6,11,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step143209 : Forces 14 118 14 [1,3,0,12,10,6,11,8,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step102948 : Forces 14 118 13 [1,3,0,12,10,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143208⟩, True.intro⟩, step143209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143210 : Forces 14 118 14 [1,3,0,0,10,6,11,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143211 : Forces 14 118 14 [1,3,13,0,10,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143212 : Forces 14 118 14 [1,3,0,13,10,6,11,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143213 : Forces 14 118 14 [1,3,0,0,10,6,11,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102949 : Forces 14 118 13 [1,3,0,0,10,6,11,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step143210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143211⟩, step143212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102950 : Forces 14 118 13 [1,3,0,0,10,6,11,8,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59841 : Forces 14 118 12 [1,3,0,0,10,6,11,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102947⟩, step102948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102949⟩, True.intro⟩, step102950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102951 : Forces 14 118 13 [1,3,0,0,10,6,0,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step102952 : Forces 14 118 13 [1,3,12,0,10,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102953 : Forces 14 118 13 [1,3,0,12,10,6,0,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step102954 : Forces 14 118 13 [1,3,0,0,10,6,12,8,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step102955 : Forces 14 118 13 [1,3,0,0,10,6,0,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59842 : Forces 14 118 12 [1,3,0,0,10,6,0,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102952⟩, step102953⟩, True.intro⟩, True.intro⟩, step102954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59843 : Forces 14 118 12 [1,3,0,0,10,6,0,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32123 : Forces 14 118 11 [1,3,0,0,10,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59839⟩, step59840⟩, True.intro⟩, True.intro⟩, step59841⟩, True.intro⟩, step59842⟩, True.intro⟩, step59843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59844 : Forces 14 118 12 [1,3,0,0,0,6,10,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step102956 : Forces 14 118 13 [1,3,11,0,0,6,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step143214 : Forces 14 118 14 [1,3,11,12,0,6,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step143215 : Forces 14 118 14 [1,3,11,12,13,6,10,8,0,9,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step185495 : Forces 14 118 18 [1,3,11,12,0,6,10,8,13,9,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185496 : Forces 14 118 18 [1,3,11,12,17,6,10,8,13,9,0,5,2] [] Required := by
  refine collision 2 5 6 10 40 ?_
  decide +kernel

theorem step185497 : Forces 14 118 18 [1,3,11,12,0,6,10,8,13,9,17,5,2] [] Required := by
  refine collision 5 8 10 13 24 ?_
  decide +kernel

theorem step182362 : Forces 14 118 17 [1,3,11,12,0,6,10,8,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step185495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176339 : Forces 14 118 16 [1,3,11,12,0,6,10,8,13,9,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182362
  decide +kernel

theorem step165997 : Forces 14 118 15 [1,3,11,12,0,6,10,8,13,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176339
  decide +kernel

theorem step143216 : Forces 14 118 14 [1,3,11,12,0,6,10,8,13,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165997
  decide +kernel

theorem step143217 : Forces 14 118 14 [1,3,11,12,0,6,10,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102957 : Forces 14 118 13 [1,3,11,12,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143216⟩, True.intro⟩, step143217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102958 : Forces 14 118 13 [1,3,11,0,12,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step143218 : Forces 14 118 14 [1,3,11,0,0,6,10,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step143219 : Forces 14 118 14 [1,3,11,13,0,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step143220 : Forces 14 118 14 [1,3,11,0,13,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143221 : Forces 14 118 14 [1,3,11,0,0,6,10,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102959 : Forces 14 118 13 [1,3,11,0,0,6,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step143218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143219⟩, step143220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102960 : Forces 14 118 13 [1,3,11,0,0,6,10,8,0,9,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a525025271e68841842082102),(1428,p 0x1325281a2108)] ?_
  decide +kernel

theorem step59845 : Forces 14 118 12 [1,3,11,0,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102957⟩, step102958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102959⟩, True.intro⟩, step102960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102961 : Forces 14 118 13 [1,3,0,11,0,6,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102962 : Forces 14 118 13 [1,3,12,11,0,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102963 : Forces 14 118 13 [1,3,0,11,12,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step143222 : Forces 14 118 14 [1,3,0,11,0,6,10,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143223 : Forces 14 118 14 [1,3,13,11,0,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step143224 : Forces 14 118 14 [1,3,0,11,13,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143225 : Forces 14 118 14 [1,3,0,11,0,6,10,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102964 : Forces 14 118 13 [1,3,0,11,0,6,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step143222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143223⟩, True.intro⟩, step143224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143226 : Forces 14 118 14 [1,3,0,11,0,6,10,8,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step143227 : Forces 14 118 14 [1,3,13,11,0,6,10,8,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step143228 : Forces 14 118 14 [1,3,0,11,13,6,10,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step143229 : Forces 14 118 14 [1,3,0,11,0,6,10,8,13,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step102965 : Forces 14 118 13 [1,3,0,11,0,6,10,8,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step143226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143227⟩, True.intro⟩, step143228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59846 : Forces 14 118 12 [1,3,0,11,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102962⟩, True.intro⟩, step102963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102964⟩, True.intro⟩, step102965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102966 : Forces 14 118 13 [1,3,0,0,11,6,10,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102967 : Forces 14 118 13 [1,3,12,0,11,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143230 : Forces 14 118 14 [1,3,0,12,11,6,10,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143231 : Forces 14 118 14 [1,3,13,12,11,6,10,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143232 : Forces 14 118 14 [1,3,0,12,11,6,10,8,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143233 : Forces 14 118 14 [1,3,0,12,11,6,10,8,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step102968 : Forces 14 118 13 [1,3,0,12,11,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step143230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143232⟩, True.intro⟩, step143233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143234 : Forces 14 118 14 [1,3,0,0,11,6,10,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step143235 : Forces 14 118 14 [1,3,13,0,11,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step143236 : Forces 14 118 14 [1,3,0,13,11,6,10,8,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step143237 : Forces 14 118 14 [1,3,0,0,11,6,10,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102969 : Forces 14 118 13 [1,3,0,0,11,6,10,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step143234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143235⟩, step143236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102970 : Forces 14 118 13 [1,3,0,0,11,6,10,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59847 : Forces 14 118 12 [1,3,0,0,11,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102967⟩, step102968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102969⟩, True.intro⟩, step102970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102971 : Forces 14 118 13 [1,3,0,0,0,6,10,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step102972 : Forces 14 118 13 [1,3,12,0,0,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143238 : Forces 14 118 14 [1,3,0,12,0,6,10,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143239 : Forces 14 118 14 [1,3,13,12,0,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step143240 : Forces 14 118 14 [1,3,0,12,13,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143241 : Forces 14 118 14 [1,3,0,12,0,6,10,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102973 : Forces 14 118 13 [1,3,0,12,0,6,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step143238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143239⟩, True.intro⟩, step143240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102974 : Forces 14 118 13 [1,3,0,0,12,6,10,8,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step102975 : Forces 14 118 13 [1,3,0,0,0,6,10,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59848 : Forces 14 118 12 [1,3,0,0,0,6,10,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102972⟩, step102973⟩, step102974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59849 : Forces 14 118 12 [1,3,0,0,0,6,10,8,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step32124 : Forces 14 118 11 [1,3,0,0,0,6,10,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59845⟩, step59846⟩, step59847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59848⟩, True.intro⟩, step59849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59850 : Forces 14 118 12 [1,3,0,0,0,6,0,8,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step102976 : Forces 14 118 13 [1,3,11,0,0,6,0,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step102977 : Forces 14 118 13 [1,3,11,12,0,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step102978 : Forces 14 118 13 [1,3,11,0,12,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step102979 : Forces 14 118 13 [1,3,11,0,0,6,12,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step102980 : Forces 14 118 13 [1,3,11,0,0,6,0,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59851 : Forces 14 118 12 [1,3,11,0,0,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102977⟩, step102978⟩, True.intro⟩, step102979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102981 : Forces 14 118 13 [1,3,0,11,0,6,0,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step102982 : Forces 14 118 13 [1,3,12,11,0,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step102983 : Forces 14 118 13 [1,3,0,11,12,6,0,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step102984 : Forces 14 118 13 [1,3,0,11,0,6,12,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step102985 : Forces 14 118 13 [1,3,0,11,0,6,0,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59852 : Forces 14 118 12 [1,3,0,11,0,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102982⟩, True.intro⟩, step102983⟩, True.intro⟩, step102984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102986 : Forces 14 118 13 [1,3,0,0,11,6,0,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step143242 : Forces 14 118 14 [1,3,12,0,11,6,0,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143243 : Forces 14 118 14 [1,3,12,13,11,6,0,8,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step143244 : Forces 14 118 14 [1,3,12,0,11,6,13,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step143245 : Forces 14 118 14 [1,3,12,0,11,6,0,8,10,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step102987 : Forces 14 118 13 [1,3,12,0,11,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step143242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143243⟩, True.intro⟩, True.intro⟩, step143244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102988 : Forces 14 118 13 [1,3,0,12,11,6,0,8,10,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102989 : Forces 14 118 13 [1,3,0,0,11,6,12,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step102990 : Forces 14 118 13 [1,3,0,0,11,6,0,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59853 : Forces 14 118 12 [1,3,0,0,11,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102987⟩, step102988⟩, True.intro⟩, True.intro⟩, step102989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59854 : Forces 14 118 12 [1,3,0,0,0,6,11,8,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59855 : Forces 14 118 12 [1,3,0,0,0,6,0,8,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32125 : Forces 14 118 11 [1,3,0,0,0,6,0,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step59850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59851⟩, step59852⟩, step59853⟩, True.intro⟩, step59854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59856 : Forces 14 118 12 [1,3,0,0,0,6,0,8,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step59857 : Forces 14 118 12 [1,3,11,0,0,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step102991 : Forces 14 118 13 [1,3,0,11,0,6,0,8,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step102992 : Forces 14 118 13 [1,3,12,11,0,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step143246 : Forces 14 118 14 [1,3,0,11,12,6,0,8,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step143247 : Forces 14 118 14 [1,3,13,11,12,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step143248 : Forces 14 118 14 [1,3,0,11,12,6,13,8,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step143249 : Forces 14 118 14 [1,3,0,11,12,6,0,8,13,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step102993 : Forces 14 118 13 [1,3,0,11,12,6,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step143246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143248⟩, True.intro⟩, step143249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102994 : Forces 14 118 13 [1,3,0,11,0,6,12,8,0,9,10,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step102995 : Forces 14 118 13 [1,3,0,11,0,6,0,8,12,9,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step59858 : Forces 14 118 12 [1,3,0,11,0,6,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step102991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102992⟩, True.intro⟩, step102993⟩, True.intro⟩, step102994⟩, True.intro⟩, step102995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59859 : Forces 14 118 12 [1,3,0,0,11,6,0,8,0,9,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step59860 : Forces 14 118 12 [1,3,0,0,0,6,11,8,0,9,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step59861 : Forces 14 118 12 [1,3,0,0,0,6,0,8,11,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step32126 : Forces 14 118 11 [1,3,0,0,0,6,0,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step59856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59857⟩, step59858⟩, step59859⟩, True.intro⟩, step59860⟩, True.intro⟩, step59861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17398 : Forces 14 118 10 [1,3,0,0,0,6,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32121⟩, step32122⟩, step32123⟩, True.intro⟩, step32124⟩, True.intro⟩, step32125⟩, True.intro⟩, step32126⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
