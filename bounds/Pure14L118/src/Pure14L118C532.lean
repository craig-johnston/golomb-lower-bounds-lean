import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33142 : Forces 14 118 11 [1,3,0,0,9,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step63306 : Forces 14 118 12 [1,3,10,0,9,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step63307 : Forces 14 118 12 [1,3,10,11,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step109972 : Forces 14 118 13 [1,3,10,0,9,8,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step109973 : Forces 14 118 13 [1,3,10,12,9,8,11,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step177235 : Forces 14 118 16 [1,3,10,0,9,8,11,12,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177236 : Forces 14 118 16 [1,3,10,15,9,8,11,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step183013 : Forces 14 118 17 [1,3,10,0,9,8,11,12,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183014 : Forces 14 118 17 [1,3,10,16,9,8,11,12,15,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step183015 : Forces 14 118 17 [1,3,10,0,9,8,11,12,15,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177237 : Forces 14 118 16 [1,3,10,0,9,8,11,12,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step183013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177238 : Forces 14 118 16 [1,3,10,0,9,8,11,12,0,6,15,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step167460 : Forces 14 118 15 [1,3,10,0,9,8,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177237⟩, True.intro⟩, step177238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148820 : Forces 14 118 14 [1,3,10,0,9,8,11,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167460
  decide +kernel

theorem step109974 : Forces 14 118 13 [1,3,10,0,9,8,11,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148820
  decide +kernel

theorem step109975 : Forces 14 118 13 [1,3,10,0,9,8,11,0,12,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step109976 : Forces 14 118 13 [1,3,10,0,9,8,11,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63308 : Forces 14 118 12 [1,3,10,0,9,8,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109974⟩, step109975⟩, True.intro⟩, step109976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109977 : Forces 14 118 13 [1,3,10,0,9,8,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step109978 : Forces 14 118 13 [1,3,10,12,9,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step177239 : Forces 14 118 16 [1,3,10,0,9,8,12,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177240 : Forces 14 118 16 [1,3,10,15,9,8,12,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step183016 : Forces 14 118 17 [1,3,10,0,9,8,12,11,15,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183017 : Forces 14 118 17 [1,3,10,16,9,8,12,11,15,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step183018 : Forces 14 118 17 [1,3,10,0,9,8,12,11,15,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177241 : Forces 14 118 16 [1,3,10,0,9,8,12,11,15,6,0,5,2] [] Required := by
  refine splitGap ?_ step183016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177242 : Forces 14 118 16 [1,3,10,0,9,8,12,11,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167461 : Forces 14 118 15 [1,3,10,0,9,8,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177241⟩, True.intro⟩, step177242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148821 : Forces 14 118 14 [1,3,10,0,9,8,12,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167461
  decide +kernel

theorem step109979 : Forces 14 118 13 [1,3,10,0,9,8,12,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148821
  decide +kernel

theorem step177243 : Forces 14 118 16 [1,3,10,0,9,8,0,11,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177244 : Forces 14 118 16 [1,3,10,15,9,8,0,11,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step177245 : Forces 14 118 16 [1,3,10,0,9,8,15,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step183019 : Forces 14 118 17 [1,3,10,0,9,8,0,11,12,6,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step183020 : Forces 14 118 17 [1,3,10,16,9,8,0,11,12,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step183021 : Forces 14 118 17 [1,3,10,0,9,8,16,11,12,6,15,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step177246 : Forces 14 118 16 [1,3,10,0,9,8,0,11,12,6,15,5,2] [] Required := by
  refine splitGap ?_ step183019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183020⟩, True.intro⟩, True.intro⟩, step183021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167462 : Forces 14 118 15 [1,3,10,0,9,8,0,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177244⟩, True.intro⟩, True.intro⟩, step177245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148822 : Forces 14 118 14 [1,3,10,0,9,8,0,11,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167462
  decide +kernel

theorem step109980 : Forces 14 118 13 [1,3,10,0,9,8,0,11,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step148822
  decide +kernel

theorem step109981 : Forces 14 118 13 [1,3,10,0,9,8,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63309 : Forces 14 118 12 [1,3,10,0,9,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109978⟩, True.intro⟩, True.intro⟩, step109979⟩, True.intro⟩, step109980⟩, True.intro⟩, step109981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63310 : Forces 14 118 12 [1,3,10,0,9,8,0,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63311 : Forces 14 118 12 [1,3,10,0,9,8,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step33143 : Forces 14 118 11 [1,3,10,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63307⟩, True.intro⟩, True.intro⟩, step63308⟩, step63309⟩, step63310⟩, True.intro⟩, step63311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63312 : Forces 14 118 12 [1,3,0,10,9,8,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step63313 : Forces 14 118 12 [1,3,11,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step63314 : Forces 14 118 12 [1,3,0,10,9,8,11,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step109982 : Forces 14 118 13 [1,3,0,10,9,8,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step109983 : Forces 14 118 13 [1,3,12,10,9,8,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148823 : Forces 14 118 14 [1,3,0,10,9,8,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148824 : Forces 14 118 14 [1,3,13,10,9,8,12,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step148825 : Forces 14 118 14 [1,3,0,10,9,8,12,11,13,6,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step148826 : Forces 14 118 14 [1,3,0,10,9,8,12,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109984 : Forces 14 118 13 [1,3,0,10,9,8,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148825⟩, True.intro⟩, step148826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109985 : Forces 14 118 13 [1,3,0,10,9,8,0,11,12,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109986 : Forces 14 118 13 [1,3,0,10,9,8,0,11,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63315 : Forces 14 118 12 [1,3,0,10,9,8,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109984⟩, True.intro⟩, step109985⟩, True.intro⟩, step109986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63316 : Forces 14 118 12 [1,3,0,10,9,8,0,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63317 : Forces 14 118 12 [1,3,0,10,9,8,0,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step33144 : Forces 14 118 11 [1,3,0,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63314⟩, step63315⟩, step63316⟩, True.intro⟩, step63317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63318 : Forces 14 118 12 [1,3,0,0,9,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step109987 : Forces 14 118 13 [1,3,11,0,9,8,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step109988 : Forces 14 118 13 [1,3,11,12,9,8,10,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step148827 : Forces 14 118 14 [1,3,11,0,9,8,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148828 : Forces 14 118 14 [1,3,11,13,9,8,10,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step183022 : Forces 14 118 17 [1,3,11,0,9,8,10,12,13,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183023 : Forces 14 118 17 [1,3,11,16,9,8,10,12,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step183024 : Forces 14 118 17 [1,3,11,0,9,8,10,12,13,6,16,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step177247 : Forces 14 118 16 [1,3,11,0,9,8,10,12,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step183022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167463 : Forces 14 118 15 [1,3,11,0,9,8,10,12,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177247
  decide +kernel

theorem step148829 : Forces 14 118 14 [1,3,11,0,9,8,10,12,13,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167463
  decide +kernel

theorem step148830 : Forces 14 118 14 [1,3,11,0,9,8,10,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step109989 : Forces 14 118 13 [1,3,11,0,9,8,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148829⟩, True.intro⟩, step148830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109990 : Forces 14 118 13 [1,3,11,0,9,8,10,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step109991 : Forces 14 118 13 [1,3,11,0,9,8,10,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63319 : Forces 14 118 12 [1,3,11,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109989⟩, step109990⟩, True.intro⟩, step109991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109992 : Forces 14 118 13 [1,3,0,11,9,8,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step109993 : Forces 14 118 13 [1,3,12,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step148831 : Forces 14 118 14 [1,3,0,11,9,8,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step148832 : Forces 14 118 14 [1,3,13,11,9,8,10,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step167464 : Forces 14 118 15 [1,3,0,11,9,8,10,12,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step167465 : Forces 14 118 15 [1,3,14,11,9,8,10,12,13,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step167466 : Forces 14 118 15 [1,3,0,11,9,8,10,12,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step148833 : Forces 14 118 14 [1,3,0,11,9,8,10,12,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148834 : Forces 14 118 14 [1,3,0,11,9,8,10,12,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step109994 : Forces 14 118 13 [1,3,0,11,9,8,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148833⟩, True.intro⟩, step148834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109995 : Forces 14 118 13 [1,3,0,11,9,8,10,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step109996 : Forces 14 118 13 [1,3,0,11,9,8,10,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63320 : Forces 14 118 12 [1,3,0,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109994⟩, step109995⟩, True.intro⟩, step109996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109997 : Forces 14 118 13 [1,3,0,0,9,8,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148835 : Forces 14 118 14 [1,3,12,0,9,8,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148836 : Forces 14 118 14 [1,3,12,13,9,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step167467 : Forces 14 118 15 [1,3,12,0,9,8,10,11,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167468 : Forces 14 118 15 [1,3,12,14,9,8,10,11,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step167469 : Forces 14 118 15 [1,3,12,0,9,8,10,11,13,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step148837 : Forces 14 118 14 [1,3,12,0,9,8,10,11,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step167467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148838 : Forces 14 118 14 [1,3,12,0,9,8,10,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step109998 : Forces 14 118 13 [1,3,12,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148837⟩, True.intro⟩, step148838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109999 : Forces 14 118 13 [1,3,0,12,9,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step110000 : Forces 14 118 13 [1,3,0,0,9,8,10,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110001 : Forces 14 118 13 [1,3,0,0,9,8,10,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63321 : Forces 14 118 12 [1,3,0,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step109997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109998⟩, step109999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110000⟩, True.intro⟩, step110001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63322 : Forces 14 118 12 [1,3,0,0,9,8,10,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63323 : Forces 14 118 12 [1,3,0,0,9,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33145 : Forces 14 118 11 [1,3,0,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63319⟩, step63320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63321⟩, step63322⟩, True.intro⟩, step63323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63324 : Forces 14 118 12 [1,3,0,0,9,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step110002 : Forces 14 118 13 [1,3,11,0,9,8,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step110003 : Forces 14 118 13 [1,3,11,12,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step148839 : Forces 14 118 14 [1,3,11,0,9,8,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148840 : Forces 14 118 14 [1,3,11,13,9,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step148841 : Forces 14 118 14 [1,3,11,0,9,8,12,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148842 : Forces 14 118 14 [1,3,11,0,9,8,12,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110004 : Forces 14 118 13 [1,3,11,0,9,8,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148841⟩, True.intro⟩, step148842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148843 : Forces 14 118 14 [1,3,11,0,9,8,0,10,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148844 : Forces 14 118 14 [1,3,11,13,9,8,0,10,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step183025 : Forces 14 118 17 [1,3,11,0,9,8,13,10,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183026 : Forces 14 118 17 [1,3,11,16,9,8,13,10,12,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step183027 : Forces 14 118 17 [1,3,11,0,9,8,13,10,12,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177248 : Forces 14 118 16 [1,3,11,0,9,8,13,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167470 : Forces 14 118 15 [1,3,11,0,9,8,13,10,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177248
  decide +kernel

theorem step148845 : Forces 14 118 14 [1,3,11,0,9,8,13,10,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167470
  decide +kernel

theorem step148846 : Forces 14 118 14 [1,3,11,0,9,8,0,10,12,6,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step110005 : Forces 14 118 13 [1,3,11,0,9,8,0,10,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step148843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148844⟩, True.intro⟩, True.intro⟩, step148845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110006 : Forces 14 118 13 [1,3,11,0,9,8,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63325 : Forces 14 118 12 [1,3,11,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110003⟩, True.intro⟩, True.intro⟩, step110004⟩, True.intro⟩, step110005⟩, True.intro⟩, step110006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110007 : Forces 14 118 13 [1,3,0,11,9,8,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110008 : Forces 14 118 13 [1,3,12,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step110009 : Forces 14 118 13 [1,3,0,11,9,8,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step110010 : Forces 14 118 13 [1,3,0,11,9,8,0,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step110011 : Forces 14 118 13 [1,3,0,11,9,8,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63326 : Forces 14 118 12 [1,3,0,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110009⟩, True.intro⟩, step110010⟩, True.intro⟩, step110011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110012 : Forces 14 118 13 [1,3,0,0,9,8,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step148847 : Forces 14 118 14 [1,3,12,0,9,8,11,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step148848 : Forces 14 118 14 [1,3,12,13,9,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step148849 : Forces 14 118 14 [1,3,12,0,9,8,11,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step148850 : Forces 14 118 14 [1,3,12,0,9,8,11,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110013 : Forces 14 118 13 [1,3,12,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step148847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148849⟩, True.intro⟩, step148850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110014 : Forces 14 118 13 [1,3,0,12,9,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step110015 : Forces 14 118 13 [1,3,0,0,9,8,11,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step110016 : Forces 14 118 13 [1,3,0,0,9,8,11,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63327 : Forces 14 118 12 [1,3,0,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110013⟩, step110014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110015⟩, True.intro⟩, step110016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63328 : Forces 14 118 12 [1,3,0,0,9,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63329 : Forces 14 118 12 [1,3,0,0,9,8,0,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step33146 : Forces 14 118 11 [1,3,0,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63325⟩, step63326⟩, True.intro⟩, True.intro⟩, step63327⟩, True.intro⟩, step63328⟩, True.intro⟩, step63329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63330 : Forces 14 118 12 [1,3,0,0,9,8,0,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step110017 : Forces 14 118 13 [1,3,11,0,9,8,0,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step110018 : Forces 14 118 13 [1,3,11,12,9,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step148851 : Forces 14 118 14 [1,3,11,0,9,8,12,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148852 : Forces 14 118 14 [1,3,11,13,9,8,12,0,10,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step148853 : Forces 14 118 14 [1,3,11,0,9,8,12,13,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step148854 : Forces 14 118 14 [1,3,11,0,9,8,12,0,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110019 : Forces 14 118 13 [1,3,11,0,9,8,12,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148853⟩, True.intro⟩, True.intro⟩, step148854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148855 : Forces 14 118 14 [1,3,11,0,9,8,0,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step148856 : Forces 14 118 14 [1,3,11,13,9,8,0,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step186568 : Forces 14 118 19 [1,3,11,0,9,8,13,12,10,6,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186569 : Forces 14 118 19 [1,3,11,18,9,8,13,12,10,6,0,5,2] [] Required := by
  refine collision 1 5 6 10 41 ?_
  decide +kernel

theorem step186570 : Forces 14 118 19 [1,3,11,0,9,8,13,12,10,6,18,5,2] [] Required := by
  refine collision 6 8 10 13 25 ?_
  decide +kernel

theorem step185658 : Forces 14 118 18 [1,3,11,0,9,8,13,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step186568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183028 : Forces 14 118 17 [1,3,11,0,9,8,13,12,10,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step185658
  decide +kernel

theorem step177249 : Forces 14 118 16 [1,3,11,0,9,8,13,12,10,6,0,5,2] [] Required := by
  refine advance 8 10 ?_ step183028
  decide +kernel

theorem step167471 : Forces 14 118 15 [1,3,11,0,9,8,13,12,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177249
  decide +kernel

theorem step148857 : Forces 14 118 14 [1,3,11,0,9,8,13,12,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167471
  decide +kernel

theorem step148858 : Forces 14 118 14 [1,3,11,0,9,8,0,12,10,6,13,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step110020 : Forces 14 118 13 [1,3,11,0,9,8,0,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148856⟩, True.intro⟩, True.intro⟩, step148857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110021 : Forces 14 118 13 [1,3,11,0,9,8,0,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63331 : Forces 14 118 12 [1,3,11,0,9,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110018⟩, True.intro⟩, True.intro⟩, step110019⟩, step110020⟩, True.intro⟩, True.intro⟩, step110021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63332 : Forces 14 118 12 [1,3,0,11,9,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step110022 : Forces 14 118 13 [1,3,0,0,9,8,11,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110023 : Forces 14 118 13 [1,3,12,0,9,8,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step148859 : Forces 14 118 14 [1,3,0,12,9,8,11,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step148860 : Forces 14 118 14 [1,3,13,12,9,8,11,0,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148861 : Forces 14 118 14 [1,3,0,12,9,8,11,13,10,6,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step148862 : Forces 14 118 14 [1,3,0,12,9,8,11,0,10,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step110024 : Forces 14 118 13 [1,3,0,12,9,8,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148861⟩, True.intro⟩, True.intro⟩, step148862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110025 : Forces 14 118 13 [1,3,0,0,9,8,11,12,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step110026 : Forces 14 118 13 [1,3,0,0,9,8,11,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63333 : Forces 14 118 12 [1,3,0,0,9,8,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110023⟩, step110024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110025⟩, True.intro⟩, True.intro⟩, step110026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110027 : Forces 14 118 13 [1,3,0,0,9,8,0,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step110028 : Forces 14 118 13 [1,3,12,0,9,8,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110029 : Forces 14 118 13 [1,3,0,12,9,8,0,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step148863 : Forces 14 118 14 [1,3,0,0,9,8,12,11,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step148864 : Forces 14 118 14 [1,3,13,0,9,8,12,11,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step148865 : Forces 14 118 14 [1,3,0,13,9,8,12,11,10,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step148866 : Forces 14 118 14 [1,3,0,0,9,8,12,11,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110030 : Forces 14 118 13 [1,3,0,0,9,8,12,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step148863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148864⟩, step148865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110031 : Forces 14 118 13 [1,3,0,0,9,8,0,11,10,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step63334 : Forces 14 118 12 [1,3,0,0,9,8,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110028⟩, step110029⟩, True.intro⟩, True.intro⟩, step110030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63335 : Forces 14 118 12 [1,3,0,0,9,8,0,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33147 : Forces 14 118 11 [1,3,0,0,9,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63331⟩, step63332⟩, True.intro⟩, True.intro⟩, step63333⟩, step63334⟩, True.intro⟩, True.intro⟩, step63335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33148 : Forces 14 118 11 [1,3,0,0,9,8,0,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17611 : Forces 14 118 10 [1,3,0,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33143⟩, step33144⟩, True.intro⟩, True.intro⟩, step33145⟩, step33146⟩, step33147⟩, True.intro⟩, step33148⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
