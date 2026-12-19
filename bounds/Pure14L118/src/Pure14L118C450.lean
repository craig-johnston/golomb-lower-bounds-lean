import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32183 : Forces 14 118 11 [1,3,9,0,0,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step32184 : Forces 14 118 11 [1,3,9,10,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 5 [(1,p 0xd98b5154d11ce61a2948),(2,p 0x1344739c294a)] ?_
  decide +kernel

theorem step32185 : Forces 14 118 11 [1,3,9,0,10,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b59344739c2108)] ?_
  decide +kernel

theorem step32186 : Forces 14 118 11 [1,3,9,0,0,6,10,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step60042 : Forces 14 118 12 [1,3,9,0,0,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step60043 : Forces 14 118 12 [1,3,9,11,0,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941120e61a3148),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step60044 : Forces 14 118 12 [1,3,9,0,11,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step60045 : Forces 14 118 12 [1,3,9,0,0,6,11,10,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step166022 : Forces 14 118 15 [1,3,9,0,0,6,0,10,11,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176402 : Forces 14 118 16 [1,3,9,14,0,6,0,10,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176403 : Forces 14 118 16 [1,3,9,14,15,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step176404 : Forces 14 118 16 [1,3,9,14,0,6,15,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176405 : Forces 14 118 16 [1,3,9,14,0,6,0,10,11,8,15,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step166023 : Forces 14 118 15 [1,3,9,14,0,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176403⟩, True.intro⟩, step176404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176406 : Forces 14 118 16 [1,3,9,0,14,6,0,10,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176407 : Forces 14 118 16 [1,3,9,15,14,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step176408 : Forces 14 118 16 [1,3,9,0,14,6,15,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176409 : Forces 14 118 16 [1,3,9,0,14,6,0,10,11,8,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166024 : Forces 14 118 15 [1,3,9,0,14,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176407⟩, True.intro⟩, True.intro⟩, step176408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176410 : Forces 14 118 16 [1,3,9,0,0,6,14,10,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step176411 : Forces 14 118 16 [1,3,9,15,0,6,14,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step176412 : Forces 14 118 16 [1,3,9,0,15,6,14,10,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step176413 : Forces 14 118 16 [1,3,9,0,0,6,14,10,11,8,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166025 : Forces 14 118 15 [1,3,9,0,0,6,14,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176411⟩, step176412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166026 : Forces 14 118 15 [1,3,9,0,0,6,0,10,11,8,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step143557 : Forces 14 118 14 [1,3,9,0,0,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step166022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166023⟩, step166024⟩, True.intro⟩, step166025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103358 : Forces 14 118 13 [1,3,9,0,0,6,0,10,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step143557
  decide +kernel

theorem step60046 : Forces 14 118 12 [1,3,9,0,0,6,0,10,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step103358
  decide +kernel

theorem step60047 : Forces 14 118 12 [1,3,9,0,0,6,0,10,0,8,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32187 : Forces 14 118 11 [1,3,9,0,0,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60043⟩, step60044⟩, True.intro⟩, step60045⟩, True.intro⟩, step60046⟩, True.intro⟩, step60047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60048 : Forces 14 118 12 [1,3,9,0,0,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step60049 : Forces 14 118 12 [1,3,9,11,0,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 10000 [(1429,p 0x365ad44d11ce61a2948),(1428,p 0x1ab5933c7398314a),(2857,p 0x44739c294a)] ?_
  decide +kernel

theorem step60050 : Forces 14 118 12 [1,3,9,0,11,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad644739c2108)] ?_
  decide +kernel

theorem step60051 : Forces 14 118 12 [1,3,9,0,0,6,11,0,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step166027 : Forces 14 118 15 [1,3,9,0,0,6,0,11,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176414 : Forces 14 118 16 [1,3,9,14,0,6,0,11,10,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step176415 : Forces 14 118 16 [1,3,9,14,15,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step176416 : Forces 14 118 16 [1,3,9,14,0,6,15,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176417 : Forces 14 118 16 [1,3,9,14,0,6,0,11,10,8,15,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step166028 : Forces 14 118 15 [1,3,9,14,0,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step176414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176415⟩, True.intro⟩, step176416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176418 : Forces 14 118 16 [1,3,9,0,14,6,0,11,10,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176419 : Forces 14 118 16 [1,3,9,15,14,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step176420 : Forces 14 118 16 [1,3,9,0,14,6,15,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176421 : Forces 14 118 16 [1,3,9,0,14,6,0,11,10,8,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166029 : Forces 14 118 15 [1,3,9,0,14,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step176418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176419⟩, True.intro⟩, True.intro⟩, step176420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176422 : Forces 14 118 16 [1,3,9,0,0,6,14,11,10,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step182393 : Forces 14 118 17 [1,3,9,15,0,6,14,11,10,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182394 : Forces 14 118 17 [1,3,9,15,16,6,14,11,10,8,0,5,2] [] Required := by
  refine collision 1 5 6 10 43 ?_
  decide +kernel

theorem step182395 : Forces 14 118 17 [1,3,9,15,0,6,14,11,10,8,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176423 : Forces 14 118 16 [1,3,9,15,0,6,14,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step182393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176424 : Forces 14 118 16 [1,3,9,0,15,6,14,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step176425 : Forces 14 118 16 [1,3,9,0,0,6,14,11,10,8,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166030 : Forces 14 118 15 [1,3,9,0,0,6,14,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step176422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176423⟩, step176424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166031 : Forces 14 118 15 [1,3,9,0,0,6,0,11,10,8,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step143558 : Forces 14 118 14 [1,3,9,0,0,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step166027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166028⟩, step166029⟩, True.intro⟩, step166030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103359 : Forces 14 118 13 [1,3,9,0,0,6,0,11,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step143558
  decide +kernel

theorem step60052 : Forces 14 118 12 [1,3,9,0,0,6,0,11,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step103359
  decide +kernel

theorem step60053 : Forces 14 118 12 [1,3,9,0,0,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32188 : Forces 14 118 11 [1,3,9,0,0,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step60048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60049⟩, step60050⟩, True.intro⟩, step60051⟩, step60052⟩, True.intro⟩, True.intro⟩, step60053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32189 : Forces 14 118 11 [1,3,9,0,0,6,0,0,0,8,10,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x174d11ce61e58841842082102),(1666,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step17409 : Forces 14 118 10 [1,3,9,0,0,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32184⟩, step32185⟩, True.intro⟩, step32186⟩, step32187⟩, step32188⟩, True.intro⟩, step32189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32190 : Forces 14 118 11 [1,3,0,9,0,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step32191 : Forces 14 118 11 [1,3,10,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5154d11ce61a2948),(1,p 0x1344739c294a)] ?_
  decide +kernel

theorem step60054 : Forces 14 118 12 [1,3,0,9,10,6,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step60055 : Forces 14 118 12 [1,3,11,9,10,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step103360 : Forces 14 118 13 [1,3,0,9,10,6,11,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103361 : Forces 14 118 13 [1,3,12,9,10,6,11,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143559 : Forces 14 118 14 [1,3,0,9,10,6,11,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143560 : Forces 14 118 14 [1,3,13,9,10,6,11,12,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143561 : Forces 14 118 14 [1,3,0,9,10,6,11,12,13,8,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step166032 : Forces 14 118 15 [1,3,0,9,10,6,11,12,0,8,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step166033 : Forces 14 118 15 [1,3,14,9,10,6,11,12,0,8,13,5,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step166034 : Forces 14 118 15 [1,3,0,9,10,6,11,12,14,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 26 ?_
  decide +kernel

theorem step143562 : Forces 14 118 14 [1,3,0,9,10,6,11,12,0,8,13,5,2] [] Required := by
  refine splitGap ?_ step166032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103362 : Forces 14 118 13 [1,3,0,9,10,6,11,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143561⟩, True.intro⟩, step143562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143563 : Forces 14 118 14 [1,3,0,9,10,6,11,0,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143564 : Forces 14 118 14 [1,3,13,9,10,6,11,0,12,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step143565 : Forces 14 118 14 [1,3,0,9,10,6,11,13,12,8,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step143566 : Forces 14 118 14 [1,3,0,9,10,6,11,0,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103363 : Forces 14 118 13 [1,3,0,9,10,6,11,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143565⟩, True.intro⟩, True.intro⟩, step143566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103364 : Forces 14 118 13 [1,3,0,9,10,6,11,0,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60056 : Forces 14 118 12 [1,3,0,9,10,6,11,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103362⟩, step103363⟩, True.intro⟩, step103364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103365 : Forces 14 118 13 [1,3,0,9,10,6,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103366 : Forces 14 118 13 [1,3,12,9,10,6,0,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143567 : Forces 14 118 14 [1,3,0,9,10,6,12,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143568 : Forces 14 118 14 [1,3,13,9,10,6,12,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step143569 : Forces 14 118 14 [1,3,0,9,10,6,12,11,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143570 : Forces 14 118 14 [1,3,0,9,10,6,12,11,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103367 : Forces 14 118 13 [1,3,0,9,10,6,12,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143569⟩, True.intro⟩, step143570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103368 : Forces 14 118 13 [1,3,0,9,10,6,0,11,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103369 : Forces 14 118 13 [1,3,0,9,10,6,0,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60057 : Forces 14 118 12 [1,3,0,9,10,6,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103367⟩, True.intro⟩, step103368⟩, True.intro⟩, step103369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60058 : Forces 14 118 12 [1,3,0,9,10,6,0,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step60059 : Forces 14 118 12 [1,3,0,9,10,6,0,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32192 : Forces 14 118 11 [1,3,0,9,10,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60056⟩, step60057⟩, step60058⟩, True.intro⟩, step60059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60060 : Forces 14 118 12 [1,3,0,9,0,6,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103370 : Forces 14 118 13 [1,3,11,9,0,6,10,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step103371 : Forces 14 118 13 [1,3,11,9,12,6,10,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step143571 : Forces 14 118 14 [1,3,11,9,0,6,10,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step143572 : Forces 14 118 14 [1,3,11,9,13,6,10,12,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step185498 : Forces 14 118 18 [1,3,11,9,0,6,10,12,13,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step185499 : Forces 14 118 18 [1,3,11,9,17,6,10,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step185500 : Forces 14 118 18 [1,3,11,9,0,6,10,12,13,8,17,5,2] [] Required := by
  refine collision 0 4 10 13 24 ?_
  decide +kernel

theorem step182396 : Forces 14 118 17 [1,3,11,9,0,6,10,12,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step185498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176426 : Forces 14 118 16 [1,3,11,9,0,6,10,12,13,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182396
  decide +kernel

theorem step166035 : Forces 14 118 15 [1,3,11,9,0,6,10,12,13,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176426
  decide +kernel

theorem step143573 : Forces 14 118 14 [1,3,11,9,0,6,10,12,13,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166035
  decide +kernel

theorem step143574 : Forces 14 118 14 [1,3,11,9,0,6,10,12,0,8,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step103372 : Forces 14 118 13 [1,3,11,9,0,6,10,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143573⟩, True.intro⟩, step143574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103373 : Forces 14 118 13 [1,3,11,9,0,6,10,0,12,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step103374 : Forces 14 118 13 [1,3,11,9,0,6,10,0,0,8,12,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step60061 : Forces 14 118 12 [1,3,11,9,0,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103371⟩, True.intro⟩, True.intro⟩, step103372⟩, step103373⟩, True.intro⟩, step103374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103375 : Forces 14 118 13 [1,3,0,9,11,6,10,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103376 : Forces 14 118 13 [1,3,12,9,11,6,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143575 : Forces 14 118 14 [1,3,0,9,11,6,10,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143576 : Forces 14 118 14 [1,3,13,9,11,6,10,12,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step166036 : Forces 14 118 15 [1,3,0,9,11,6,10,12,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166037 : Forces 14 118 15 [1,3,14,9,11,6,10,12,13,8,0,5,2] [] Required := by
  refine collision 1 6 6 10 43 ?_
  decide +kernel

theorem step166038 : Forces 14 118 15 [1,3,0,9,11,6,10,12,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step143577 : Forces 14 118 14 [1,3,0,9,11,6,10,12,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step166036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143578 : Forces 14 118 14 [1,3,0,9,11,6,10,12,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103377 : Forces 14 118 13 [1,3,0,9,11,6,10,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143577⟩, True.intro⟩, step143578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103378 : Forces 14 118 13 [1,3,0,9,11,6,10,0,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step103379 : Forces 14 118 13 [1,3,0,9,11,6,10,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60062 : Forces 14 118 12 [1,3,0,9,11,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103377⟩, step103378⟩, True.intro⟩, step103379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103380 : Forces 14 118 13 [1,3,0,9,0,6,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103381 : Forces 14 118 13 [1,3,12,9,0,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step103382 : Forces 14 118 13 [1,3,0,9,12,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143579 : Forces 14 118 14 [1,3,0,9,0,6,10,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143580 : Forces 14 118 14 [1,3,13,9,0,6,10,11,12,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step166039 : Forces 14 118 15 [1,3,0,9,13,6,10,11,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166040 : Forces 14 118 15 [1,3,14,9,13,6,10,11,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step166041 : Forces 14 118 15 [1,3,0,9,13,6,10,11,12,8,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step143581 : Forces 14 118 14 [1,3,0,9,13,6,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143582 : Forces 14 118 14 [1,3,0,9,0,6,10,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103383 : Forces 14 118 13 [1,3,0,9,0,6,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143580⟩, True.intro⟩, step143581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103384 : Forces 14 118 13 [1,3,0,9,0,6,10,11,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step60063 : Forces 14 118 12 [1,3,0,9,0,6,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103381⟩, True.intro⟩, step103382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103383⟩, True.intro⟩, step103384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103385 : Forces 14 118 13 [1,3,0,9,0,6,10,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103386 : Forces 14 118 13 [1,3,12,9,0,6,10,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143583 : Forces 14 118 14 [1,3,0,9,12,6,10,0,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143584 : Forces 14 118 14 [1,3,13,9,12,6,10,0,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step166042 : Forces 14 118 15 [1,3,0,9,12,6,10,13,11,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166043 : Forces 14 118 15 [1,3,14,9,12,6,10,13,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step166044 : Forces 14 118 15 [1,3,0,9,12,6,10,13,11,8,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step143585 : Forces 14 118 14 [1,3,0,9,12,6,10,13,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step166042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143586 : Forces 14 118 14 [1,3,0,9,12,6,10,0,11,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103387 : Forces 14 118 13 [1,3,0,9,12,6,10,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143585⟩, True.intro⟩, True.intro⟩, step143586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143587 : Forces 14 118 14 [1,3,0,9,0,6,10,12,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143588 : Forces 14 118 14 [1,3,13,9,0,6,10,12,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step143589 : Forces 14 118 14 [1,3,0,9,13,6,10,12,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143590 : Forces 14 118 14 [1,3,0,9,0,6,10,12,11,8,13,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step103388 : Forces 14 118 13 [1,3,0,9,0,6,10,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143588⟩, True.intro⟩, step143589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103389 : Forces 14 118 13 [1,3,0,9,0,6,10,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60064 : Forces 14 118 12 [1,3,0,9,0,6,10,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103386⟩, True.intro⟩, step103387⟩, True.intro⟩, True.intro⟩, step103388⟩, True.intro⟩, True.intro⟩, step103389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60065 : Forces 14 118 12 [1,3,0,9,0,6,10,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32193 : Forces 14 118 11 [1,3,0,9,0,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60061⟩, True.intro⟩, step60062⟩, True.intro⟩, True.intro⟩, step60063⟩, step60064⟩, True.intro⟩, step60065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60066 : Forces 14 118 12 [1,3,0,9,0,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step103390 : Forces 14 118 13 [1,3,11,9,0,6,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step103391 : Forces 14 118 13 [1,3,11,9,12,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step143591 : Forces 14 118 14 [1,3,11,9,0,6,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step143592 : Forces 14 118 14 [1,3,11,9,13,6,12,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step143593 : Forces 14 118 14 [1,3,11,9,0,6,12,10,13,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step143594 : Forces 14 118 14 [1,3,11,9,0,6,12,10,0,8,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step103392 : Forces 14 118 13 [1,3,11,9,0,6,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143593⟩, True.intro⟩, step143594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103393 : Forces 14 118 13 [1,3,11,9,0,6,0,10,12,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step103394 : Forces 14 118 13 [1,3,11,9,0,6,0,10,0,8,12,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step60067 : Forces 14 118 12 [1,3,11,9,0,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103391⟩, True.intro⟩, step103392⟩, True.intro⟩, step103393⟩, True.intro⟩, step103394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103395 : Forces 14 118 13 [1,3,0,9,11,6,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step103396 : Forces 14 118 13 [1,3,12,9,11,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step143595 : Forces 14 118 14 [1,3,0,9,11,6,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143596 : Forces 14 118 14 [1,3,13,9,11,6,12,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step143597 : Forces 14 118 14 [1,3,0,9,11,6,12,10,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143598 : Forces 14 118 14 [1,3,0,9,11,6,12,10,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step103397 : Forces 14 118 13 [1,3,0,9,11,6,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step143595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143597⟩, True.intro⟩, step143598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103398 : Forces 14 118 13 [1,3,0,9,11,6,0,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step103399 : Forces 14 118 13 [1,3,0,9,11,6,0,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60068 : Forces 14 118 12 [1,3,0,9,11,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103397⟩, True.intro⟩, step103398⟩, True.intro⟩, step103399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103400 : Forces 14 118 13 [1,3,0,9,0,6,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step103401 : Forces 14 118 13 [1,3,12,9,0,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step103402 : Forces 14 118 13 [1,3,0,9,12,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step143599 : Forces 14 118 14 [1,3,0,9,0,6,11,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143600 : Forces 14 118 14 [1,3,13,9,0,6,11,10,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step143601 : Forces 14 118 14 [1,3,0,9,13,6,11,10,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step143602 : Forces 14 118 14 [1,3,0,9,0,6,11,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step103403 : Forces 14 118 13 [1,3,0,9,0,6,11,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step143599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143600⟩, True.intro⟩, step143601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103404 : Forces 14 118 13 [1,3,0,9,0,6,11,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60069 : Forces 14 118 12 [1,3,0,9,0,6,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step103400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103401⟩, True.intro⟩, step103402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103403⟩, True.intro⟩, step103404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103405 : Forces 14 118 13 [1,3,0,9,0,6,0,10,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step103406 : Forces 14 118 13 [1,3,12,9,0,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step103407 : Forces 14 118 13 [1,3,0,9,12,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step143603 : Forces 14 118 14 [1,3,0,9,0,6,12,10,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143604 : Forces 14 118 14 [1,3,13,9,0,6,12,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step143605 : Forces 14 118 14 [1,3,0,9,13,6,12,10,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step143606 : Forces 14 118 14 [1,3,0,9,0,6,12,10,11,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103408 : Forces 14 118 13 [1,3,0,9,0,6,12,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step143603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143604⟩, True.intro⟩, step143605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103409 : Forces 14 118 13 [1,3,0,9,0,6,0,10,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60070 : Forces 14 118 12 [1,3,0,9,0,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step103405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103406⟩, True.intro⟩, step103407⟩, True.intro⟩, step103408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103410 : Forces 14 118 13 [1,3,0,9,0,6,0,10,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step103411 : Forces 14 118 13 [1,3,12,9,0,6,0,10,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step103412 : Forces 14 118 13 [1,3,0,9,12,6,0,10,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step103413 : Forces 14 118 13 [1,3,0,9,0,6,12,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step103414 : Forces 14 118 13 [1,3,0,9,0,6,0,10,12,8,11,5,2] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step60071 : Forces 14 118 12 [1,3,0,9,0,6,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step103410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103411⟩, True.intro⟩, step103412⟩, True.intro⟩, step103413⟩, True.intro⟩, step103414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32194 : Forces 14 118 11 [1,3,0,9,0,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step60066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60067⟩, True.intro⟩, step60068⟩, True.intro⟩, step60069⟩, True.intro⟩, step60070⟩, True.intro⟩, step60071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60072 : Forces 14 118 12 [1,3,0,9,0,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step103415 : Forces 14 118 13 [1,3,11,9,0,6,0,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step103416 : Forces 14 118 13 [1,3,11,9,12,6,0,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103417 : Forces 14 118 13 [1,3,11,9,0,6,12,0,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step143607 : Forces 14 118 14 [1,3,11,9,0,6,0,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143608 : Forces 14 118 14 [1,3,11,9,13,6,0,12,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step182397 : Forces 14 118 17 [1,3,11,9,0,6,13,12,10,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step182398 : Forces 14 118 17 [1,3,11,9,16,6,13,12,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step182399 : Forces 14 118 17 [1,3,11,9,0,6,13,12,10,8,16,5,2] [] Required := by
  refine collision 1 4 10 13 23 ?_
  decide +kernel

theorem step176427 : Forces 14 118 16 [1,3,11,9,0,6,13,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step182397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166045 : Forces 14 118 15 [1,3,11,9,0,6,13,12,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176427
  decide +kernel

theorem step143609 : Forces 14 118 14 [1,3,11,9,0,6,13,12,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166045
  decide +kernel

theorem step143610 : Forces 14 118 14 [1,3,11,9,0,6,0,12,10,8,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step103418 : Forces 14 118 13 [1,3,11,9,0,6,0,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143608⟩, True.intro⟩, step143609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103419 : Forces 14 118 13 [1,3,11,9,0,6,0,0,10,8,12,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step60073 : Forces 14 118 12 [1,3,11,9,0,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103416⟩, True.intro⟩, step103417⟩, step103418⟩, True.intro⟩, True.intro⟩, step103419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103420 : Forces 14 118 13 [1,3,0,9,11,6,0,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step103421 : Forces 14 118 13 [1,3,12,9,11,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step103422 : Forces 14 118 13 [1,3,0,9,11,6,12,0,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103423 : Forces 14 118 13 [1,3,0,9,11,6,0,12,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step103424 : Forces 14 118 13 [1,3,0,9,11,6,0,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60074 : Forces 14 118 12 [1,3,0,9,11,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103422⟩, step103423⟩, True.intro⟩, True.intro⟩, step103424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103425 : Forces 14 118 13 [1,3,0,9,0,6,11,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step143611 : Forces 14 118 14 [1,3,12,9,0,6,11,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step143612 : Forces 14 118 14 [1,3,12,9,13,6,11,0,10,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step143613 : Forces 14 118 14 [1,3,12,9,0,6,11,13,10,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step143614 : Forces 14 118 14 [1,3,12,9,0,6,11,0,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103426 : Forces 14 118 13 [1,3,12,9,0,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143612⟩, True.intro⟩, True.intro⟩, step143613⟩, True.intro⟩, True.intro⟩, step143614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103427 : Forces 14 118 13 [1,3,0,9,12,6,11,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step143615 : Forces 14 118 14 [1,3,0,9,0,6,11,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143616 : Forces 14 118 14 [1,3,13,9,0,6,11,12,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step143617 : Forces 14 118 14 [1,3,0,9,13,6,11,12,10,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step143618 : Forces 14 118 14 [1,3,0,9,0,6,11,12,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step103428 : Forces 14 118 13 [1,3,0,9,0,6,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step143615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143616⟩, True.intro⟩, step143617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103429 : Forces 14 118 13 [1,3,0,9,0,6,11,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60075 : Forces 14 118 12 [1,3,0,9,0,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103426⟩, True.intro⟩, step103427⟩, True.intro⟩, True.intro⟩, step103428⟩, True.intro⟩, True.intro⟩, step103429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103430 : Forces 14 118 13 [1,3,0,9,0,6,0,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step103431 : Forces 14 118 13 [1,3,12,9,0,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step103432 : Forces 14 118 13 [1,3,0,9,12,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step103433 : Forces 14 118 13 [1,3,0,9,0,6,12,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103434 : Forces 14 118 13 [1,3,0,9,0,6,0,11,10,8,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step60076 : Forces 14 118 12 [1,3,0,9,0,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step103430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103431⟩, True.intro⟩, step103432⟩, True.intro⟩, step103433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60077 : Forces 14 118 12 [1,3,0,9,0,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32195 : Forces 14 118 11 [1,3,0,9,0,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step60072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60073⟩, True.intro⟩, step60074⟩, True.intro⟩, step60075⟩, step60076⟩, True.intro⟩, True.intro⟩, step60077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32196 : Forces 14 118 11 [1,3,0,9,0,6,0,0,0,8,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17410 : Forces 14 118 10 [1,3,0,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32191⟩, True.intro⟩, step32192⟩, True.intro⟩, step32193⟩, step32194⟩, step32195⟩, True.intro⟩, step32196⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
