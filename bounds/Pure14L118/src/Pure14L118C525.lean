import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33044 : Forces 14 118 11 [1,3,0,0,0,9,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step33045 : Forces 14 118 11 [1,3,10,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step63024 : Forces 14 118 12 [1,3,0,10,0,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step63025 : Forces 14 118 12 [1,3,11,10,0,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109448 : Forces 14 118 13 [1,3,0,10,11,9,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step109449 : Forces 14 118 13 [1,3,12,10,11,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109450 : Forces 14 118 13 [1,3,0,10,11,9,12,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step167243 : Forces 14 118 15 [1,3,0,10,11,9,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167244 : Forces 14 118 15 [1,3,14,10,11,9,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182924 : Forces 14 118 17 [1,3,0,10,11,9,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182925 : Forces 14 118 17 [1,3,16,10,11,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step182926 : Forces 14 118 17 [1,3,0,10,11,9,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 8 12 35 ?_
  decide +kernel

theorem step177144 : Forces 14 118 16 [1,3,0,10,11,9,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167245 : Forces 14 118 15 [1,3,0,10,11,9,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177144
  decide +kernel

theorem step167246 : Forces 14 118 15 [1,3,0,10,11,9,0,12,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step148477 : Forces 14 118 14 [1,3,0,10,11,9,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167245⟩, True.intro⟩, True.intro⟩, step167246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109451 : Forces 14 118 13 [1,3,0,10,11,9,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148477
  decide +kernel

theorem step109452 : Forces 14 118 13 [1,3,0,10,11,9,0,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step63026 : Forces 14 118 12 [1,3,0,10,11,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109450⟩, step109451⟩, True.intro⟩, step109452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109453 : Forces 14 118 13 [1,3,0,10,0,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109454 : Forces 14 118 13 [1,3,12,10,0,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167247 : Forces 14 118 15 [1,3,0,10,12,9,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step182927 : Forces 14 118 17 [1,3,14,10,12,9,11,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step182928 : Forces 14 118 17 [1,3,14,10,12,9,11,16,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step182929 : Forces 14 118 17 [1,3,14,10,12,9,11,0,6,16,8,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177145 : Forces 14 118 16 [1,3,14,10,12,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182928⟩, True.intro⟩, step182929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167248 : Forces 14 118 15 [1,3,14,10,12,9,11,0,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177145
  decide +kernel

theorem step167249 : Forces 14 118 15 [1,3,0,10,12,9,11,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step167250 : Forces 14 118 15 [1,3,0,10,12,9,11,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148478 : Forces 14 118 14 [1,3,0,10,12,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167249⟩, True.intro⟩, step167250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109455 : Forces 14 118 13 [1,3,0,10,12,9,11,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148478
  decide +kernel

theorem step167251 : Forces 14 118 15 [1,3,0,10,0,9,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167252 : Forces 14 118 15 [1,3,14,10,0,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step167253 : Forces 14 118 15 [1,3,0,10,14,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step167254 : Forces 14 118 15 [1,3,0,10,0,9,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148479 : Forces 14 118 14 [1,3,0,10,0,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167252⟩, True.intro⟩, step167253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109456 : Forces 14 118 13 [1,3,0,10,0,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148479
  decide +kernel

theorem step109457 : Forces 14 118 13 [1,3,0,10,0,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step63027 : Forces 14 118 12 [1,3,0,10,0,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109454⟩, True.intro⟩, step109455⟩, True.intro⟩, True.intro⟩, step109456⟩, True.intro⟩, step109457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109458 : Forces 14 118 13 [1,3,0,10,0,9,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109459 : Forces 14 118 13 [1,3,12,10,0,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167255 : Forces 14 118 15 [1,3,0,10,12,9,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167256 : Forces 14 118 15 [1,3,14,10,12,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167257 : Forces 14 118 15 [1,3,0,10,12,9,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167258 : Forces 14 118 15 [1,3,0,10,12,9,0,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148480 : Forces 14 118 14 [1,3,0,10,12,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167257⟩, True.intro⟩, True.intro⟩, step167258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109460 : Forces 14 118 13 [1,3,0,10,12,9,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148480
  decide +kernel

theorem step167259 : Forces 14 118 15 [1,3,0,10,0,9,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167260 : Forces 14 118 15 [1,3,14,10,0,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167261 : Forces 14 118 15 [1,3,0,10,14,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step167262 : Forces 14 118 15 [1,3,0,10,0,9,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148481 : Forces 14 118 14 [1,3,0,10,0,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167260⟩, True.intro⟩, step167261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109461 : Forces 14 118 13 [1,3,0,10,0,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148481
  decide +kernel

theorem step109462 : Forces 14 118 13 [1,3,0,10,0,9,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63028 : Forces 14 118 12 [1,3,0,10,0,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109459⟩, True.intro⟩, step109460⟩, True.intro⟩, step109461⟩, True.intro⟩, True.intro⟩, step109462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63029 : Forces 14 118 12 [1,3,0,10,0,9,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33046 : Forces 14 118 11 [1,3,0,10,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63025⟩, True.intro⟩, step63026⟩, True.intro⟩, step63027⟩, step63028⟩, True.intro⟩, step63029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63030 : Forces 14 118 12 [1,3,0,0,10,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step63031 : Forces 14 118 12 [1,3,11,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109463 : Forces 14 118 13 [1,3,0,11,10,9,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step109464 : Forces 14 118 13 [1,3,12,11,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109465 : Forces 14 118 13 [1,3,0,11,10,9,12,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step167263 : Forces 14 118 15 [1,3,0,11,10,9,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167264 : Forces 14 118 15 [1,3,14,11,10,9,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182930 : Forces 14 118 17 [1,3,0,11,10,9,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182931 : Forces 14 118 17 [1,3,16,11,10,9,14,12,6,0,8,5,2] [] Required := by
  refine collision 0 5 5 9 41 ?_
  decide +kernel

theorem step182932 : Forces 14 118 17 [1,3,0,11,10,9,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 8 12 35 ?_
  decide +kernel

theorem step177146 : Forces 14 118 16 [1,3,0,11,10,9,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167265 : Forces 14 118 15 [1,3,0,11,10,9,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177146
  decide +kernel

theorem step167266 : Forces 14 118 15 [1,3,0,11,10,9,0,12,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step148482 : Forces 14 118 14 [1,3,0,11,10,9,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167265⟩, True.intro⟩, True.intro⟩, step167266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109466 : Forces 14 118 13 [1,3,0,11,10,9,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148482
  decide +kernel

theorem step109467 : Forces 14 118 13 [1,3,0,11,10,9,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step63032 : Forces 14 118 12 [1,3,0,11,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109465⟩, step109466⟩, True.intro⟩, step109467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109468 : Forces 14 118 13 [1,3,0,0,10,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109469 : Forces 14 118 13 [1,3,12,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167267 : Forces 14 118 15 [1,3,0,12,10,9,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167268 : Forces 14 118 15 [1,3,14,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step167269 : Forces 14 118 15 [1,3,0,12,10,9,11,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step167270 : Forces 14 118 15 [1,3,0,12,10,9,11,0,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148483 : Forces 14 118 14 [1,3,0,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167269⟩, True.intro⟩, step167270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109470 : Forces 14 118 13 [1,3,0,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148483
  decide +kernel

theorem step167271 : Forces 14 118 15 [1,3,0,0,10,9,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167272 : Forces 14 118 15 [1,3,14,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182933 : Forces 14 118 17 [1,3,0,14,10,9,11,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182934 : Forces 14 118 17 [1,3,16,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step182935 : Forces 14 118 17 [1,3,0,14,10,9,11,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step177147 : Forces 14 118 16 [1,3,0,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167273 : Forces 14 118 15 [1,3,0,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177147
  decide +kernel

theorem step167274 : Forces 14 118 15 [1,3,0,0,10,9,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148484 : Forces 14 118 14 [1,3,0,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167272⟩, step167273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109471 : Forces 14 118 13 [1,3,0,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148484
  decide +kernel

theorem step109472 : Forces 14 118 13 [1,3,0,0,10,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step63033 : Forces 14 118 12 [1,3,0,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109469⟩, step109470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109471⟩, True.intro⟩, step109472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109473 : Forces 14 118 13 [1,3,0,0,10,9,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109474 : Forces 14 118 13 [1,3,12,0,10,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167275 : Forces 14 118 15 [1,3,0,12,10,9,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167276 : Forces 14 118 15 [1,3,14,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167277 : Forces 14 118 15 [1,3,0,12,10,9,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167278 : Forces 14 118 15 [1,3,0,12,10,9,0,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step148485 : Forces 14 118 14 [1,3,0,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167277⟩, True.intro⟩, True.intro⟩, step167278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109475 : Forces 14 118 13 [1,3,0,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148485
  decide +kernel

theorem step167279 : Forces 14 118 15 [1,3,0,0,10,9,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167280 : Forces 14 118 15 [1,3,14,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182936 : Forces 14 118 17 [1,3,0,14,10,9,12,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182937 : Forces 14 118 17 [1,3,16,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step182938 : Forces 14 118 17 [1,3,0,14,10,9,12,11,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177148 : Forces 14 118 16 [1,3,0,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167281 : Forces 14 118 15 [1,3,0,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177148
  decide +kernel

theorem step167282 : Forces 14 118 15 [1,3,0,0,10,9,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148486 : Forces 14 118 14 [1,3,0,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167280⟩, step167281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109476 : Forces 14 118 13 [1,3,0,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148486
  decide +kernel

theorem step109477 : Forces 14 118 13 [1,3,0,0,10,9,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step63034 : Forces 14 118 12 [1,3,0,0,10,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109474⟩, step109475⟩, True.intro⟩, True.intro⟩, step109476⟩, True.intro⟩, True.intro⟩, step109477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63035 : Forces 14 118 12 [1,3,0,0,10,9,0,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step33047 : Forces 14 118 11 [1,3,0,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63031⟩, step63032⟩, True.intro⟩, True.intro⟩, step63033⟩, step63034⟩, True.intro⟩, step63035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63036 : Forces 14 118 12 [1,3,0,0,0,9,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step63037 : Forces 14 118 12 [1,3,11,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109478 : Forces 14 118 13 [1,3,0,11,0,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109479 : Forces 14 118 13 [1,3,12,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167283 : Forces 14 118 15 [1,3,0,11,12,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step182939 : Forces 14 118 17 [1,3,14,11,12,9,10,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step182940 : Forces 14 118 17 [1,3,14,11,12,9,10,16,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step182941 : Forces 14 118 17 [1,3,14,11,12,9,10,0,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177149 : Forces 14 118 16 [1,3,14,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182940⟩, True.intro⟩, step182941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167284 : Forces 14 118 15 [1,3,14,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177149
  decide +kernel

theorem step182942 : Forces 14 118 17 [1,3,0,11,12,9,10,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182943 : Forces 14 118 17 [1,3,16,11,12,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182944 : Forces 14 118 17 [1,3,0,11,12,9,10,14,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177150 : Forces 14 118 16 [1,3,0,11,12,9,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167285 : Forces 14 118 15 [1,3,0,11,12,9,10,14,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177150
  decide +kernel

theorem step167286 : Forces 14 118 15 [1,3,0,11,12,9,10,0,6,14,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step148487 : Forces 14 118 14 [1,3,0,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167285⟩, True.intro⟩, step167286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109480 : Forces 14 118 13 [1,3,0,11,12,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148487
  decide +kernel

theorem step167287 : Forces 14 118 15 [1,3,0,11,0,9,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167288 : Forces 14 118 15 [1,3,14,11,0,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182945 : Forces 14 118 17 [1,3,0,11,14,9,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182946 : Forces 14 118 17 [1,3,16,11,14,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step182947 : Forces 14 118 17 [1,3,0,11,14,9,10,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step177151 : Forces 14 118 16 [1,3,0,11,14,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167289 : Forces 14 118 15 [1,3,0,11,14,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177151
  decide +kernel

theorem step167290 : Forces 14 118 15 [1,3,0,11,0,9,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148488 : Forces 14 118 14 [1,3,0,11,0,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167288⟩, True.intro⟩, step167289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109481 : Forces 14 118 13 [1,3,0,11,0,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148488
  decide +kernel

theorem step109482 : Forces 14 118 13 [1,3,0,11,0,9,10,0,6,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step63038 : Forces 14 118 12 [1,3,0,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109479⟩, True.intro⟩, step109480⟩, True.intro⟩, True.intro⟩, step109481⟩, True.intro⟩, step109482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109483 : Forces 14 118 13 [1,3,0,0,11,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109484 : Forces 14 118 13 [1,3,12,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167291 : Forces 14 118 15 [1,3,0,12,11,9,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167292 : Forces 14 118 15 [1,3,14,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step167293 : Forces 14 118 15 [1,3,0,12,11,9,10,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step167294 : Forces 14 118 15 [1,3,0,12,11,9,10,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step148489 : Forces 14 118 14 [1,3,0,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167293⟩, True.intro⟩, step167294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109485 : Forces 14 118 13 [1,3,0,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148489
  decide +kernel

theorem step167295 : Forces 14 118 15 [1,3,0,0,11,9,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167296 : Forces 14 118 15 [1,3,14,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182948 : Forces 14 118 17 [1,3,0,14,11,9,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182949 : Forces 14 118 17 [1,3,16,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step182950 : Forces 14 118 17 [1,3,0,14,11,9,10,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step177152 : Forces 14 118 16 [1,3,0,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167297 : Forces 14 118 15 [1,3,0,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177152
  decide +kernel

theorem step167298 : Forces 14 118 15 [1,3,0,0,11,9,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148490 : Forces 14 118 14 [1,3,0,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167296⟩, step167297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109486 : Forces 14 118 13 [1,3,0,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148490
  decide +kernel

theorem step109487 : Forces 14 118 13 [1,3,0,0,11,9,10,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step63039 : Forces 14 118 12 [1,3,0,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109484⟩, step109485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109486⟩, True.intro⟩, step109487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109488 : Forces 14 118 13 [1,3,0,0,0,9,10,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step109489 : Forces 14 118 13 [1,3,12,0,0,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167299 : Forces 14 118 15 [1,3,0,12,0,9,10,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167300 : Forces 14 118 15 [1,3,14,12,0,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182951 : Forces 14 118 17 [1,3,0,12,14,9,10,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182952 : Forces 14 118 17 [1,3,16,12,14,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step182953 : Forces 14 118 17 [1,3,0,12,14,9,10,11,6,16,8,5,2] [] Required := by
  refine collision 3 6 8 12 35 ?_
  decide +kernel

theorem step177153 : Forces 14 118 16 [1,3,0,12,14,9,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167301 : Forces 14 118 15 [1,3,0,12,14,9,10,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177153
  decide +kernel

theorem step167302 : Forces 14 118 15 [1,3,0,12,0,9,10,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step148491 : Forces 14 118 14 [1,3,0,12,0,9,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167300⟩, True.intro⟩, step167301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109490 : Forces 14 118 13 [1,3,0,12,0,9,10,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148491
  decide +kernel

theorem step109491 : Forces 14 118 13 [1,3,0,0,12,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109492 : Forces 14 118 13 [1,3,0,0,0,9,10,11,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step63040 : Forces 14 118 12 [1,3,0,0,0,9,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109489⟩, step109490⟩, step109491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63041 : Forces 14 118 12 [1,3,0,0,0,9,10,0,6,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33048 : Forces 14 118 11 [1,3,0,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63037⟩, step63038⟩, step63039⟩, True.intro⟩, True.intro⟩, step63040⟩, True.intro⟩, step63041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63042 : Forces 14 118 12 [1,3,0,0,0,9,0,10,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step63043 : Forces 14 118 12 [1,3,11,0,0,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109493 : Forces 14 118 13 [1,3,0,11,0,9,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step109494 : Forces 14 118 13 [1,3,12,11,0,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167303 : Forces 14 118 15 [1,3,0,11,12,9,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167304 : Forces 14 118 15 [1,3,14,11,12,9,0,10,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step167305 : Forces 14 118 15 [1,3,0,11,12,9,14,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step167306 : Forces 14 118 15 [1,3,0,11,12,9,0,10,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step148492 : Forces 14 118 14 [1,3,0,11,12,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167305⟩, True.intro⟩, True.intro⟩, step167306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109495 : Forces 14 118 13 [1,3,0,11,12,9,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148492
  decide +kernel

theorem step167307 : Forces 14 118 15 [1,3,0,11,0,9,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167308 : Forces 14 118 15 [1,3,14,11,0,9,12,10,6,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step185643 : Forces 14 118 18 [1,3,0,11,14,9,12,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185644 : Forces 14 118 18 [1,3,17,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step185645 : Forces 14 118 18 [1,3,0,11,14,9,12,10,6,17,8,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step182954 : Forces 14 118 17 [1,3,0,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177154 : Forces 14 118 16 [1,3,0,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182954
  decide +kernel

theorem step167309 : Forces 14 118 15 [1,3,0,11,14,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177154
  decide +kernel

theorem step167310 : Forces 14 118 15 [1,3,0,11,0,9,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148493 : Forces 14 118 14 [1,3,0,11,0,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167308⟩, True.intro⟩, step167309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109496 : Forces 14 118 13 [1,3,0,11,0,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148493
  decide +kernel

theorem step109497 : Forces 14 118 13 [1,3,0,11,0,9,0,10,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step63044 : Forces 14 118 12 [1,3,0,11,0,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109494⟩, True.intro⟩, step109495⟩, True.intro⟩, step109496⟩, True.intro⟩, True.intro⟩, step109497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109498 : Forces 14 118 13 [1,3,0,0,11,9,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109499 : Forces 14 118 13 [1,3,12,0,11,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167311 : Forces 14 118 15 [1,3,0,12,11,9,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167312 : Forces 14 118 15 [1,3,14,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step167313 : Forces 14 118 15 [1,3,0,12,11,9,14,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step167314 : Forces 14 118 15 [1,3,0,12,11,9,0,10,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step148494 : Forces 14 118 14 [1,3,0,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167313⟩, True.intro⟩, True.intro⟩, step167314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109500 : Forces 14 118 13 [1,3,0,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148494
  decide +kernel

theorem step167315 : Forces 14 118 15 [1,3,0,0,11,9,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167316 : Forces 14 118 15 [1,3,14,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine priced 5 [(2,p 0xb5282108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step185646 : Forces 14 118 18 [1,3,0,14,11,9,12,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185647 : Forces 14 118 18 [1,3,17,14,11,9,12,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 31 ?_
  decide +kernel

theorem step185648 : Forces 14 118 18 [1,3,0,14,11,9,12,10,6,17,8,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step182955 : Forces 14 118 17 [1,3,0,14,11,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177155 : Forces 14 118 16 [1,3,0,14,11,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182955
  decide +kernel

theorem step167317 : Forces 14 118 15 [1,3,0,14,11,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177155
  decide +kernel

theorem step167318 : Forces 14 118 15 [1,3,0,0,11,9,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148495 : Forces 14 118 14 [1,3,0,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167316⟩, step167317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109501 : Forces 14 118 13 [1,3,0,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148495
  decide +kernel

theorem step109502 : Forces 14 118 13 [1,3,0,0,11,9,0,10,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step63045 : Forces 14 118 12 [1,3,0,0,11,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109499⟩, step109500⟩, True.intro⟩, True.intro⟩, step109501⟩, True.intro⟩, True.intro⟩, step109502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109503 : Forces 14 118 13 [1,3,0,0,0,9,11,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step109504 : Forces 14 118 13 [1,3,12,0,0,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167319 : Forces 14 118 15 [1,3,0,12,0,9,11,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167320 : Forces 14 118 15 [1,3,14,12,0,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step185649 : Forces 14 118 18 [1,3,0,12,14,9,11,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185650 : Forces 14 118 18 [1,3,17,12,14,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step185651 : Forces 14 118 18 [1,3,0,12,14,9,11,10,6,17,8,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step182956 : Forces 14 118 17 [1,3,0,12,14,9,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177156 : Forces 14 118 16 [1,3,0,12,14,9,11,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182956
  decide +kernel

theorem step167321 : Forces 14 118 15 [1,3,0,12,14,9,11,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177156
  decide +kernel

theorem step167322 : Forces 14 118 15 [1,3,0,12,0,9,11,10,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step148496 : Forces 14 118 14 [1,3,0,12,0,9,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167320⟩, True.intro⟩, step167321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109505 : Forces 14 118 13 [1,3,0,12,0,9,11,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148496
  decide +kernel

theorem step109506 : Forces 14 118 13 [1,3,0,0,12,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109507 : Forces 14 118 13 [1,3,0,0,0,9,11,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step63046 : Forces 14 118 12 [1,3,0,0,0,9,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109504⟩, step109505⟩, step109506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63047 : Forces 14 118 12 [1,3,0,0,0,9,0,10,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step33049 : Forces 14 118 11 [1,3,0,0,0,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63043⟩, step63044⟩, step63045⟩, True.intro⟩, step63046⟩, True.intro⟩, True.intro⟩, step63047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33050 : Forces 14 118 11 [1,3,0,0,0,9,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step17588 : Forces 14 118 10 [1,3,0,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step33044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33045⟩, step33046⟩, step33047⟩, True.intro⟩, step33048⟩, step33049⟩, True.intro⟩, step33050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
