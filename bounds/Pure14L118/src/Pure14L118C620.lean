import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3891 : Forces 14 118 8 [1,0,0,0,0,3,0,0,0,5,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d754939889e6962882),(2,p 0x366ad45554c839879a4922082),(2,p 0x6ad64d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18484 : Forces 14 118 10 [1,7,0,0,0,3,0,0,0,5,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34830 : Forces 14 118 11 [1,7,9,0,0,3,0,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step34831 : Forces 14 118 11 [1,7,9,10,0,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(392,p 0x6cd5a8daea9473111ca40c51862883142),(196,p 0xd9ab51755320e61e3148),(588,p 0xd9ab51555320e61e3148),(197,p 0xd9ab51555120e61e3148)] ?_
  decide +kernel

theorem step66346 : Forces 14 118 12 [1,7,9,0,10,3,0,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step66347 : Forces 14 118 12 [1,7,9,11,10,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step112965 : Forces 14 118 13 [1,7,9,0,10,3,11,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step112966 : Forces 14 118 13 [1,7,9,12,10,3,11,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step112967 : Forces 14 118 13 [1,7,9,0,10,3,11,12,0,5,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x1b356a366a50292714930a49488e41862083102),(232,p 0x1b356a365a50292714930949478e41862083102),(814,p 0xd9ab51529281a2106)] ?_
  decide +kernel

theorem step112968 : Forces 14 118 13 [1,7,9,0,10,3,11,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112969 : Forces 14 118 13 [1,7,9,0,10,3,11,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66348 : Forces 14 118 12 [1,7,9,0,10,3,11,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112967⟩, step112968⟩, True.intro⟩, step112969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112970 : Forces 14 118 13 [1,7,9,0,10,3,0,11,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112971 : Forces 14 118 13 [1,7,9,12,10,3,0,11,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112972 : Forces 14 118 13 [1,7,9,0,10,3,12,11,0,5,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x1b356a366a50292714930a49488e41862083102),(232,p 0x1b356a365a50292714930949478e41862083102),(814,p 0xd9ab51529281a2106)] ?_
  decide +kernel

theorem step112973 : Forces 14 118 13 [1,7,9,0,10,3,0,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112974 : Forces 14 118 13 [1,7,9,0,10,3,0,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66349 : Forces 14 118 12 [1,7,9,0,10,3,0,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112971⟩, True.intro⟩, True.intro⟩, step112972⟩, True.intro⟩, step112973⟩, True.intro⟩, step112974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66350 : Forces 14 118 12 [1,7,9,0,10,3,0,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step66351 : Forces 14 118 12 [1,7,9,0,10,3,0,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34832 : Forces 14 118 11 [1,7,9,0,10,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step66346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66347⟩, True.intro⟩, True.intro⟩, step66348⟩, step66349⟩, step66350⟩, True.intro⟩, step66351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66352 : Forces 14 118 12 [1,7,9,0,0,3,10,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step66353 : Forces 14 118 12 [1,7,9,11,0,3,10,0,0,5,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(577,p 0x6cd5a8aaa4a0e21061e3148),(64,p 0x6cd5a8aa6420e21061e3148),(513,p 0x4a52)] ?_
  decide +kernel

theorem step112975 : Forces 14 118 13 [1,7,9,0,11,3,10,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step112976 : Forces 14 118 13 [1,7,9,12,11,3,10,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step177658 : Forces 14 118 16 [1,7,9,0,11,3,10,12,0,5,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177659 : Forces 14 118 16 [1,7,9,15,11,3,10,12,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step186577 : Forces 14 118 19 [1,7,9,0,11,3,10,12,15,5,0,4,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186578 : Forces 14 118 19 [1,7,9,18,11,3,10,12,15,5,0,4,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step186579 : Forces 14 118 19 [1,7,9,0,11,3,10,12,15,5,18,4,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step185703 : Forces 14 118 18 [1,7,9,0,11,3,10,12,15,5,0,4,2] [] Required := by
  refine splitGap ?_ step186577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183257 : Forces 14 118 17 [1,7,9,0,11,3,10,12,15,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step185703
  decide +kernel

theorem step177660 : Forces 14 118 16 [1,7,9,0,11,3,10,12,15,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step183257
  decide +kernel

theorem step177661 : Forces 14 118 16 [1,7,9,0,11,3,10,12,0,5,15,4,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step168119 : Forces 14 118 15 [1,7,9,0,11,3,10,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step177658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177660⟩, True.intro⟩, step177661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150353 : Forces 14 118 14 [1,7,9,0,11,3,10,12,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step168119
  decide +kernel

theorem step112977 : Forces 14 118 13 [1,7,9,0,11,3,10,12,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step150353
  decide +kernel

theorem step112978 : Forces 14 118 13 [1,7,9,0,11,3,10,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112979 : Forces 14 118 13 [1,7,9,0,11,3,10,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66354 : Forces 14 118 12 [1,7,9,0,11,3,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112977⟩, step112978⟩, True.intro⟩, step112979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112980 : Forces 14 118 13 [1,7,9,0,0,3,10,11,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step112981 : Forces 14 118 13 [1,7,9,12,0,3,10,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step168120 : Forces 14 118 15 [1,7,9,0,12,3,10,11,0,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step168121 : Forces 14 118 15 [1,7,9,14,12,3,10,11,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step168122 : Forces 14 118 15 [1,7,9,0,12,3,10,11,14,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step168123 : Forces 14 118 15 [1,7,9,0,12,3,10,11,0,5,14,4,2] [] Required := by
  refine collision 4 7 9 13 25 ?_
  decide +kernel

theorem step150354 : Forces 14 118 14 [1,7,9,0,12,3,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step168120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168122⟩, True.intro⟩, step168123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112982 : Forces 14 118 13 [1,7,9,0,12,3,10,11,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step150354
  decide +kernel

theorem step112983 : Forces 14 118 13 [1,7,9,0,0,3,10,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112984 : Forces 14 118 13 [1,7,9,0,0,3,10,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66355 : Forces 14 118 12 [1,7,9,0,0,3,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112981⟩, step112982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112983⟩, True.intro⟩, step112984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66356 : Forces 14 118 12 [1,7,9,0,0,3,10,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step66357 : Forces 14 118 12 [1,7,9,0,0,3,10,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34833 : Forces 14 118 11 [1,7,9,0,0,3,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step66352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66353⟩, step66354⟩, True.intro⟩, True.intro⟩, step66355⟩, step66356⟩, True.intro⟩, step66357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66358 : Forces 14 118 12 [1,7,9,0,0,3,0,10,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66359 : Forces 14 118 12 [1,7,9,11,0,3,0,10,0,5,0,4,2] [] Required := by
  refine priced 4999 [(185,p 0x366ad46cd4a0a9473111ca40c51862883142),(93,p 0xd9ab51529282649cc4462903146),(370,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step112985 : Forces 14 118 13 [1,7,9,0,11,3,0,10,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112986 : Forces 14 118 13 [1,7,9,12,11,3,0,10,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step150355 : Forces 14 118 14 [1,7,9,0,11,3,12,10,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150356 : Forces 14 118 14 [1,7,9,13,11,3,12,10,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step150357 : Forces 14 118 14 [1,7,9,0,11,3,12,10,13,5,0,4,2] [] Required := by
  refine priced 10003 [(755,p 0x1b356a1ab48d5a078c41862083102),(188,p 0x6cb5a82108),(189,p 0x5ad6)] ?_
  decide +kernel

theorem step150358 : Forces 14 118 14 [1,7,9,0,11,3,12,10,0,5,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112987 : Forces 14 118 13 [1,7,9,0,11,3,12,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150357⟩, True.intro⟩, step150358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112988 : Forces 14 118 13 [1,7,9,0,11,3,0,10,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112989 : Forces 14 118 13 [1,7,9,0,11,3,0,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66360 : Forces 14 118 12 [1,7,9,0,11,3,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112986⟩, True.intro⟩, True.intro⟩, step112987⟩, True.intro⟩, step112988⟩, True.intro⟩, step112989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112990 : Forces 14 118 13 [1,7,9,0,0,3,11,10,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step112991 : Forces 14 118 13 [1,7,9,12,0,3,11,10,0,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step150359 : Forces 14 118 14 [1,7,9,0,12,3,11,10,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step150360 : Forces 14 118 14 [1,7,9,13,12,3,11,10,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step150361 : Forces 14 118 14 [1,7,9,0,12,3,11,10,13,5,0,4,2] [] Required := by
  refine priced 10003 [(755,p 0x1b356a1ab48d5a078c41862083102),(188,p 0x6cb5a82108),(189,p 0x5ad6)] ?_
  decide +kernel

theorem step150362 : Forces 14 118 14 [1,7,9,0,12,3,11,10,0,5,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112992 : Forces 14 118 13 [1,7,9,0,12,3,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150361⟩, True.intro⟩, step150362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112993 : Forces 14 118 13 [1,7,9,0,0,3,11,10,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step112994 : Forces 14 118 13 [1,7,9,0,0,3,11,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step66361 : Forces 14 118 12 [1,7,9,0,0,3,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112991⟩, step112992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112993⟩, True.intro⟩, step112994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66362 : Forces 14 118 12 [1,7,9,0,0,3,0,10,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step66363 : Forces 14 118 12 [1,7,9,0,0,3,0,10,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34834 : Forces 14 118 11 [1,7,9,0,0,3,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step66358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66359⟩, step66360⟩, True.intro⟩, step66361⟩, True.intro⟩, step66362⟩, True.intro⟩, step66363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34835 : Forces 14 118 11 [1,7,9,0,0,3,0,0,10,5,0,4,2] [] Required := by
  refine priced 73 [(1,p 0x6cd5a86ad265528e62278c41862083102),(4,p 0x6cd5a86ad25d528e62278c41852082902),(1,p 0x6cd5a86ad255524e62268c41842082102),(1,p 0x6cd5a86ad255324e61e68a41842082102),(1,p 0x365ad444f1ce61a2108)] ?_
  decide +kernel

theorem step34836 : Forces 14 118 11 [1,7,9,0,0,3,0,0,0,5,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18485 : Forces 14 118 10 [1,7,9,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34831⟩, step34832⟩, True.intro⟩, step34833⟩, step34834⟩, step34835⟩, True.intro⟩, step34836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18486 : Forces 14 118 10 [1,7,0,9,0,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b5d528e622414834618830c2),(833,p 0xd9ab51755320e61e314824418820c2)] ?_
  decide +kernel

theorem step18487 : Forces 14 118 10 [1,7,0,0,9,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab51b5d528e612728f34618830c2),(90,p 0xd9ab51b5d524e610728f34618830c2),(182,p 0xd9ab51755120e60e728d24318818c2),(546,p 0xd9ab51555120e60e728d24318818c2)] ?_
  decide +kernel

theorem step34837 : Forces 14 118 11 [1,7,0,0,0,3,9,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step66364 : Forces 14 118 12 [1,7,10,0,0,3,9,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step66365 : Forces 14 118 12 [1,7,10,11,0,3,9,0,0,5,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(577,p 0x6cd5a8aaa4a0e21061e3148),(64,p 0x6cd5a8aa6420e21061e3148),(513,p 0x4a52)] ?_
  decide +kernel

theorem step66366 : Forces 14 118 12 [1,7,10,0,11,3,9,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290714830841478c41852082902),(513,p 0x6cd5a8aa6420e2106162106),(256,p 0x4210)] ?_
  decide +kernel

theorem step150363 : Forces 14 118 14 [1,7,10,0,0,3,9,11,0,5,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step150364 : Forces 14 118 14 [1,7,10,13,0,3,9,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step168124 : Forces 14 118 15 [1,7,10,0,13,3,9,11,0,5,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step168125 : Forces 14 118 15 [1,7,10,14,13,3,9,11,0,5,0,4,2] [] Required := by
  refine priced 10002 [(357,p 0x6cd5a8d96940a49c524c),(1072,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step168126 : Forces 14 118 15 [1,7,10,0,13,3,9,11,14,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step168127 : Forces 14 118 15 [1,7,10,0,13,3,9,11,0,5,14,4,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step150365 : Forces 14 118 14 [1,7,10,0,13,3,9,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step168124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168126⟩, True.intro⟩, step168127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150366 : Forces 14 118 14 [1,7,10,0,0,3,9,11,13,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150367 : Forces 14 118 14 [1,7,10,0,0,3,9,11,0,5,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step112995 : Forces 14 118 13 [1,7,10,0,0,3,9,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step150363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150364⟩, step150365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150366⟩, True.intro⟩, step150367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66367 : Forces 14 118 12 [1,7,10,0,0,3,9,11,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step112995
  decide +kernel

theorem step66368 : Forces 14 118 12 [1,7,10,0,0,3,9,0,11,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25062278c41842082102)] ?_
  decide +kernel

theorem step66369 : Forces 14 118 12 [1,7,10,0,0,3,9,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34838 : Forces 14 118 11 [1,7,10,0,0,3,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step66364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66365⟩, step66366⟩, True.intro⟩, True.intro⟩, step66367⟩, step66368⟩, True.intro⟩, step66369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34839 : Forces 14 118 11 [1,7,0,10,0,3,9,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(524,p 0x6cd5a8daa520e290622394834518828c2),(38,p 0x6cd5a8daa520e29062239482c418820c2),(225,p 0x6cd5a8baa4a0e21061e314824418820c2),(224,p 0x6cd5a8aaa4a0e21061e314824418820c2),(225,p 0x6cd5a8aaa420e21061e314824418820c2),(112,p 0x6cd5a8aaa420e21061e314824318818c2)] ?_
  decide +kernel

theorem step34840 : Forces 14 118 11 [1,7,0,0,10,3,9,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(617,p 0x6cd5a8dae520e290612828f34618830c2),(371,p 0x366ad4553210710830d24318818c2),(123,p 0x3662d4553210710830b1c318818c2),(124,p 0x365ad455121071083091c318818c2),(123,p 0x1b2d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step34841 : Forces 14 118 11 [1,7,0,0,0,3,9,10,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step34842 : Forces 14 118 11 [1,7,0,0,0,3,9,0,10,5,0,4,2] [] Required := by
  refine priced 10000 [(88,p 0x6cd5a86ad25ca41c520c44f34518828c2),(531,p 0x6cd5a86ad254a41c520c44f34518828c2),(89,p 0x6cd5a86ad254a41c520c44f2c418820c2),(354,p 0x6cd5a86ad254941c4a0c3cd24418820c2),(354,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step34843 : Forces 14 118 11 [1,7,0,0,0,3,9,0,0,5,10,4,2] [] Required := by
  refine priced 10001 [(550,p 0x1b54941c4a0c44f24418820c2),(240,p 0x1754941c420c3cd24418820c2),(413,p 0x1554941c420c3cd24418820c2),(172,p 0x154c841c420c3cd24418820c2),(68,p 0x1544841c420c3cd24418820c2),(172,p 0x1544841c420c3cd1c318818c2),(275,p 0x2a42103c91c318818c2)] ?_
  decide +kernel

theorem step18488 : Forces 14 118 10 [1,7,0,0,0,3,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34838⟩, step34839⟩, step34840⟩, True.intro⟩, True.intro⟩, step34841⟩, step34842⟩, True.intro⟩, step34843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34844 : Forces 14 118 11 [1,7,0,0,0,3,0,9,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step66370 : Forces 14 118 12 [1,7,10,0,0,3,0,9,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66371 : Forces 14 118 12 [1,7,10,11,0,3,0,9,0,5,0,4,2] [] Required := by
  refine priced 4999 [(185,p 0x366ad46cd4a0a9473111ca40c51862883142),(93,p 0xd9ab51529282649cc4462903146),(370,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step66372 : Forces 14 118 12 [1,7,10,0,11,3,0,9,0,5,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0a94730939488c41862083102),(1,p 0x366ad454a4a0890730839468841842082102),(2,p 0xd9ab51529282241cc1ce51a2106)] ?_
  decide +kernel

theorem step112996 : Forces 14 118 13 [1,7,10,0,0,3,11,9,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step112997 : Forces 14 118 13 [1,7,10,12,0,3,11,9,0,5,0,4,2] [] Required := by
  refine priced 10000 [(217,p 0x1b356a365a50292714931320a40e51862883142),(1305,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step112998 : Forces 14 118 13 [1,7,10,0,12,3,11,9,0,5,0,4,2] [] Required := by
  refine priced 9996 [(333,p 0x1b356a366a50292714930a49488e41862083102),(667,p 0x6cd5a8a94940949c68841842082102),(333,p 0xd9ab5152928162106)] ?_
  decide +kernel

theorem step112999 : Forces 14 118 13 [1,7,10,0,0,3,11,9,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step113000 : Forces 14 118 13 [1,7,10,0,0,3,11,9,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step66373 : Forces 14 118 12 [1,7,10,0,0,3,11,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step112996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112997⟩, step112998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112999⟩, True.intro⟩, step113000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66374 : Forces 14 118 12 [1,7,10,0,0,3,0,9,11,5,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x366ad435691ab41528e62278c41862083102),(1,p 0x1b356a1ab49528e62268c41842082102)] ?_
  decide +kernel

theorem step66375 : Forces 14 118 12 [1,7,10,0,0,3,0,9,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34845 : Forces 14 118 11 [1,7,10,0,0,3,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step66370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66371⟩, step66372⟩, True.intro⟩, step66373⟩, True.intro⟩, step66374⟩, True.intro⟩, step66375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34846 : Forces 14 118 11 [1,7,0,10,0,3,0,9,0,5,0,4,2] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d96941528e622394834618830c2),(256,p 0x6cd5a8b94941320e61e314824418820c2),(513,p 0x6cd5a8a94941320e61e314824418820c2),(128,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34847 : Forces 14 118 11 [1,7,0,0,10,3,0,9,0,5,0,4,2] [] Required := by
  refine priced 9997 [(298,p 0x6cd5a8d9a941528e61272913c618830c2),(178,p 0x6cd5a8d9a941528e612728f34618830c2),(119,p 0x6cd5a8a94941120e610728d2c418820c2),(595,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step34848 : Forces 14 118 11 [1,7,0,0,0,3,10,9,0,5,0,4,2] [] Required := by
  refine priced 10002 [(476,p 0x6cd5a8d94940a49c524c44f34418820c2),(953,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step34849 : Forces 14 118 11 [1,7,0,0,0,3,0,9,10,5,0,4,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34850 : Forces 14 118 11 [1,7,0,0,0,3,0,9,0,5,10,4,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18489 : Forces 14 118 10 [1,7,0,0,0,3,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34845⟩, step34846⟩, step34847⟩, True.intro⟩, step34848⟩, True.intro⟩, step34849⟩, True.intro⟩, step34850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18490 : Forces 14 118 10 [1,7,0,0,0,3,0,0,9,5,0,4,2] [] Required := by
  refine priced 10003 [(128,p 0xd9ab50d5a4daa51cc54f3c618830c2),(128,p 0xd9ab50d5a4baa51cc4cf3c618830c2),(129,p 0xd9ab50d5a4baa51cc4cf34618830c2),(128,p 0xd9ab50d5a4baa51cc44f34618830c2),(513,p 0xd9ab50d5a4aa649cc3cd24418820c2)] ?_
  decide +kernel

theorem step18491 : Forces 14 118 10 [1,7,0,0,0,3,0,0,0,5,9,4,2] [] Required := by
  refine priced 10001 [(308,p 0x36ba641cc3cd24418820c2),(77,p 0x36ba241cc3cd24418820c2),(307,p 0x2eaa241cc3cd24418820c2),(154,p 0x2e9a241cc3cd24418820c2),(846,p 0x2e9a241cc3cd24318818c2),(77,p 0x2e9a241cc34d24318818c2),(154,p 0x2a9a241cc34d24318818c2),(154,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step9311 : Forces 14 118 9 [1,7,0,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step18484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18485⟩, step18486⟩, step18487⟩, True.intro⟩, step18488⟩, step18489⟩, step18490⟩, True.intro⟩, step18491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3892 : Forces 14 118 8 [1,7,0,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9311
  decide +kernel

theorem step9312 : Forces 14 118 9 [1,0,7,0,0,3,0,0,0,5,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34851 : Forces 14 118 11 [1,8,7,0,0,3,0,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step34852 : Forces 14 118 11 [1,8,7,10,0,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(392,p 0x6cd5a8daea9473111ca40c51862883142),(196,p 0xd9ab51755320e61e3148),(588,p 0xd9ab51555320e61e3148),(197,p 0xd9ab51555120e61e3148)] ?_
  decide +kernel

theorem step34853 : Forces 14 118 11 [1,8,7,0,10,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8daea94730839478c41862083102),(1,p 0x1b356a2aaa241cc1ce5162106)] ?_
  decide +kernel

theorem step66376 : Forces 14 118 12 [1,8,7,0,0,3,10,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step66377 : Forces 14 118 12 [1,8,7,11,0,3,10,0,0,5,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(577,p 0x6cd5a8aaa4a0e21061e3148),(64,p 0x6cd5a8aa6420e21061e3148),(513,p 0x4a52)] ?_
  decide +kernel

theorem step66378 : Forces 14 118 12 [1,8,7,0,11,3,10,0,0,5,0,4,2] [] Required := by
  refine priced 9997 [(588,p 0x366ad46d7290714830941478e41862083102),(588,p 0x6cd5a8aa6420e2106162106),(589,p 0x2d6b264210)] ?_
  decide +kernel

theorem step113001 : Forces 14 118 13 [1,8,7,0,0,3,10,11,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step113002 : Forces 14 118 13 [1,8,7,12,0,3,10,11,0,5,0,4,2] [] Required := by
  refine priced 10000 [(217,p 0x1b356a365a50292714931320a40e51862883142),(1305,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step113003 : Forces 14 118 13 [1,8,7,0,12,3,10,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step113004 : Forces 14 118 13 [1,8,7,0,0,3,10,11,12,5,0,4,2] [] Required := by
  refine priced 9997 [(345,p 0x6cd5a86ad231682278c41862083102),(689,p 0x366ad435692268c41842082102)] ?_
  decide +kernel

theorem step113005 : Forces 14 118 13 [1,8,7,0,0,3,10,11,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step66379 : Forces 14 118 12 [1,8,7,0,0,3,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step113001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113002⟩, step113003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113004⟩, True.intro⟩, step113005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66380 : Forces 14 118 12 [1,8,7,0,0,3,10,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step66381 : Forces 14 118 12 [1,8,7,0,0,3,10,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34854 : Forces 14 118 11 [1,8,7,0,0,3,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step66376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66377⟩, step66378⟩, True.intro⟩, True.intro⟩, step66379⟩, step66380⟩, True.intro⟩, step66381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66382 : Forces 14 118 12 [1,8,7,0,0,3,0,10,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66383 : Forces 14 118 12 [1,8,7,11,0,3,0,10,0,5,0,4,2] [] Required := by
  refine priced 4999 [(185,p 0x366ad46cd4a0a9473111ca40c51862883142),(93,p 0xd9ab51529282649cc4462903146),(370,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step113006 : Forces 14 118 13 [1,8,7,0,11,3,0,10,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113007 : Forces 14 118 13 [1,8,7,12,11,3,0,10,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113008 : Forces 14 118 13 [1,8,7,0,11,3,12,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step113009 : Forces 14 118 13 [1,8,7,0,11,3,0,10,12,5,0,4,2] [] Required := by
  refine priced 10005 [(758,p 0x1b356a1ab48d5a0a94730939478c41862083102),(151,p 0x365ad43c73982108),(303,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step113010 : Forces 14 118 13 [1,8,7,0,11,3,0,10,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step66384 : Forces 14 118 12 [1,8,7,0,11,3,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step113006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113007⟩, True.intro⟩, True.intro⟩, step113008⟩, True.intro⟩, step113009⟩, True.intro⟩, step113010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113011 : Forces 14 118 13 [1,8,7,0,0,3,11,10,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step113012 : Forces 14 118 13 [1,8,7,12,0,3,11,10,0,5,0,4,2] [] Required := by
  refine priced 10000 [(217,p 0x1b356a365a50292714931320a40e51862883142),(1305,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step113013 : Forces 14 118 13 [1,8,7,0,12,3,11,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step113014 : Forces 14 118 13 [1,8,7,0,0,3,11,10,12,5,0,4,2] [] Required := by
  refine priced 9997 [(345,p 0x6cd5a86ad231682278c41862083102),(689,p 0x366ad435692268c41842082102)] ?_
  decide +kernel

theorem step113015 : Forces 14 118 13 [1,8,7,0,0,3,11,10,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step66385 : Forces 14 118 12 [1,8,7,0,0,3,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step113011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113012⟩, step113013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113014⟩, True.intro⟩, step113015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66386 : Forces 14 118 12 [1,8,7,0,0,3,0,10,11,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step66387 : Forces 14 118 12 [1,8,7,0,0,3,0,10,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34855 : Forces 14 118 11 [1,8,7,0,0,3,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step66382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66383⟩, step66384⟩, True.intro⟩, step66385⟩, True.intro⟩, step66386⟩, True.intro⟩, step66387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34856 : Forces 14 118 11 [1,8,7,0,0,3,0,0,10,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step34857 : Forces 14 118 11 [1,8,7,0,0,3,0,0,0,5,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step18492 : Forces 14 118 10 [1,8,7,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34852⟩, step34853⟩, True.intro⟩, step34854⟩, step34855⟩, step34856⟩, True.intro⟩, step34857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9313 : Forces 14 118 9 [1,8,7,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18492
  decide +kernel

theorem step9314 : Forces 14 118 9 [1,0,7,8,0,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step9315 : Forces 14 118 9 [1,0,7,0,8,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(371,p 0xd9ab51b6d528e612728f1c831a3082),(515,p 0xd9ab51755120e610728d1883122082),(228,p 0xd9ab51555120e60e728b10830e1882),(372,p 0x16b59544f1ce60e1882),(200,p 0x5ad64d11ce70e1882)] ?_
  decide +kernel

theorem step9316 : Forces 14 118 9 [1,0,7,0,0,3,8,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0xd9ab51b5ca41c520c44f1c831a3082),(334,p 0xd9ab51b54a41c520c44f1883122082),(166,p 0xd9ab51554941c420c3cd1083122082),(167,p 0xd9ab5154c841c420c3c91083122082),(333,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step9317 : Forces 14 118 9 [1,0,7,0,0,3,0,8,0,5,0,4,2] [] Required := by
  refine priced 10000 [(345,p 0xd9ab51b35282a51cc4d11c831a3082),(172,p 0xd9ab51b2d282a51cc44d1883122082),(517,p 0xd9ab51529282241cc3cd1083122082),(173,p 0xd9ab51529282241cc3c910830e1882)] ?_
  decide +kernel

theorem step9318 : Forces 14 118 9 [1,0,7,0,0,3,0,0,8,5,0,4,2] [] Required := by
  refine priced 9998 [(230,p 0xd9ab50d5a4daa51cc54f1c831a3082),(127,p 0xd9ab50d5a4baa51cc44f1c831a3082),(357,p 0xd9ab50d5a4aaa51cc3cd1883122082),(306,p 0xd9ab50d5a4aa641cc3cd1483122082),(102,p 0x89e39cc18a50e1882)] ?_
  decide +kernel

theorem step9319 : Forces 14 118 9 [1,0,7,0,0,3,0,0,0,5,8,4,2] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step3893 : Forces 14 118 8 [1,0,7,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step9312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9313⟩, True.intro⟩, step9314⟩, step9315⟩, True.intro⟩, step9316⟩, step9317⟩, step9318⟩, True.intro⟩, step9319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3894 : Forces 14 118 8 [1,0,0,7,0,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa49cc4472906962882),(1,p 0x1b356a2aaa641cc3c62904922082)] ?_
  decide +kernel

theorem step3895 : Forces 14 118 8 [1,0,0,0,7,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(428,p 0x1b356a36daa51cc24e52279a3082),(61,p 0x1b356a36baa51cc24e51e79a3082),(31,p 0x1b356a36aaa49cc20e51e69a3082),(245,p 0x1b356a32aa241cc1ce51a48e1882),(336,p 0x1b356a2a9a241cc1ce51a48e1882),(948,p 0x38a1082)] ?_
  decide +kernel

theorem step3896 : Forces 14 118 8 [1,0,0,0,0,3,7,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36a94838941889e6922082),(666,p 0x1b356a2aa92838841879a4922082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step3897 : Forces 14 118 8 [1,0,0,0,0,3,0,7,0,5,0,4,2] [] Required := by
  refine priced 10004 [(388,p 0x1b356a366a5054a3989a269a3082),(38,p 0x1b356a2a52504c839889a4922082),(543,p 0x1b356a2a52504c839879a4922082),(39,p 0x1b356a2a52504c839879a48e1882),(116,p 0x1b356a2a525044839879a48e1882),(155,p 0x1b356a2a525044839869648e1882),(620,p 0x38a1082)] ?_
  decide +kernel

theorem step3898 : Forces 14 118 8 [1,0,0,0,0,3,0,0,7,5,0,4,2] [] Required := by
  refine priced 10001 [(123,p 0x1b356a1ab49754a39889e6962882),(679,p 0x1b356a1ab49754939889e6962882),(124,p 0x1b356a1ab49754939889a4922082),(62,p 0x1b356a1ab4954c939879a4922082),(61,p 0x1ab59344739869238e1882)] ?_
  decide +kernel

theorem step3899 : Forces 14 118 8 [1,0,0,0,0,3,0,0,0,5,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6d754939889e6962882),(2,p 0x5554c839879a4922082),(2,p 0x4d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1775 : Forces 14 118 7 [1,0,0,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step3891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3892⟩, step3893⟩, step3894⟩, step3895⟩, True.intro⟩, step3896⟩, step3897⟩, step3898⟩, True.intro⟩, step3899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step886 : Forces 14 118 6 [1,0,0,0,0,3,0,0,0,5,0,4,2] [] Required := by
  refine advance 11 13 ?_ step1775
  decide +kernel

theorem step887 : Forces 14 118 6 [1,0,0,0,0,3,0,0,0,0,5,4,2] [] Required := by
  refine priced 10000 [(571,p 0x1b6d74c939889e6922082),(36,p 0x1b5d34c839879a6922082),(464,p 0x1b5d34c839879a4922082),(143,p 0x1b4d344839869a48e1882),(215,p 0x174d344739869238e1882),(71,p 0x154d344739869238e1882),(214,p 0x154d13c739869238a1082),(715,p 0x4c842059238a1082)] ?_
  decide +kernel

theorem step369 : Forces 14 118 5 [1,0,0,0,0,0,3,0,0,0,0,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b6db6d729072689e6962882),(2,p 0x1b6db55525072279a4922082),(2,p 0x1b6d54d321071e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1776 : Forces 14 118 7 [1,4,0,0,0,0,3,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6b94839344f34518828c2),(2,p 0xdb6daaa9283913cd24418820c2),(2,p 0xdb6aa6990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1777 : Forces 14 118 7 [1,4,6,0,0,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(323,p 0x6db6db54a41c9a278a41852082902),(322,p 0x6db6d954a41c9a268a41852082902),(323,p 0x6db6d74c941c89e58a41842082102),(322,p 0x6db5d54c941c79e58841842082102),(323,p 0x6d755344841c7962108),(322,p 0x6d755321081e294a),(323,p 0x6d755321081a294a)] ?_
  decide +kernel

end Pure14L118
