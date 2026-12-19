import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10735 : Forces 14 118 9 [1,0,4,0,0,7,0,0,0,6,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37415 : Forces 14 118 11 [1,8,4,0,0,7,0,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step37416 : Forces 14 118 11 [1,8,4,10,0,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 9998 [(391,p 0x6cd5a8daea9473111ca40c51862883142),(107,p 0x1b356a36aa641cc3c62902946),(748,p 0xd9ab51555320e61e3148),(106,p 0xd9ab5155511ce61e3148),(143,p 0xaa239ce)] ?_
  decide +kernel

theorem step37417 : Forces 14 118 11 [1,8,4,0,10,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 5001 [(303,p 0x6cd5a8daa990730839468c41852082902),(303,p 0x6cd5a8aaa890730739458a41842082102),(76,p 0xd9ab5154d11ce6122106),(1136,p 0x9a239ce)] ?_
  decide +kernel

theorem step70374 : Forces 14 118 12 [1,8,4,0,0,7,10,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step70375 : Forces 14 118 12 [1,8,4,11,0,7,10,0,0,6,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46d529071483111ca40c51852882942),(371,p 0xd9ab51554941c420c3c62902946),(370,p 0x6cd5a8aaa4a0e21061e3148),(370,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step70376 : Forces 14 118 12 [1,8,4,0,11,7,10,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a990838841858a41842082102),(3333,p 0x264210),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step70377 : Forces 14 118 12 [1,8,4,0,0,7,10,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a525025271e68a41842082102),(834,p 0x1b356a2a525025271e58841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step70378 : Forces 14 118 12 [1,8,4,0,0,7,10,0,11,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step70379 : Forces 14 118 12 [1,8,4,0,0,7,10,0,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step37418 : Forces 14 118 11 [1,8,4,0,0,7,10,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70375⟩, step70376⟩, True.intro⟩, True.intro⟩, step70377⟩, step70378⟩, True.intro⟩, step70379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70380 : Forces 14 118 12 [1,8,4,0,0,7,0,10,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70381 : Forces 14 118 12 [1,8,4,11,0,7,0,10,0,6,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step70382 : Forces 14 118 12 [1,8,4,0,11,7,0,10,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a0890730739458a41842082102),(1666,p 0x94a439ce),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step70383 : Forces 14 118 12 [1,8,4,0,0,7,11,10,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a525025271e68a41842082102),(834,p 0x1b356a2a525025271e58841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step169350 : Forces 14 118 15 [1,8,4,0,0,7,0,10,11,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169351 : Forces 14 118 15 [1,8,4,14,0,7,0,10,11,6,0,3,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step169352 : Forces 14 118 15 [1,8,4,0,14,7,0,10,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step169353 : Forces 14 118 15 [1,8,4,0,0,7,14,10,11,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step169354 : Forces 14 118 15 [1,8,4,0,0,7,0,10,11,6,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151995 : Forces 14 118 14 [1,8,4,0,0,7,0,10,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step169350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169351⟩, step169352⟩, True.intro⟩, step169353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116816 : Forces 14 118 13 [1,8,4,0,0,7,0,10,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151995
  decide +kernel

theorem step70384 : Forces 14 118 12 [1,8,4,0,0,7,0,10,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116816
  decide +kernel

theorem step70385 : Forces 14 118 12 [1,8,4,0,0,7,0,10,0,6,11,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e62678e41862083102),(31,p 0xd96941528e62678e41862083102),(427,p 0xd94941524e62268c41852082902),(183,p 0xc94941324e62268c41852082902),(183,p 0xa94941320e62258a41842082102),(122,p 0xa94941320e61e58a41842082102),(609,p 0x2a4a504473986922106),(61,p 0x12948739c294a)] ?_
  decide +kernel

theorem step37419 : Forces 14 118 11 [1,8,4,0,0,7,0,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70381⟩, step70382⟩, True.intro⟩, step70383⟩, True.intro⟩, step70384⟩, True.intro⟩, step70385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70386 : Forces 14 118 12 [1,8,4,0,0,7,0,0,10,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step70387 : Forces 14 118 12 [1,8,4,11,0,7,0,0,10,6,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad435692aa92730f18a40c51852882942),(834,p 0x1ab593447398314a),(833,p 0x44739c294a)] ?_
  decide +kernel

theorem step70388 : Forces 14 118 12 [1,8,4,0,11,7,0,0,10,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a990730739468c41852082902),(1,p 0x2d6b2239ce),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step169355 : Forces 14 118 15 [1,8,4,0,0,7,11,0,10,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step169356 : Forces 14 118 15 [1,8,4,14,0,7,11,0,10,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step169357 : Forces 14 118 15 [1,8,4,0,14,7,11,0,10,6,0,3,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab50d5a4a94838941868c41852082902),(1,p 0xd9ab50c5a4a92838841868a41842082102)] ?_
  decide +kernel

theorem step178422 : Forces 14 118 16 [1,8,4,0,0,7,11,14,10,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step178423 : Forces 14 118 16 [1,8,4,15,0,7,11,14,10,6,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab48f18a40c51852882942)] ?_
  decide +kernel

theorem step185829 : Forces 14 118 18 [1,8,4,0,15,7,11,14,10,6,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185830 : Forces 14 118 18 [1,8,4,17,15,7,11,14,10,6,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step185831 : Forces 14 118 18 [1,8,4,0,15,7,11,14,10,6,17,3,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step183725 : Forces 14 118 17 [1,8,4,0,15,7,11,14,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step185829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178424 : Forces 14 118 16 [1,8,4,0,15,7,11,14,10,6,0,3,2] [] Required := by
  refine advance 8 10 ?_ step183725
  decide +kernel

theorem step178425 : Forces 14 118 16 [1,8,4,0,0,7,11,14,10,6,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step169358 : Forces 14 118 15 [1,8,4,0,0,7,11,14,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step178422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178423⟩, step178424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169359 : Forces 14 118 15 [1,8,4,0,0,7,11,0,10,6,14,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e25062278c41852082902),(2,p 0x2a4a0e21061e68841842082102),(2,p 0x1321071a2108)] ?_
  decide +kernel

theorem step151996 : Forces 14 118 14 [1,8,4,0,0,7,11,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step169355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169356⟩, step169357⟩, True.intro⟩, True.intro⟩, step169358⟩, True.intro⟩, True.intro⟩, step169359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116817 : Forces 14 118 13 [1,8,4,0,0,7,11,0,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151996
  decide +kernel

theorem step70389 : Forces 14 118 12 [1,8,4,0,0,7,11,0,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116817
  decide +kernel

theorem step169360 : Forces 14 118 15 [1,8,4,0,0,7,0,11,10,6,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169361 : Forces 14 118 15 [1,8,4,14,0,7,0,11,10,6,0,3,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step169362 : Forces 14 118 15 [1,8,4,0,14,7,0,11,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step169363 : Forces 14 118 15 [1,8,4,0,0,7,14,11,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step169364 : Forces 14 118 15 [1,8,4,0,0,7,0,11,10,6,14,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step151997 : Forces 14 118 14 [1,8,4,0,0,7,0,11,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step169360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169361⟩, step169362⟩, True.intro⟩, step169363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116818 : Forces 14 118 13 [1,8,4,0,0,7,0,11,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151997
  decide +kernel

theorem step70390 : Forces 14 118 12 [1,8,4,0,0,7,0,11,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116818
  decide +kernel

theorem step70391 : Forces 14 118 12 [1,8,4,0,0,7,0,0,10,6,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step37420 : Forces 14 118 11 [1,8,4,0,0,7,0,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step70386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70387⟩, step70388⟩, True.intro⟩, step70389⟩, step70390⟩, True.intro⟩, True.intro⟩, step70391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37421 : Forces 14 118 11 [1,8,4,0,0,7,0,0,0,6,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20199 : Forces 14 118 10 [1,8,4,0,0,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37416⟩, step37417⟩, True.intro⟩, step37418⟩, step37419⟩, step37420⟩, True.intro⟩, step37421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10736 : Forces 14 118 9 [1,8,4,0,0,7,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20199
  decide +kernel

theorem step10737 : Forces 14 118 9 [1,0,4,8,0,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(23,p 0xd9ab51b5d524e622394818a31a3082),(538,p 0xd9ab51b5d524e622394818a3162882),(23,p 0xd9ab51b55320e61e314818a3162882),(583,p 0x6cd5a8aaa990730f18a4122082),(23,p 0x6cd5a8aaa890730f18a4122082),(91,p 0x6cd5a8aaa88e730d14a4122082),(275,p 0x9a239ce14a50e1882)] ?_
  decide +kernel

theorem step20200 : Forces 14 118 10 [1,0,4,0,8,7,0,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70392 : Forces 14 118 12 [1,9,4,0,8,7,0,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step70393 : Forces 14 118 12 [1,9,4,11,8,7,0,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step116819 : Forces 14 118 13 [1,9,4,0,8,7,11,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116820 : Forces 14 118 13 [1,9,4,12,8,7,11,0,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step116821 : Forces 14 118 13 [1,9,4,0,8,7,11,12,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x366ad454a4a068a41842082102),(556,p 0xd9ab5152528162906),(3889,p 0x4a52)] ?_
  decide +kernel

theorem step116822 : Forces 14 118 13 [1,9,4,0,8,7,11,0,12,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step116823 : Forces 14 118 13 [1,9,4,0,8,7,11,0,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step70394 : Forces 14 118 12 [1,9,4,0,8,7,11,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116821⟩, step116822⟩, True.intro⟩, step116823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116824 : Forces 14 118 13 [1,9,4,0,8,7,0,11,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116825 : Forces 14 118 13 [1,9,4,12,8,7,0,11,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116826 : Forces 14 118 13 [1,9,4,0,8,7,12,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1250,p 0x366ad454a4a068a41842082102),(417,p 0xd9ab5152528162106),(3750,p 0x4a52)] ?_
  decide +kernel

theorem step116827 : Forces 14 118 13 [1,9,4,0,8,7,0,11,12,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step116828 : Forces 14 118 13 [1,9,4,0,8,7,0,11,0,6,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step70395 : Forces 14 118 12 [1,9,4,0,8,7,0,11,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116825⟩, True.intro⟩, True.intro⟩, step116826⟩, True.intro⟩, step116827⟩, True.intro⟩, step116828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70396 : Forces 14 118 12 [1,9,4,0,8,7,0,0,11,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692a990730739468c41852082902),(1,p 0x2d6b2239ce),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step70397 : Forces 14 118 12 [1,9,4,0,8,7,0,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37422 : Forces 14 118 11 [1,9,4,0,8,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70393⟩, True.intro⟩, True.intro⟩, step70394⟩, step70395⟩, step70396⟩, True.intro⟩, step70397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20201 : Forces 14 118 10 [1,9,4,0,8,7,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37422
  decide +kernel

theorem step20202 : Forces 14 118 10 [1,0,4,9,8,7,0,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20203 : Forces 14 118 10 [1,0,4,0,8,7,9,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step37423 : Forces 14 118 11 [1,0,4,0,8,7,0,9,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37424 : Forces 14 118 11 [1,10,4,0,8,7,0,9,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37425 : Forces 14 118 11 [1,0,4,10,8,7,0,9,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37426 : Forces 14 118 11 [1,0,4,0,8,7,10,9,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492911c831a3082),(347,p 0xd9ab515292812938d1883122082),(764,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37427 : Forces 14 118 11 [1,0,4,0,8,7,0,9,10,6,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37428 : Forces 14 118 11 [1,0,4,0,8,7,0,9,0,6,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step20204 : Forces 14 118 10 [1,0,4,0,8,7,0,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37424⟩, True.intro⟩, step37425⟩, True.intro⟩, True.intro⟩, step37426⟩, True.intro⟩, step37427⟩, True.intro⟩, step37428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20205 : Forces 14 118 10 [1,0,4,0,8,7,0,0,9,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step20206 : Forces 14 118 10 [1,0,4,0,8,7,0,0,0,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step10738 : Forces 14 118 9 [1,0,4,0,8,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20201⟩, True.intro⟩, step20202⟩, True.intro⟩, True.intro⟩, step20203⟩, step20204⟩, step20205⟩, True.intro⟩, step20206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20207 : Forces 14 118 10 [1,0,4,0,0,7,8,0,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70398 : Forces 14 118 12 [1,9,4,0,0,7,8,0,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step70399 : Forces 14 118 12 [1,9,4,11,0,7,8,0,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step116829 : Forces 14 118 13 [1,9,4,0,11,7,8,0,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116830 : Forces 14 118 13 [1,9,4,12,11,7,8,0,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step183726 : Forces 14 118 17 [1,9,4,0,11,7,8,12,0,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step183727 : Forces 14 118 17 [1,9,4,16,11,7,8,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step185832 : Forces 14 118 18 [1,9,4,0,11,7,8,12,16,6,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185833 : Forces 14 118 18 [1,9,4,17,11,7,8,12,16,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step185834 : Forces 14 118 18 [1,9,4,0,11,7,8,12,16,6,17,3,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step183728 : Forces 14 118 17 [1,9,4,0,11,7,8,12,16,6,0,3,2] [] Required := by
  refine splitGap ?_ step185832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183729 : Forces 14 118 17 [1,9,4,0,11,7,8,12,0,6,16,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step178426 : Forces 14 118 16 [1,9,4,0,11,7,8,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step183726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183728⟩, True.intro⟩, step183729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169365 : Forces 14 118 15 [1,9,4,0,11,7,8,12,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step178426
  decide +kernel

theorem step151998 : Forces 14 118 14 [1,9,4,0,11,7,8,12,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169365
  decide +kernel

theorem step116831 : Forces 14 118 13 [1,9,4,0,11,7,8,12,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151998
  decide +kernel

theorem step116832 : Forces 14 118 13 [1,9,4,0,11,7,8,0,12,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step116833 : Forces 14 118 13 [1,9,4,0,11,7,8,0,0,6,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step70400 : Forces 14 118 12 [1,9,4,0,11,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116831⟩, step116832⟩, True.intro⟩, step116833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70401 : Forces 14 118 12 [1,9,4,0,0,7,8,11,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58a41842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step116834 : Forces 14 118 13 [1,9,4,0,0,7,8,0,11,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step116835 : Forces 14 118 13 [1,9,4,12,0,7,8,0,11,6,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290714830f1ca40c51852882942),(278,p 0x6cd5a86ad254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step183730 : Forces 14 118 17 [1,9,4,0,12,7,8,0,11,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183731 : Forces 14 118 17 [1,9,4,16,12,7,8,0,11,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step183732 : Forces 14 118 17 [1,9,4,0,12,7,8,16,11,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step183733 : Forces 14 118 17 [1,9,4,0,12,7,8,0,11,6,16,3,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step178427 : Forces 14 118 16 [1,9,4,0,12,7,8,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step183730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183732⟩, True.intro⟩, True.intro⟩, step183733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169366 : Forces 14 118 15 [1,9,4,0,12,7,8,0,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step178427
  decide +kernel

theorem step151999 : Forces 14 118 14 [1,9,4,0,12,7,8,0,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169366
  decide +kernel

theorem step116836 : Forces 14 118 13 [1,9,4,0,12,7,8,0,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151999
  decide +kernel

theorem step116837 : Forces 14 118 13 [1,9,4,0,0,7,8,12,11,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1e58841842082102),(1666,p 0x162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step116838 : Forces 14 118 13 [1,9,4,0,0,7,8,0,11,6,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step70402 : Forces 14 118 12 [1,9,4,0,0,7,8,0,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step116834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116835⟩, step116836⟩, True.intro⟩, True.intro⟩, step116837⟩, True.intro⟩, True.intro⟩, step116838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70403 : Forces 14 118 12 [1,9,4,0,0,7,8,0,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37429 : Forces 14 118 11 [1,9,4,0,0,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70399⟩, step70400⟩, True.intro⟩, True.intro⟩, step70401⟩, step70402⟩, True.intro⟩, step70403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20208 : Forces 14 118 10 [1,9,4,0,0,7,8,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37429
  decide +kernel

theorem step20209 : Forces 14 118 10 [1,0,4,9,0,7,8,0,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082)] ?_
  decide +kernel

theorem step37430 : Forces 14 118 11 [1,0,4,0,9,7,8,0,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f1883162882),(2,p 0x366ad4555250710830d1083122082),(2,p 0xd5ac9a6420e10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37431 : Forces 14 118 11 [1,10,4,0,9,7,8,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step37432 : Forces 14 118 11 [1,0,4,10,9,7,8,0,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c2105162882),(2,p 0x6cd5a8aaa4a0e2106122082),(2,p 0x6ad64d321070e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37433 : Forces 14 118 11 [1,0,4,0,9,7,8,10,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492911c831a3082),(347,p 0xd9ab515292812938d1883122082),(764,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37434 : Forces 14 118 11 [1,0,4,0,9,7,8,0,10,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step37435 : Forces 14 118 11 [1,0,4,0,9,7,8,0,0,6,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step20210 : Forces 14 118 10 [1,0,4,0,9,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37431⟩, True.intro⟩, step37432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37433⟩, step37434⟩, True.intro⟩, step37435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20211 : Forces 14 118 10 [1,0,4,0,0,7,8,9,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20212 : Forces 14 118 10 [1,0,4,0,0,7,8,0,9,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step20213 : Forces 14 118 10 [1,0,4,0,0,7,8,0,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step10739 : Forces 14 118 9 [1,0,4,0,0,7,8,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20208⟩, True.intro⟩, step20209⟩, step20210⟩, True.intro⟩, True.intro⟩, step20211⟩, step20212⟩, True.intro⟩, step20213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20214 : Forces 14 118 10 [1,0,4,0,0,7,0,8,0,6,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70404 : Forces 14 118 12 [1,9,4,0,0,7,0,8,0,6,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70405 : Forces 14 118 12 [1,9,4,11,0,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116839 : Forces 14 118 13 [1,9,4,0,11,7,0,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116840 : Forces 14 118 13 [1,9,4,12,11,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178428 : Forces 14 118 16 [1,9,4,0,11,7,12,8,0,6,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178429 : Forces 14 118 16 [1,9,4,15,11,7,12,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step183734 : Forces 14 118 17 [1,9,4,0,11,7,12,8,15,6,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183735 : Forces 14 118 17 [1,9,4,16,11,7,12,8,15,6,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step183736 : Forces 14 118 17 [1,9,4,0,11,7,12,8,15,6,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178430 : Forces 14 118 16 [1,9,4,0,11,7,12,8,15,6,0,3,2] [] Required := by
  refine splitGap ?_ step183734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178431 : Forces 14 118 16 [1,9,4,0,11,7,12,8,0,6,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169367 : Forces 14 118 15 [1,9,4,0,11,7,12,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step178428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178430⟩, True.intro⟩, step178431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152000 : Forces 14 118 14 [1,9,4,0,11,7,12,8,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169367
  decide +kernel

theorem step116841 : Forces 14 118 13 [1,9,4,0,11,7,12,8,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step152000
  decide +kernel

theorem step116842 : Forces 14 118 13 [1,9,4,0,11,7,0,8,12,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step116843 : Forces 14 118 13 [1,9,4,0,11,7,0,8,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step70406 : Forces 14 118 12 [1,9,4,0,11,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116840⟩, True.intro⟩, True.intro⟩, step116841⟩, True.intro⟩, step116842⟩, True.intro⟩, step116843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116844 : Forces 14 118 13 [1,9,4,0,0,7,11,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step116845 : Forces 14 118 13 [1,9,4,12,0,7,11,8,0,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step116846 : Forces 14 118 13 [1,9,4,0,12,7,11,8,0,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step116847 : Forces 14 118 13 [1,9,4,0,0,7,11,8,12,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step116848 : Forces 14 118 13 [1,9,4,0,0,7,11,8,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step70407 : Forces 14 118 12 [1,9,4,0,0,7,11,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116845⟩, step116846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116847⟩, True.intro⟩, step116848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70408 : Forces 14 118 12 [1,9,4,0,0,7,0,8,11,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab41528e62268c41852082902),(667,p 0x1b356a1ab49528e62268c41852082902)] ?_
  decide +kernel

theorem step70409 : Forces 14 118 12 [1,9,4,0,0,7,0,8,0,6,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37436 : Forces 14 118 11 [1,9,4,0,0,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step70404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70405⟩, step70406⟩, True.intro⟩, step70407⟩, True.intro⟩, step70408⟩, True.intro⟩, step70409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20215 : Forces 14 118 10 [1,9,4,0,0,7,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37436
  decide +kernel

theorem step20216 : Forces 14 118 10 [1,0,4,9,0,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step37437 : Forces 14 118 11 [1,0,4,0,9,7,0,8,0,6,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116849 : Forces 14 118 13 [1,10,4,0,9,7,0,8,0,6,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116850 : Forces 14 118 13 [1,10,4,12,9,7,0,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152001 : Forces 14 118 14 [1,10,4,0,9,7,12,8,0,6,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152002 : Forces 14 118 14 [1,10,4,13,9,7,12,8,0,6,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step152003 : Forces 14 118 14 [1,10,4,0,9,7,12,8,13,6,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step152004 : Forces 14 118 14 [1,10,4,0,9,7,12,8,0,6,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step116851 : Forces 14 118 13 [1,10,4,0,9,7,12,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step152001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152003⟩, True.intro⟩, step152004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116852 : Forces 14 118 13 [1,10,4,0,9,7,0,8,12,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116853 : Forces 14 118 13 [1,10,4,0,9,7,0,8,0,6,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step70410 : Forces 14 118 12 [1,10,4,0,9,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step116849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116850⟩, True.intro⟩, True.intro⟩, step116851⟩, True.intro⟩, step116852⟩, True.intro⟩, step116853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37438 : Forces 14 118 11 [1,10,4,0,9,7,0,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70410
  decide +kernel

theorem step37439 : Forces 14 118 11 [1,0,4,10,9,7,0,8,0,6,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37440 : Forces 14 118 11 [1,0,4,0,9,7,10,8,0,6,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492911c831a3082),(347,p 0xd9ab515292812938d1883122082),(764,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37441 : Forces 14 118 11 [1,0,4,0,9,7,0,8,10,6,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step37442 : Forces 14 118 11 [1,0,4,0,9,7,0,8,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step20217 : Forces 14 118 10 [1,0,4,0,9,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step37437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37438⟩, True.intro⟩, step37439⟩, True.intro⟩, True.intro⟩, step37440⟩, True.intro⟩, step37441⟩, True.intro⟩, step37442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20218 : Forces 14 118 10 [1,0,4,0,0,7,9,8,0,6,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20219 : Forces 14 118 10 [1,0,4,0,0,7,0,8,9,6,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20220 : Forces 14 118 10 [1,0,4,0,0,7,0,8,0,6,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step10740 : Forces 14 118 9 [1,0,4,0,0,7,0,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step20214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20215⟩, True.intro⟩, step20216⟩, step20217⟩, True.intro⟩, step20218⟩, True.intro⟩, step20219⟩, True.intro⟩, step20220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10741 : Forces 14 118 9 [1,0,4,0,0,7,0,0,8,6,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step10742 : Forces 14 118 9 [1,0,4,0,0,7,0,0,0,6,8,3,2] [] Required := by
  refine priced 10000 [(593,p 0x36ba649cc44f1483162882),(85,p 0x2eba649cc3cd1483122082),(169,p 0x2eaa649cc3cd1083122082),(170,p 0x2e9a641cc3cd1083122082),(169,p 0x269a239cc34b10830e1882),(424,p 0x9a688e730d14840e1882),(85,p 0x2698e738b10840a1082),(85,p 0xa1082)] ?_
  decide +kernel

theorem step4594 : Forces 14 118 8 [1,0,4,0,0,7,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step10735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10736⟩, True.intro⟩, step10737⟩, step10738⟩, True.intro⟩, step10739⟩, step10740⟩, step10741⟩, True.intro⟩, step10742⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
