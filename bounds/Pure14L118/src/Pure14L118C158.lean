import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2904 : Forces 14 118 8 [1,0,6,0,0,0,0,0,0,4,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f1883162882),(2,p 0x366ad45554d13cd1083122082),(2,p 0x1ab5934d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2905 : Forces 14 118 8 [1,7,6,0,0,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1b356a36aaa9a268c41852082902),(666,p 0x1b356a2aaa289e58841842082102),(667,p 0x9a279a294a)] ?_
  decide +kernel

theorem step2906 : Forces 14 118 8 [1,0,6,7,0,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10003 [(31,p 0x1b356a36baaaa2394818a3162882),(550,p 0x1b356a36baa9a2394818a3162882),(31,p 0x1b356a36aaa9a2314814a3122082),(137,p 0x1b356a32aa689e314814a3122082),(31,p 0xd9ab51955344f18a4122082),(321,p 0xd9ab51555344f18a4122082),(107,p 0xd9ab51555144f14a40e1882),(31,p 0x5513cf14a50e1882),(351,p 0x113cd14a50a1082),(31,p 0x421018c60a1082),(459,p 0xa1082)] ?_
  decide +kernel

theorem step2907 : Forces 14 118 8 [1,0,6,0,7,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36aaa990628d1883162882),(222,p 0x1b356a36aaa890628d1883162882),(111,p 0x1b356a2aaa288e628b14830e1882),(222,p 0x1b356a2aaa278e628b10830e1882),(778,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step6492 : Forces 14 118 9 [1,0,6,0,0,7,0,0,0,4,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26564 : Forces 14 118 11 [1,8,6,0,0,7,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step26565 : Forces 14 118 11 [1,8,6,10,0,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x6cd5a8db6b9473151ca40c51862883142),(32,p 0x6cd5a8db2b9473151ca40c51862883142),(21,p 0x6cd5a8db2b9473151ca40c51862882942),(9,p 0x6cd5a8db2a9473111ca40c51862882942),(22,p 0x6cd5a8daea9473111ca40c51862882942),(9,p 0x6cd5a8daea9273111ca40c51862882942),(459,p 0x6cd5a8daea9273111ca40c51852882942),(22,p 0x6cd5a8daaa9273111ca40c51852882942),(9,p 0x6cd5a8daaa92731118a40c51852882942),(70,p 0x6cd5a8baaa90731118a40a51852882942),(168,p 0xd9ab51555320e61e3148),(69,p 0xd9ab51555320e61e2948),(343,p 0xd9ab51555120e61e2948),(57,p 0x5513c7398314a)] ?_
  decide +kernel

theorem step49079 : Forces 14 118 12 [1,8,6,0,10,7,0,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step49080 : Forces 14 118 12 [1,8,6,11,10,7,0,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step87170 : Forces 14 118 13 [1,8,6,0,10,7,11,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step87171 : Forces 14 118 13 [1,8,6,12,10,7,11,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step133062 : Forces 14 118 14 [1,8,6,0,10,7,11,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133063 : Forces 14 118 14 [1,8,6,13,10,7,11,12,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step133064 : Forces 14 118 14 [1,8,6,0,10,7,11,12,13,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step133065 : Forces 14 118 14 [1,8,6,0,10,7,11,12,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87172 : Forces 14 118 13 [1,8,6,0,10,7,11,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133064⟩, True.intro⟩, step133065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87173 : Forces 14 118 13 [1,8,6,0,10,7,11,0,12,4,0,2,3] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab495290712830841468c41852082902),(1,p 0x1b356a2a420e2106162106)] ?_
  decide +kernel

theorem step87174 : Forces 14 118 13 [1,8,6,0,10,7,11,0,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step49081 : Forces 14 118 12 [1,8,6,0,10,7,11,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87172⟩, step87173⟩, True.intro⟩, step87174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87175 : Forces 14 118 13 [1,8,6,0,10,7,0,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87176 : Forces 14 118 13 [1,8,6,12,10,7,0,11,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step133066 : Forces 14 118 14 [1,8,6,0,10,7,12,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133067 : Forces 14 118 14 [1,8,6,13,10,7,12,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step133068 : Forces 14 118 14 [1,8,6,0,10,7,12,11,13,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step133069 : Forces 14 118 14 [1,8,6,0,10,7,12,11,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step87177 : Forces 14 118 13 [1,8,6,0,10,7,12,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133068⟩, True.intro⟩, step133069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87178 : Forces 14 118 13 [1,8,6,0,10,7,0,11,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step87179 : Forces 14 118 13 [1,8,6,0,10,7,0,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step49082 : Forces 14 118 12 [1,8,6,0,10,7,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87176⟩, True.intro⟩, True.intro⟩, step87177⟩, True.intro⟩, step87178⟩, True.intro⟩, step87179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49083 : Forces 14 118 12 [1,8,6,0,10,7,0,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step49084 : Forces 14 118 12 [1,8,6,0,10,7,0,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step26566 : Forces 14 118 11 [1,8,6,0,10,7,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49080⟩, True.intro⟩, True.intro⟩, step49081⟩, step49082⟩, step49083⟩, True.intro⟩, step49084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49085 : Forces 14 118 12 [1,8,6,0,0,7,10,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step49086 : Forces 14 118 12 [1,8,6,11,0,7,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step87180 : Forces 14 118 13 [1,8,6,0,11,7,10,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step87181 : Forces 14 118 13 [1,8,6,12,11,7,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step133070 : Forces 14 118 14 [1,8,6,0,11,7,10,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133071 : Forces 14 118 14 [1,8,6,13,11,7,10,12,0,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step133072 : Forces 14 118 14 [1,8,6,0,11,7,10,12,13,4,0,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step133073 : Forces 14 118 14 [1,8,6,0,11,7,10,12,0,4,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step87182 : Forces 14 118 13 [1,8,6,0,11,7,10,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133072⟩, True.intro⟩, step133073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87183 : Forces 14 118 13 [1,8,6,0,11,7,10,0,12,4,0,2,3] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab495290712830841468c41852082902),(1,p 0x1b356a2a420e2106162106)] ?_
  decide +kernel

theorem step87184 : Forces 14 118 13 [1,8,6,0,11,7,10,0,0,4,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step49087 : Forces 14 118 12 [1,8,6,0,11,7,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87182⟩, step87183⟩, True.intro⟩, step87184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87185 : Forces 14 118 13 [1,8,6,0,0,7,10,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87186 : Forces 14 118 13 [1,8,6,12,0,7,10,11,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step133074 : Forces 14 118 14 [1,8,6,0,12,7,10,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133075 : Forces 14 118 14 [1,8,6,13,12,7,10,11,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step133076 : Forces 14 118 14 [1,8,6,0,12,7,10,11,13,4,0,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step133077 : Forces 14 118 14 [1,8,6,0,12,7,10,11,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step87187 : Forces 14 118 13 [1,8,6,0,12,7,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133076⟩, True.intro⟩, step133077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87188 : Forces 14 118 13 [1,8,6,0,0,7,10,11,12,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad22d682278c41852082902),(172,p 0x366ad435692268a41842082102)] ?_
  decide +kernel

theorem step87189 : Forces 14 118 13 [1,8,6,0,0,7,10,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step49088 : Forces 14 118 12 [1,8,6,0,0,7,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87186⟩, step87187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87188⟩, True.intro⟩, step87189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49089 : Forces 14 118 12 [1,8,6,0,0,7,10,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step49090 : Forces 14 118 12 [1,8,6,0,0,7,10,0,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step26567 : Forces 14 118 11 [1,8,6,0,0,7,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49086⟩, step49087⟩, True.intro⟩, True.intro⟩, step49088⟩, step49089⟩, True.intro⟩, step49090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49091 : Forces 14 118 12 [1,8,6,0,0,7,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49092 : Forces 14 118 12 [1,8,6,11,0,7,0,10,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87190 : Forces 14 118 13 [1,8,6,0,11,7,0,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87191 : Forces 14 118 13 [1,8,6,12,11,7,0,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step133078 : Forces 14 118 14 [1,8,6,0,11,7,12,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133079 : Forces 14 118 14 [1,8,6,13,11,7,12,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step133080 : Forces 14 118 14 [1,8,6,0,11,7,12,10,13,4,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step133081 : Forces 14 118 14 [1,8,6,0,11,7,12,10,0,4,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step87192 : Forces 14 118 13 [1,8,6,0,11,7,12,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133080⟩, True.intro⟩, step133081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87193 : Forces 14 118 13 [1,8,6,0,11,7,0,10,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step87194 : Forces 14 118 13 [1,8,6,0,11,7,0,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step49093 : Forces 14 118 12 [1,8,6,0,11,7,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87191⟩, True.intro⟩, True.intro⟩, step87192⟩, True.intro⟩, step87193⟩, True.intro⟩, step87194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87195 : Forces 14 118 13 [1,8,6,0,0,7,11,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step87196 : Forces 14 118 13 [1,8,6,12,0,7,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step133082 : Forces 14 118 14 [1,8,6,0,12,7,11,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133083 : Forces 14 118 14 [1,8,6,13,12,7,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step133084 : Forces 14 118 14 [1,8,6,0,12,7,11,10,13,4,0,2,3] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step133085 : Forces 14 118 14 [1,8,6,0,12,7,11,10,0,4,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step87197 : Forces 14 118 13 [1,8,6,0,12,7,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133084⟩, True.intro⟩, step133085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87198 : Forces 14 118 13 [1,8,6,0,0,7,11,10,12,4,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad22d682278c41852082902),(172,p 0x366ad435692268a41842082102)] ?_
  decide +kernel

theorem step87199 : Forces 14 118 13 [1,8,6,0,0,7,11,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step49094 : Forces 14 118 12 [1,8,6,0,0,7,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87196⟩, step87197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87198⟩, True.intro⟩, step87199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49095 : Forces 14 118 12 [1,8,6,0,0,7,0,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step49096 : Forces 14 118 12 [1,8,6,0,0,7,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26568 : Forces 14 118 11 [1,8,6,0,0,7,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49092⟩, step49093⟩, True.intro⟩, step49094⟩, True.intro⟩, step49095⟩, True.intro⟩, step49096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26569 : Forces 14 118 11 [1,8,6,0,0,7,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26570 : Forces 14 118 11 [1,8,6,0,0,7,0,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13713 : Forces 14 118 10 [1,8,6,0,0,7,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26565⟩, step26566⟩, True.intro⟩, step26567⟩, step26568⟩, step26569⟩, True.intro⟩, step26570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6493 : Forces 14 118 9 [1,8,6,0,0,7,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13713
  decide +kernel

theorem step6494 : Forces 14 118 9 [1,0,6,8,0,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394818a3162882),(1,p 0x6cd5a8aaa990730f18a4122082)] ?_
  decide +kernel

theorem step6495 : Forces 14 118 9 [1,0,6,0,8,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(385,p 0xd9ab51b6d528e612728f1c831a3082),(256,p 0xd9ab51b55524e610728d1883162882),(128,p 0xd9ab51555120e610728d1483122082),(385,p 0xd9ab5154d120e60e728b10830e1882)] ?_
  decide +kernel

theorem step6496 : Forces 14 118 9 [1,0,6,0,0,7,8,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0xd9ab51b54a41c520c44f1883162882),(345,p 0xd9ab51b54a41c4a0c44f1883162882),(344,p 0xd9ab51554941c420c3cb1083122082),(345,p 0xd98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6497 : Forces 14 118 9 [1,0,6,0,0,7,0,8,0,4,0,2,3] [] Required := by
  refine priced 9996 [(185,p 0xd9ab51b35282a51cc4cf1c831a3082),(185,p 0xd9ab51b35282a51cc4cf18831a3082),(741,p 0xd9ab51529282641cc3cb1483122082),(185,p 0xd9ab51529282241cc3cb10830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step6498 : Forces 14 118 9 [1,0,6,0,0,7,0,0,8,4,0,2,3] [] Required := by
  refine priced 10004 [(127,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(506,p 0xd9ab50d5a4baa49cc44f1883162882),(380,p 0xd9ab50d5a4aaa49cc3cd1483122082),(126,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step6499 : Forces 14 118 9 [1,0,6,0,0,7,0,0,0,4,8,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f1883162882),(2,p 0x2aaa641cc3cd1083122082),(2,p 0x9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2908 : Forces 14 118 8 [1,0,6,0,0,7,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step6492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6493⟩, True.intro⟩, step6494⟩, step6495⟩, True.intro⟩, step6496⟩, step6497⟩, step6498⟩, True.intro⟩, step6499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2909 : Forces 14 118 8 [1,0,6,0,0,0,7,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(513,p 0x1b356a36a94839344f1883162882),(256,p 0x1b356a36a94839144d1483122082),(513,p 0x1b356a2aa9283913cb1083122082),(256,p 0x10840d14a50a1082),(257,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step2910 : Forces 14 118 8 [1,0,6,0,0,0,0,7,0,4,0,2,3] [] Required := by
  refine priced 10001 [(157,p 0x1b356a366a505554d118831a3082),(49,p 0x1b356a366a5055544d1883162882),(127,p 0x1b356a36625055544d1883162882),(49,p 0x1b356a36625055344d1883162882),(108,p 0x1b356a2a525055144d1483122082),(775,p 0x1b356a2a52504d13cb1483122082),(49,p 0x1b356a2a52504513cb10830e1882),(568,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step2911 : Forces 14 118 8 [1,0,6,0,0,0,0,0,7,4,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b5554cf1883162882),(578,p 0x1b356a1ab49755344f1883162882),(144,p 0x1b356a1ab49755344d1883162882),(116,p 0x1b356a1ab4954d13cb1083122082),(29,p 0x99e398c10840e1882),(433,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step2912 : Forces 14 118 8 [1,0,6,0,0,0,0,0,0,4,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d755344f1883162882),(2,p 0x5554d13cd1083122082),(2,p 0x134d13cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1442 : Forces 14 118 7 [1,0,6,0,0,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step2904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2905⟩, True.intro⟩, step2906⟩, step2907⟩, step2908⟩, step2909⟩, step2910⟩, step2911⟩, True.intro⟩, step2912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1443 : Forces 14 118 7 [1,0,0,6,0,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad46d75534472906962882),(1,p 0x366ad45554d13c62904922082)] ?_
  decide +kernel

theorem step2913 : Forces 14 118 8 [1,0,0,0,6,0,0,0,0,4,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755320c51e6962882),(2,p 0x366ad45554d11cc51a4922082),(2,p 0x6ad64d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13714 : Forces 14 118 10 [1,7,0,0,6,0,0,0,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step13715 : Forces 14 118 10 [1,7,9,0,6,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831468a41852082902),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step13716 : Forces 14 118 10 [1,7,0,9,6,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0xd9ab51b5d54c8314418834518828c2),(334,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2)] ?_
  decide +kernel

theorem step26571 : Forces 14 118 11 [1,7,0,0,6,9,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step49097 : Forces 14 118 12 [1,7,10,0,6,9,0,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step49098 : Forces 14 118 12 [1,7,10,11,6,9,0,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step49099 : Forces 14 118 12 [1,7,10,0,6,9,11,0,0,4,0,2,3] [] Required := by
  refine priced 61 [(4,p 0x366ad46d7290712830841478c41852082902),(1,p 0x366ad46d5290710830841478c41852082902),(2,p 0x6cd5a8aaa420e2106162106)] ?_
  decide +kernel

theorem step87200 : Forces 14 118 13 [1,7,10,0,6,9,0,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87201 : Forces 14 118 13 [1,7,10,12,6,9,0,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step133086 : Forces 14 118 14 [1,7,10,0,6,9,12,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133087 : Forces 14 118 14 [1,7,10,13,6,9,12,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step133088 : Forces 14 118 14 [1,7,10,0,6,9,12,11,13,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step133089 : Forces 14 118 14 [1,7,10,0,6,9,12,11,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step87202 : Forces 14 118 13 [1,7,10,0,6,9,12,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133088⟩, True.intro⟩, step133089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87203 : Forces 14 118 13 [1,7,10,0,6,9,0,11,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step87204 : Forces 14 118 13 [1,7,10,0,6,9,0,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step49100 : Forces 14 118 12 [1,7,10,0,6,9,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87201⟩, True.intro⟩, True.intro⟩, step87202⟩, True.intro⟩, step87203⟩, True.intro⟩, step87204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49101 : Forces 14 118 12 [1,7,10,0,6,9,0,0,11,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step49102 : Forces 14 118 12 [1,7,10,0,6,9,0,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step26572 : Forces 14 118 11 [1,7,10,0,6,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49098⟩, True.intro⟩, True.intro⟩, step49099⟩, step49100⟩, step49101⟩, True.intro⟩, step49102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26573 : Forces 14 118 11 [1,7,0,10,6,9,0,0,0,4,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5a8daea90730839439c834518828c2)] ?_
  decide +kernel

theorem step26574 : Forces 14 118 11 [1,7,0,0,6,9,10,0,0,4,0,2,3] [] Required := by
  refine priced 10004 [(656,p 0x6cd5a8dae520e250610828f34518828c2),(164,p 0x6cd5a8daa520e210610828f34518828c2),(328,p 0x366ad4555210710830b24318818c2),(491,p 0x842018c6)] ?_
  decide +kernel

theorem step49103 : Forces 14 118 12 [1,7,0,0,6,9,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step87205 : Forces 14 118 13 [1,7,11,0,6,9,0,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87206 : Forces 14 118 13 [1,7,11,12,6,9,0,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step133090 : Forces 14 118 14 [1,7,11,0,6,9,12,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133091 : Forces 14 118 14 [1,7,11,13,6,9,12,10,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step133092 : Forces 14 118 14 [1,7,11,0,6,9,12,10,13,4,0,2,3] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step133093 : Forces 14 118 14 [1,7,11,0,6,9,12,10,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step87207 : Forces 14 118 13 [1,7,11,0,6,9,12,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133092⟩, True.intro⟩, step133093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87208 : Forces 14 118 13 [1,7,11,0,6,9,0,10,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step87209 : Forces 14 118 13 [1,7,11,0,6,9,0,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step49104 : Forces 14 118 12 [1,7,11,0,6,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87206⟩, True.intro⟩, True.intro⟩, step87207⟩, True.intro⟩, step87208⟩, True.intro⟩, step87209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49105 : Forces 14 118 12 [1,7,0,11,6,9,0,10,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(370,p 0x1b356a2a525044839839ca2c418820c2),(185,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step49106 : Forces 14 118 12 [1,7,0,0,6,9,11,10,0,4,0,2,3] [] Required := by
  refine priced 10000 [(769,p 0x1b356a365a50292712930f34518828c2),(385,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step49107 : Forces 14 118 12 [1,7,0,0,6,9,0,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step49108 : Forces 14 118 12 [1,7,0,0,6,9,0,10,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step26575 : Forces 14 118 11 [1,7,0,0,6,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49104⟩, step49105⟩, True.intro⟩, True.intro⟩, step49106⟩, True.intro⟩, step49107⟩, True.intro⟩, step49108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26576 : Forces 14 118 11 [1,7,0,0,6,9,0,0,10,4,0,2,3] [] Required := by
  refine priced 80 [(1,p 0x6cd5a86ad26d528e612728f34518828c2),(5,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x6cd5a86ad255524e60e728d2c418820c2),(2,p 0x739c18c6)] ?_
  decide +kernel

theorem step26577 : Forces 14 118 11 [1,7,0,0,6,9,0,0,0,4,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step13717 : Forces 14 118 10 [1,7,0,0,6,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26572⟩, step26573⟩, True.intro⟩, True.intro⟩, step26574⟩, step26575⟩, step26576⟩, True.intro⟩, step26577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13718 : Forces 14 118 10 [1,7,0,0,6,0,9,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(571,p 0xd9ab51b5ca41c990628f34518828c2),(286,p 0xd9ab51b54a41c890628f2c518828c2),(286,p 0xd9ab51554841c88e628b24318818c2),(571,p 0x10840631818c6)] ?_
  decide +kernel

theorem step26578 : Forces 14 118 11 [1,7,0,0,6,0,0,9,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step26579 : Forces 14 118 11 [1,7,10,0,6,0,0,9,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8d94941544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step26580 : Forces 14 118 11 [1,7,0,10,6,0,0,9,0,4,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step49109 : Forces 14 118 12 [1,7,0,0,6,10,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step87210 : Forces 14 118 13 [1,7,11,0,6,10,0,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87211 : Forces 14 118 13 [1,7,11,12,6,10,0,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step133094 : Forces 14 118 14 [1,7,11,0,6,10,12,9,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133095 : Forces 14 118 14 [1,7,11,13,6,10,12,9,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step133096 : Forces 14 118 14 [1,7,11,0,6,10,12,9,13,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step133097 : Forces 14 118 14 [1,7,11,0,6,10,12,9,0,4,13,2,3] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step87212 : Forces 14 118 13 [1,7,11,0,6,10,12,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133096⟩, True.intro⟩, step133097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87213 : Forces 14 118 13 [1,7,11,0,6,10,0,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step87214 : Forces 14 118 13 [1,7,11,0,6,10,0,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step49110 : Forces 14 118 12 [1,7,11,0,6,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87211⟩, True.intro⟩, True.intro⟩, step87212⟩, True.intro⟩, step87213⟩, True.intro⟩, step87214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49111 : Forces 14 118 12 [1,7,0,11,6,10,0,9,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(370,p 0x1b356a2a525044839839ca2c418820c2),(185,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step87215 : Forces 14 118 13 [1,7,0,0,6,10,11,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87216 : Forces 14 118 13 [1,7,12,0,6,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step87217 : Forces 14 118 13 [1,7,0,12,6,10,11,9,0,4,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x366ad46ca4a0524e2c518828c2),(1,p 0x366ad464a4a0524e2c518828c2),(1,p 0x366ad464a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step87218 : Forces 14 118 13 [1,7,0,0,6,10,11,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step87219 : Forces 14 118 13 [1,7,0,0,6,10,11,9,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step49112 : Forces 14 118 12 [1,7,0,0,6,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87216⟩, step87217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87218⟩, True.intro⟩, step87219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49113 : Forces 14 118 12 [1,7,0,0,6,10,0,9,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step49114 : Forces 14 118 12 [1,7,0,0,6,10,0,9,0,4,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step26581 : Forces 14 118 11 [1,7,0,0,6,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49110⟩, step49111⟩, True.intro⟩, True.intro⟩, step49112⟩, True.intro⟩, step49113⟩, True.intro⟩, step49114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49115 : Forces 14 118 12 [1,7,0,0,6,0,10,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step49116 : Forces 14 118 12 [1,7,11,0,6,0,10,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step49117 : Forces 14 118 12 [1,7,0,11,6,0,10,9,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step87220 : Forces 14 118 13 [1,7,0,0,6,11,10,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step87221 : Forces 14 118 13 [1,7,12,0,6,11,10,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step87222 : Forces 14 118 13 [1,7,0,12,6,11,10,9,0,4,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x366ad46ca4a0524e2c518828c2),(1,p 0x366ad464a4a0524e2c518828c2),(1,p 0x366ad464a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step87223 : Forces 14 118 13 [1,7,0,0,6,11,10,9,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step87224 : Forces 14 118 13 [1,7,0,0,6,11,10,9,0,4,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step49118 : Forces 14 118 12 [1,7,0,0,6,11,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87221⟩, step87222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87223⟩, True.intro⟩, step87224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49119 : Forces 14 118 12 [1,7,0,0,6,0,10,9,11,4,0,2,3] [] Required := by
  refine priced 10001 [(185,p 0x366ad435691ab40c59ca92628f34518828c2),(556,p 0x1b356a1ab48b5a0990628f34518828c2),(185,p 0x1b356a1ab48b5a0990628f2c518828c2),(555,p 0x631818c6)] ?_
  decide +kernel

theorem step49120 : Forces 14 118 12 [1,7,0,0,6,0,10,9,0,4,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step26582 : Forces 14 118 11 [1,7,0,0,6,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49116⟩, step49117⟩, True.intro⟩, step49118⟩, True.intro⟩, True.intro⟩, step49119⟩, True.intro⟩, step49120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26583 : Forces 14 118 11 [1,7,0,0,6,0,0,9,10,4,0,2,3] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34518828c2),(2,p 0x6cd5a86ad22d682a990628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step26584 : Forces 14 118 11 [1,7,0,0,6,0,0,9,0,4,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step13719 : Forces 14 118 10 [1,7,0,0,6,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26579⟩, step26580⟩, True.intro⟩, step26581⟩, step26582⟩, True.intro⟩, step26583⟩, True.intro⟩, step26584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13720 : Forces 14 118 10 [1,7,0,0,6,0,0,0,9,4,0,2,3] [] Required := by
  refine priced 10001 [(427,p 0xd9ab50d5a4caa992628f34518828c2),(257,p 0xd9ab50d5a4baa990628f34518828c2),(256,p 0xd9ab50d5a4aaa890628d2c518828c2),(86,p 0x6cc5a89a278e628b1c318818c2),(342,p 0x3c631818c6),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step13721 : Forces 14 118 10 [1,7,0,0,6,0,0,0,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step6500 : Forces 14 118 9 [1,7,0,0,6,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13715⟩, step13716⟩, True.intro⟩, step13717⟩, step13718⟩, step13719⟩, step13720⟩, True.intro⟩, step13721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2914 : Forces 14 118 8 [1,7,0,0,6,0,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6500
  decide +kernel

theorem step2915 : Forces 14 118 8 [1,0,7,0,6,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36aaa990628d1883162882),(222,p 0x1b356a36aaa890628d1883162882),(111,p 0x1b356a2aaa288e628b14830e1882),(222,p 0x1b356a2aaa278e628b10830e1882),(778,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step2916 : Forces 14 118 8 [1,0,0,7,6,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10003 [(31,p 0x1b356a36baaa9062873106962882),(550,p 0x1b356a36baa99062873106962882),(31,p 0x1b356a36aaa99062863105922082),(137,p 0x1b356a32aa688e62863105922082),(31,p 0x1b356a32aa688e62863104922082),(321,p 0x1b356a2aaa688e62863104922082),(107,p 0xd9ab51555144731448e1882),(31,p 0x5513c731838e1882),(351,p 0x113c631838a1082),(31,p 0x10840631838a1082),(459,p 0xa1082)] ?_
  decide +kernel

theorem step2917 : Forces 14 118 8 [1,0,0,0,6,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 10005 [(556,p 0x1b356a36daa51cc24e51e79a3082),(555,p 0x1b356a2a9a241cc1ce51a48e1882),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step2918 : Forces 14 118 8 [1,0,0,0,6,0,7,0,0,4,0,2,3] [] Required := by
  refine priced 10000 [(175,p 0x1b356a36a94839320c51e6962882),(702,p 0x1b356a36a94839320c51e5962882),(176,p 0x1b356a2a992839120c51648e1882),(175,p 0x1b356a2a99083911cc51648e1882),(351,p 0x842038a1082),(175,p 0x38a1082)] ?_
  decide +kernel

theorem step2919 : Forces 14 118 8 [1,0,0,0,6,0,0,7,0,4,0,2,3] [] Required := by
  refine priced 9997 [(588,p 0x1b356a36625055320c51e6962882),(294,p 0x1b356a2a52504d120c51a5922082),(294,p 0x1b356a2a52504d120c51a58e1882),(589,p 0x38a1082)] ?_
  decide +kernel

theorem step2920 : Forces 14 118 8 [1,0,0,0,6,0,0,0,7,4,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b55524c51e6962882),(578,p 0x1b356a1ab49755320c51e6962882),(144,p 0x1b356a1ab49755320c51a6962882),(116,p 0x1b356a1ab4954d11cc5164922082),(29,p 0x4cf1cc61238e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2921 : Forces 14 118 8 [1,0,0,0,6,0,0,0,0,4,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6d755320c51e6962882),(2,p 0x5554d11cc51a4922082),(2,p 0x4d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1444 : Forces 14 118 7 [1,0,0,0,6,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step2913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2914⟩, step2915⟩, step2916⟩, True.intro⟩, step2917⟩, step2918⟩, step2919⟩, step2920⟩, True.intro⟩, step2921⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
