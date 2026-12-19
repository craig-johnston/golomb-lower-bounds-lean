import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38534 : Forces 14 118 11 [1,6,0,9,0,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73125 : Forces 14 118 12 [1,6,10,9,0,4,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a9273111ca40c51852882942),(2,p 0xdb6a94941320e61e3148),(2,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step73126 : Forces 14 118 12 [1,6,10,9,11,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73127 : Forces 14 118 12 [1,6,10,9,0,4,11,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step73128 : Forces 14 118 12 [1,6,10,9,0,4,0,8,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step120173 : Forces 14 118 13 [1,6,10,9,0,4,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120174 : Forces 14 118 13 [1,6,10,9,12,4,0,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120175 : Forces 14 118 13 [1,6,10,9,0,4,12,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step154240 : Forces 14 118 14 [1,6,10,9,0,4,0,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step154241 : Forces 14 118 14 [1,6,10,9,13,4,0,8,12,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154242 : Forces 14 118 14 [1,6,10,9,0,4,13,8,12,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step154243 : Forces 14 118 14 [1,6,10,9,0,4,0,8,12,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120176 : Forces 14 118 13 [1,6,10,9,0,4,0,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step154240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154241⟩, True.intro⟩, step154242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120177 : Forces 14 118 13 [1,6,10,9,0,4,0,8,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73129 : Forces 14 118 12 [1,6,10,9,0,4,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step120173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120174⟩, True.intro⟩, step120175⟩, True.intro⟩, step120176⟩, True.intro⟩, step120177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73130 : Forces 14 118 12 [1,6,10,9,0,4,0,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38535 : Forces 14 118 11 [1,6,10,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73126⟩, True.intro⟩, step73127⟩, True.intro⟩, step73128⟩, step73129⟩, step73130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38536 : Forces 14 118 11 [1,6,0,9,10,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38537 : Forces 14 118 11 [1,6,0,9,0,4,10,8,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step73131 : Forces 14 118 12 [1,6,0,9,0,4,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73132 : Forces 14 118 12 [1,6,11,9,0,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step73133 : Forces 14 118 12 [1,6,0,9,11,4,0,8,10,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step120178 : Forces 14 118 13 [1,6,0,9,0,4,11,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120179 : Forces 14 118 13 [1,6,12,9,0,4,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120180 : Forces 14 118 13 [1,6,0,9,12,4,11,8,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step120181 : Forces 14 118 13 [1,6,0,9,0,4,11,8,10,12,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120182 : Forces 14 118 13 [1,6,0,9,0,4,11,8,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73134 : Forces 14 118 12 [1,6,0,9,0,4,11,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step120178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120179⟩, True.intro⟩, step120180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120181⟩, step120182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120183 : Forces 14 118 13 [1,6,0,9,0,4,0,8,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120184 : Forces 14 118 13 [1,6,12,9,0,4,0,8,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step120185 : Forces 14 118 13 [1,6,0,9,12,4,0,8,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step120186 : Forces 14 118 13 [1,6,0,9,0,4,12,8,10,11,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120187 : Forces 14 118 13 [1,6,0,9,0,4,0,8,10,11,12,3,2] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step73135 : Forces 14 118 12 [1,6,0,9,0,4,0,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step120183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120184⟩, True.intro⟩, step120185⟩, True.intro⟩, step120186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120188 : Forces 14 118 13 [1,6,0,9,0,4,0,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step120189 : Forces 14 118 13 [1,6,12,9,0,4,0,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120190 : Forces 14 118 13 [1,6,0,9,12,4,0,8,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step120191 : Forces 14 118 13 [1,6,0,9,0,4,12,8,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step120192 : Forces 14 118 13 [1,6,0,9,0,4,0,8,10,12,11,3,2] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step73136 : Forces 14 118 12 [1,6,0,9,0,4,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step120188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120189⟩, True.intro⟩, step120190⟩, True.intro⟩, step120191⟩, True.intro⟩, True.intro⟩, step120192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38538 : Forces 14 118 11 [1,6,0,9,0,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73132⟩, True.intro⟩, step73133⟩, True.intro⟩, step73134⟩, True.intro⟩, True.intro⟩, step73135⟩, step73136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73137 : Forces 14 118 12 [1,6,0,9,0,4,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step120193 : Forces 14 118 13 [1,6,11,9,0,4,0,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120194 : Forces 14 118 13 [1,6,11,9,12,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120195 : Forces 14 118 13 [1,6,11,9,0,4,12,8,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step120196 : Forces 14 118 13 [1,6,11,9,0,4,0,8,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step120197 : Forces 14 118 13 [1,6,11,9,0,4,0,8,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73138 : Forces 14 118 12 [1,6,11,9,0,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step120193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120194⟩, True.intro⟩, step120195⟩, True.intro⟩, step120196⟩, True.intro⟩, step120197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73139 : Forces 14 118 12 [1,6,0,9,11,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c834618830c2),(555,p 0x1b356a2a4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step120198 : Forces 14 118 13 [1,6,0,9,0,4,11,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120199 : Forces 14 118 13 [1,6,12,9,0,4,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120200 : Forces 14 118 13 [1,6,0,9,12,4,11,8,0,10,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120201 : Forces 14 118 13 [1,6,0,9,0,4,11,8,12,10,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120202 : Forces 14 118 13 [1,6,0,9,0,4,11,8,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73140 : Forces 14 118 12 [1,6,0,9,0,4,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step120198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120199⟩, True.intro⟩, step120200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120201⟩, True.intro⟩, step120202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120203 : Forces 14 118 13 [1,6,0,9,0,4,0,8,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120204 : Forces 14 118 13 [1,6,12,9,0,4,0,8,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step120205 : Forces 14 118 13 [1,6,0,9,12,4,0,8,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step120206 : Forces 14 118 13 [1,6,0,9,0,4,12,8,11,10,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120207 : Forces 14 118 13 [1,6,0,9,0,4,0,8,11,10,12,3,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step73141 : Forces 14 118 12 [1,6,0,9,0,4,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step120203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120204⟩, True.intro⟩, step120205⟩, True.intro⟩, step120206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73142 : Forces 14 118 12 [1,6,0,9,0,4,0,8,0,10,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38539 : Forces 14 118 11 [1,6,0,9,0,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73138⟩, True.intro⟩, step73139⟩, True.intro⟩, step73140⟩, True.intro⟩, step73141⟩, True.intro⟩, step73142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73143 : Forces 14 118 12 [1,6,0,9,0,4,0,8,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73144 : Forces 14 118 12 [1,6,11,9,0,4,0,8,0,0,10,3,2] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step73145 : Forces 14 118 12 [1,6,0,9,11,4,0,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73146 : Forces 14 118 12 [1,6,0,9,0,4,11,8,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step120208 : Forces 14 118 13 [1,6,0,9,0,4,0,8,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step120209 : Forces 14 118 13 [1,6,12,9,0,4,0,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step170389 : Forces 14 118 15 [1,6,0,9,12,4,0,8,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step170390 : Forces 14 118 15 [1,6,14,9,12,4,0,8,11,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step186031 : Forces 14 118 18 [1,6,0,9,12,4,14,8,11,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186032 : Forces 14 118 18 [1,6,17,9,12,4,14,8,11,0,10,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step186033 : Forces 14 118 18 [1,6,0,9,12,4,14,8,11,17,10,3,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step184029 : Forces 14 118 17 [1,6,0,9,12,4,14,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step186031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179010 : Forces 14 118 16 [1,6,0,9,12,4,14,8,11,0,10,3,2] [] Required := by
  refine advance 4 6 ?_ step184029
  decide +kernel

theorem step170391 : Forces 14 118 15 [1,6,0,9,12,4,14,8,11,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179010
  decide +kernel

theorem step170392 : Forces 14 118 15 [1,6,0,9,12,4,0,8,11,14,10,3,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step154244 : Forces 14 118 14 [1,6,0,9,12,4,0,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step170389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170391⟩, True.intro⟩, True.intro⟩, step170392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120210 : Forces 14 118 13 [1,6,0,9,12,4,0,8,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154244
  decide +kernel

theorem step170393 : Forces 14 118 15 [1,6,0,9,0,4,12,8,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170394 : Forces 14 118 15 [1,6,14,9,0,4,12,8,11,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step170395 : Forces 14 118 15 [1,6,0,9,14,4,12,8,11,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step170396 : Forces 14 118 15 [1,6,0,9,0,4,12,8,11,14,10,3,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step154245 : Forces 14 118 14 [1,6,0,9,0,4,12,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step170393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170394⟩, True.intro⟩, step170395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120211 : Forces 14 118 13 [1,6,0,9,0,4,12,8,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154245
  decide +kernel

theorem step120212 : Forces 14 118 13 [1,6,0,9,0,4,0,8,11,12,10,3,2] [] Required := by
  refine priced 10001 [(19,p 0x1524e62649483c618830c2),(651,p 0x1524e622394834518828c2),(10,p 0x1324e61e39482c418820c2),(19,p 0x1324e61e314824418820c2),(349,p 0x1320e61e314824418820c2),(142,p 0x1320e61a314824418820c2),(19,p 0x1320e616294824418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step73147 : Forces 14 118 12 [1,6,0,9,0,4,0,8,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step120208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120209⟩, True.intro⟩, step120210⟩, True.intro⟩, step120211⟩, True.intro⟩, True.intro⟩, step120212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73148 : Forces 14 118 12 [1,6,0,9,0,4,0,8,0,11,10,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38540 : Forces 14 118 11 [1,6,0,9,0,4,0,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step73143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73144⟩, True.intro⟩, step73145⟩, True.intro⟩, step73146⟩, True.intro⟩, step73147⟩, step73148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20731 : Forces 14 118 10 [1,6,0,9,0,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38535⟩, True.intro⟩, step38536⟩, True.intro⟩, step38537⟩, True.intro⟩, step38538⟩, step38539⟩, step38540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38541 : Forces 14 118 11 [1,6,0,0,9,4,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step73149 : Forces 14 118 12 [1,6,10,0,9,4,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step73150 : Forces 14 118 12 [1,6,10,11,9,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73151 : Forces 14 118 12 [1,6,10,0,9,4,11,8,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x1b5552528162106)] ?_
  decide +kernel

theorem step120213 : Forces 14 118 13 [1,6,10,0,9,4,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step120214 : Forces 14 118 13 [1,6,10,12,9,4,0,8,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step120215 : Forces 14 118 13 [1,6,10,0,9,4,12,8,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step170397 : Forces 14 118 15 [1,6,10,0,9,4,0,8,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170398 : Forces 14 118 15 [1,6,10,14,9,4,0,8,11,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step179011 : Forces 14 118 16 [1,6,10,0,9,4,14,8,11,12,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179012 : Forces 14 118 16 [1,6,10,15,9,4,14,8,11,12,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step179013 : Forces 14 118 16 [1,6,10,0,9,4,14,8,11,12,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step170399 : Forces 14 118 15 [1,6,10,0,9,4,14,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step179011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170400 : Forces 14 118 15 [1,6,10,0,9,4,0,8,11,12,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step154246 : Forces 14 118 14 [1,6,10,0,9,4,0,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step170397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170398⟩, True.intro⟩, True.intro⟩, step170399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120216 : Forces 14 118 13 [1,6,10,0,9,4,0,8,11,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154246
  decide +kernel

theorem step120217 : Forces 14 118 13 [1,6,10,0,9,4,0,8,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73152 : Forces 14 118 12 [1,6,10,0,9,4,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step120213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120214⟩, True.intro⟩, True.intro⟩, step120215⟩, True.intro⟩, True.intro⟩, step120216⟩, step120217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120218 : Forces 14 118 13 [1,6,10,0,9,4,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120219 : Forces 14 118 13 [1,6,10,12,9,4,0,8,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step120220 : Forces 14 118 13 [1,6,10,0,9,4,12,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step170401 : Forces 14 118 15 [1,6,10,0,9,4,0,8,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170402 : Forces 14 118 15 [1,6,10,14,9,4,0,8,12,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step179014 : Forces 14 118 16 [1,6,10,0,9,4,14,8,12,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179015 : Forces 14 118 16 [1,6,10,15,9,4,14,8,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step179016 : Forces 14 118 16 [1,6,10,0,9,4,14,8,12,11,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step170403 : Forces 14 118 15 [1,6,10,0,9,4,14,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step179014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170404 : Forces 14 118 15 [1,6,10,0,9,4,0,8,12,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154247 : Forces 14 118 14 [1,6,10,0,9,4,0,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step170401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170402⟩, True.intro⟩, True.intro⟩, step170403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120221 : Forces 14 118 13 [1,6,10,0,9,4,0,8,12,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154247
  decide +kernel

theorem step120222 : Forces 14 118 13 [1,6,10,0,9,4,0,8,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73153 : Forces 14 118 12 [1,6,10,0,9,4,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step120218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120219⟩, True.intro⟩, True.intro⟩, step120220⟩, True.intro⟩, step120221⟩, True.intro⟩, step120222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73154 : Forces 14 118 12 [1,6,10,0,9,4,0,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38542 : Forces 14 118 11 [1,6,10,0,9,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73150⟩, True.intro⟩, True.intro⟩, step73151⟩, True.intro⟩, step73152⟩, step73153⟩, step73154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38543 : Forces 14 118 11 [1,6,0,10,9,4,0,8,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38544 : Forces 14 118 11 [1,6,0,0,9,4,10,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step73155 : Forces 14 118 12 [1,6,0,0,9,4,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step73156 : Forces 14 118 12 [1,6,11,0,9,4,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step73157 : Forces 14 118 12 [1,6,0,11,9,4,0,8,10,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step73158 : Forces 14 118 12 [1,6,0,0,9,4,11,8,10,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x36d9aa48d520528e294614a2913c618830c2),(113,p 0x1b6cd5246290294714a3113c618830c2),(735,p 0x36c94a48d24318818c2),(565,p 0x36a94a48b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step73159 : Forces 14 118 12 [1,6,0,0,9,4,0,8,10,11,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step120223 : Forces 14 118 13 [1,6,0,0,9,4,0,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step120224 : Forces 14 118 13 [1,6,12,0,9,4,0,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step120225 : Forces 14 118 13 [1,6,0,12,9,4,0,8,10,0,11,3,2] [] Required := by
  refine priced 10002 [(370,p 0xd9aa48d520a94730939441c834618830c2),(371,p 0xd9aa48d520992730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step120226 : Forces 14 118 13 [1,6,0,0,9,4,12,8,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step120227 : Forces 14 118 13 [1,6,0,0,9,4,0,8,10,12,11,3,2] [] Required := by
  refine priced 10001 [(345,p 0x1524e612728f34618830c2),(517,p 0x1324e610728d2c418820c2),(172,p 0x78e73091c318818c2),(1725,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step73160 : Forces 14 118 12 [1,6,0,0,9,4,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step120223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120224⟩, step120225⟩, True.intro⟩, True.intro⟩, step120226⟩, True.intro⟩, True.intro⟩, step120227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38545 : Forces 14 118 11 [1,6,0,0,9,4,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73156⟩, step73157⟩, True.intro⟩, True.intro⟩, step73158⟩, True.intro⟩, True.intro⟩, step73159⟩, step73160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73161 : Forces 14 118 12 [1,6,0,0,9,4,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step120228 : Forces 14 118 13 [1,6,11,0,9,4,0,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120229 : Forces 14 118 13 [1,6,11,12,9,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step170405 : Forces 14 118 15 [1,6,11,0,9,4,12,8,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170406 : Forces 14 118 15 [1,6,11,14,9,4,12,8,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step170407 : Forces 14 118 15 [1,6,11,0,9,4,12,8,14,10,0,3,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step170408 : Forces 14 118 15 [1,6,11,0,9,4,12,8,0,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154248 : Forces 14 118 14 [1,6,11,0,9,4,12,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step170405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170407⟩, True.intro⟩, step170408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120230 : Forces 14 118 13 [1,6,11,0,9,4,12,8,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154248
  decide +kernel

theorem step170409 : Forces 14 118 15 [1,6,11,0,9,4,0,8,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170410 : Forces 14 118 15 [1,6,11,14,9,4,0,8,12,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step170411 : Forces 14 118 15 [1,6,11,0,9,4,14,8,12,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step170412 : Forces 14 118 15 [1,6,11,0,9,4,0,8,12,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154249 : Forces 14 118 14 [1,6,11,0,9,4,0,8,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step170409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170410⟩, True.intro⟩, True.intro⟩, step170411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120231 : Forces 14 118 13 [1,6,11,0,9,4,0,8,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step154249
  decide +kernel

theorem step120232 : Forces 14 118 13 [1,6,11,0,9,4,0,8,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73162 : Forces 14 118 12 [1,6,11,0,9,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step120228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120229⟩, True.intro⟩, True.intro⟩, step120230⟩, True.intro⟩, step120231⟩, True.intro⟩, step120232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73163 : Forces 14 118 12 [1,6,0,11,9,4,0,8,0,10,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad46cd4a0a94730939441c834618830c2),(555,p 0x1b356a2a4a5044839839ca24418820c2)] ?_
  decide +kernel

theorem step120233 : Forces 14 118 13 [1,6,0,0,9,4,11,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step120234 : Forces 14 118 13 [1,6,12,0,9,4,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120235 : Forces 14 118 13 [1,6,0,12,9,4,11,8,0,10,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120236 : Forces 14 118 13 [1,6,0,0,9,4,11,8,12,10,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad435691ab4113c618830c2),(555,p 0xd9ab50d1c318818c2)] ?_
  decide +kernel

theorem step120237 : Forces 14 118 13 [1,6,0,0,9,4,11,8,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73164 : Forces 14 118 12 [1,6,0,0,9,4,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step120233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120234⟩, step120235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120236⟩, True.intro⟩, step120237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73165 : Forces 14 118 12 [1,6,0,0,9,4,0,8,11,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step73166 : Forces 14 118 12 [1,6,0,0,9,4,0,8,0,10,11,3,2] [] Required := by
  refine priced 5 [(1,p 0xa94941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step38546 : Forces 14 118 11 [1,6,0,0,9,4,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73162⟩, step73163⟩, True.intro⟩, True.intro⟩, step73164⟩, True.intro⟩, step73165⟩, True.intro⟩, step73166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38547 : Forces 14 118 11 [1,6,0,0,9,4,0,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20732 : Forces 14 118 10 [1,6,0,0,9,4,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38542⟩, step38543⟩, True.intro⟩, True.intro⟩, step38544⟩, True.intro⟩, step38545⟩, step38546⟩, step38547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20733 : Forces 14 118 10 [1,6,0,0,0,4,9,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

end Pure14L118
