import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38548 : Forces 14 118 11 [1,6,0,0,0,4,0,8,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38549 : Forces 14 118 11 [1,6,10,0,0,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step73167 : Forces 14 118 12 [1,6,0,10,0,4,0,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73168 : Forces 14 118 12 [1,6,11,10,0,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step73169 : Forces 14 118 12 [1,6,0,10,11,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step120238 : Forces 14 118 13 [1,6,0,10,0,4,11,8,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step120239 : Forces 14 118 13 [1,6,12,10,0,4,11,8,9,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step120240 : Forces 14 118 13 [1,6,0,10,12,4,11,8,9,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step120241 : Forces 14 118 13 [1,6,0,10,0,4,11,8,9,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad235682649483c618830c2),(48,p 0x6cd5a86ad235682641482c418820c2),(1095,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120242 : Forces 14 118 13 [1,6,0,10,0,4,11,8,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73170 : Forces 14 118 12 [1,6,0,10,0,4,11,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step120238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120239⟩, True.intro⟩, step120240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120241⟩, step120242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120243 : Forces 14 118 13 [1,6,0,10,0,4,0,8,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120244 : Forces 14 118 13 [1,6,12,10,0,4,0,8,9,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step120245 : Forces 14 118 13 [1,6,0,10,12,4,0,8,9,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step120246 : Forces 14 118 13 [1,6,0,10,0,4,12,8,9,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120247 : Forces 14 118 13 [1,6,0,10,0,4,0,8,9,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73171 : Forces 14 118 12 [1,6,0,10,0,4,0,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step120243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120244⟩, True.intro⟩, step120245⟩, True.intro⟩, step120246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120248 : Forces 14 118 13 [1,6,0,10,0,4,0,8,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step154250 : Forces 14 118 14 [1,6,12,10,0,4,0,8,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154251 : Forces 14 118 14 [1,6,12,10,13,4,0,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step154252 : Forces 14 118 14 [1,6,12,10,0,4,13,8,9,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step154253 : Forces 14 118 14 [1,6,12,10,0,4,0,8,9,13,11,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step120249 : Forces 14 118 13 [1,6,12,10,0,4,0,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step154250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154251⟩, True.intro⟩, step154252⟩, True.intro⟩, True.intro⟩, step154253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120250 : Forces 14 118 13 [1,6,0,10,12,4,0,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step120251 : Forces 14 118 13 [1,6,0,10,0,4,12,8,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step120252 : Forces 14 118 13 [1,6,0,10,0,4,0,8,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73172 : Forces 14 118 12 [1,6,0,10,0,4,0,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step120248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120249⟩, True.intro⟩, step120250⟩, True.intro⟩, step120251⟩, True.intro⟩, True.intro⟩, step120252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38550 : Forces 14 118 11 [1,6,0,10,0,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73168⟩, True.intro⟩, step73169⟩, True.intro⟩, step73170⟩, True.intro⟩, True.intro⟩, step73171⟩, step73172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73173 : Forces 14 118 12 [1,6,0,0,10,4,0,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step73174 : Forces 14 118 12 [1,6,11,0,10,4,0,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step73175 : Forces 14 118 12 [1,6,0,11,10,4,0,8,9,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step73176 : Forces 14 118 12 [1,6,0,0,10,4,11,8,9,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step73177 : Forces 14 118 12 [1,6,0,0,10,4,0,8,9,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73178 : Forces 14 118 12 [1,6,0,0,10,4,0,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38551 : Forces 14 118 11 [1,6,0,0,10,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73174⟩, step73175⟩, True.intro⟩, True.intro⟩, step73176⟩, True.intro⟩, True.intro⟩, step73177⟩, step73178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38552 : Forces 14 118 11 [1,6,0,0,0,4,10,8,9,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step73179 : Forces 14 118 12 [1,6,0,0,0,4,0,8,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73180 : Forces 14 118 12 [1,6,11,0,0,4,0,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step120253 : Forces 14 118 13 [1,6,0,11,0,4,0,8,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120254 : Forces 14 118 13 [1,6,12,11,0,4,0,8,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120255 : Forces 14 118 13 [1,6,0,11,12,4,0,8,9,10,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step120256 : Forces 14 118 13 [1,6,0,11,0,4,12,8,9,10,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120257 : Forces 14 118 13 [1,6,0,11,0,4,0,8,9,10,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73181 : Forces 14 118 12 [1,6,0,11,0,4,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step120253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120254⟩, True.intro⟩, step120255⟩, True.intro⟩, step120256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73182 : Forces 14 118 12 [1,6,0,0,11,4,0,8,9,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73183 : Forces 14 118 12 [1,6,0,0,0,4,11,8,9,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73184 : Forces 14 118 12 [1,6,0,0,0,4,0,8,9,10,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38553 : Forces 14 118 11 [1,6,0,0,0,4,0,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step73179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73180⟩, step73181⟩, step73182⟩, True.intro⟩, step73183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73185 : Forces 14 118 12 [1,6,0,0,0,4,0,8,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73186 : Forces 14 118 12 [1,6,11,0,0,4,0,8,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step120258 : Forces 14 118 13 [1,6,0,11,0,4,0,8,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170413 : Forces 14 118 15 [1,6,12,11,0,4,0,8,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170414 : Forces 14 118 15 [1,6,12,11,14,4,0,8,9,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step170415 : Forces 14 118 15 [1,6,12,11,0,4,14,8,9,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step170416 : Forces 14 118 15 [1,6,12,11,0,4,0,8,9,14,10,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step154254 : Forces 14 118 14 [1,6,12,11,0,4,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170414⟩, True.intro⟩, step170415⟩, True.intro⟩, True.intro⟩, step170416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120259 : Forces 14 118 13 [1,6,12,11,0,4,0,8,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154254
  decide +kernel

theorem step170417 : Forces 14 118 15 [1,6,0,11,12,4,0,8,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step186631 : Forces 14 118 19 [1,6,14,11,12,4,0,8,9,0,10,3,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186808 : Forces 14 118 20 [1,6,14,11,12,4,18,8,9,0,10,3,2] [19] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186809 : Forces 14 118 20 [1,6,14,11,12,4,18,8,9,19,10,3,2] [] Required := by
  refine collision 4 7 9 13 34 ?_
  decide +kernel

theorem step186632 : Forces 14 118 19 [1,6,14,11,12,4,18,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step186808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186633 : Forces 14 118 19 [1,6,14,11,12,4,0,8,9,18,10,3,2] [] Required := by
  refine collision 1 4 9 12 31 ?_
  decide +kernel

theorem step186034 : Forces 14 118 18 [1,6,14,11,12,4,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step186631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186632⟩, True.intro⟩, True.intro⟩, step186633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184030 : Forces 14 118 17 [1,6,14,11,12,4,0,8,9,0,10,3,2] [] Required := by
  refine advance 7 9 ?_ step186034
  decide +kernel

theorem step179017 : Forces 14 118 16 [1,6,14,11,12,4,0,8,9,0,10,3,2] [] Required := by
  refine advance 4 6 ?_ step184030
  decide +kernel

theorem step170418 : Forces 14 118 15 [1,6,14,11,12,4,0,8,9,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179017
  decide +kernel

theorem step170419 : Forces 14 118 15 [1,6,0,11,12,4,14,8,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step170420 : Forces 14 118 15 [1,6,0,11,12,4,0,8,9,14,10,3,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step154255 : Forces 14 118 14 [1,6,0,11,12,4,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170419⟩, True.intro⟩, True.intro⟩, step170420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120260 : Forces 14 118 13 [1,6,0,11,12,4,0,8,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154255
  decide +kernel

theorem step120261 : Forces 14 118 13 [1,6,0,11,0,4,12,8,9,0,10,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x365a9229481e314824418820c2),(556,p 0xa528314a1c318818c2),(1666,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step120262 : Forces 14 118 13 [1,6,0,11,0,4,0,8,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73187 : Forces 14 118 12 [1,6,0,11,0,4,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step120258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120259⟩, True.intro⟩, step120260⟩, True.intro⟩, step120261⟩, True.intro⟩, True.intro⟩, step120262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73188 : Forces 14 118 12 [1,6,0,0,11,4,0,8,9,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73189 : Forces 14 118 12 [1,6,0,0,0,4,11,8,9,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step73190 : Forces 14 118 12 [1,6,0,0,0,4,0,8,9,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38554 : Forces 14 118 11 [1,6,0,0,0,4,0,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step73185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73186⟩, step73187⟩, step73188⟩, True.intro⟩, step73189⟩, True.intro⟩, True.intro⟩, step73190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20734 : Forces 14 118 10 [1,6,0,0,0,4,0,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38549⟩, step38550⟩, step38551⟩, True.intro⟩, step38552⟩, True.intro⟩, True.intro⟩, step38553⟩, step38554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38555 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step73191 : Forces 14 118 12 [1,6,10,0,0,4,0,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step120263 : Forces 14 118 13 [1,6,10,11,0,4,0,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120264 : Forces 14 118 13 [1,6,10,11,12,4,0,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120265 : Forces 14 118 13 [1,6,10,11,0,4,12,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step120266 : Forces 14 118 13 [1,6,10,11,0,4,0,8,12,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step120267 : Forces 14 118 13 [1,6,10,11,0,4,0,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73192 : Forces 14 118 12 [1,6,10,11,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120264⟩, True.intro⟩, step120265⟩, True.intro⟩, step120266⟩, True.intro⟩, step120267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120268 : Forces 14 118 13 [1,6,10,0,11,4,0,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120269 : Forces 14 118 13 [1,6,10,12,11,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step120270 : Forces 14 118 13 [1,6,10,0,11,4,12,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step154256 : Forces 14 118 14 [1,6,10,0,11,4,0,8,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154257 : Forces 14 118 14 [1,6,10,13,11,4,0,8,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step154258 : Forces 14 118 14 [1,6,10,0,11,4,13,8,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154259 : Forces 14 118 14 [1,6,10,0,11,4,0,8,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120271 : Forces 14 118 13 [1,6,10,0,11,4,0,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step154256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154257⟩, True.intro⟩, True.intro⟩, step154258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120272 : Forces 14 118 13 [1,6,10,0,11,4,0,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73193 : Forces 14 118 12 [1,6,10,0,11,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120269⟩, True.intro⟩, True.intro⟩, step120270⟩, True.intro⟩, step120271⟩, True.intro⟩, step120272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120273 : Forces 14 118 13 [1,6,10,0,0,4,11,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154260 : Forces 14 118 14 [1,6,10,12,0,4,11,8,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step154261 : Forces 14 118 14 [1,6,10,12,13,4,11,8,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step154262 : Forces 14 118 14 [1,6,10,12,0,4,11,8,13,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step154263 : Forces 14 118 14 [1,6,10,12,0,4,11,8,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120274 : Forces 14 118 13 [1,6,10,12,0,4,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154262⟩, True.intro⟩, step154263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120275 : Forces 14 118 13 [1,6,10,0,12,4,11,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step154264 : Forces 14 118 14 [1,6,10,0,0,4,11,8,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154265 : Forces 14 118 14 [1,6,10,13,0,4,11,8,12,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step154266 : Forces 14 118 14 [1,6,10,0,13,4,11,8,12,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154267 : Forces 14 118 14 [1,6,10,0,0,4,11,8,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120276 : Forces 14 118 13 [1,6,10,0,0,4,11,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step154264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154265⟩, step154266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120277 : Forces 14 118 13 [1,6,10,0,0,4,11,8,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73194 : Forces 14 118 12 [1,6,10,0,0,4,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120274⟩, step120275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120276⟩, True.intro⟩, step120277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120278 : Forces 14 118 13 [1,6,10,0,0,4,0,8,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step120279 : Forces 14 118 13 [1,6,10,12,0,4,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step120280 : Forces 14 118 13 [1,6,10,0,12,4,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step120281 : Forces 14 118 13 [1,6,10,0,0,4,12,8,11,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120282 : Forces 14 118 13 [1,6,10,0,0,4,0,8,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step73195 : Forces 14 118 12 [1,6,10,0,0,4,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step120278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120279⟩, step120280⟩, True.intro⟩, step120281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73196 : Forces 14 118 12 [1,6,10,0,0,4,0,8,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38556 : Forces 14 118 11 [1,6,10,0,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73192⟩, step73193⟩, True.intro⟩, step73194⟩, True.intro⟩, step73195⟩, True.intro⟩, step73196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73197 : Forces 14 118 12 [1,6,0,10,0,4,0,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step120283 : Forces 14 118 13 [1,6,11,10,0,4,0,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step120284 : Forces 14 118 13 [1,6,11,10,12,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step154268 : Forces 14 118 14 [1,6,11,10,0,4,12,8,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step154269 : Forces 14 118 14 [1,6,11,10,13,4,12,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154270 : Forces 14 118 14 [1,6,11,10,0,4,12,8,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step154271 : Forces 14 118 14 [1,6,11,10,0,4,12,8,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120285 : Forces 14 118 13 [1,6,11,10,0,4,12,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154270⟩, True.intro⟩, step154271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120286 : Forces 14 118 13 [1,6,11,10,0,4,0,8,12,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step120287 : Forces 14 118 13 [1,6,11,10,0,4,0,8,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73198 : Forces 14 118 12 [1,6,11,10,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120284⟩, True.intro⟩, step120285⟩, True.intro⟩, step120286⟩, True.intro⟩, step120287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73199 : Forces 14 118 12 [1,6,0,10,11,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step120288 : Forces 14 118 13 [1,6,0,10,0,4,11,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step120289 : Forces 14 118 13 [1,6,12,10,0,4,11,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120290 : Forces 14 118 13 [1,6,0,10,12,4,11,8,0,9,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120291 : Forces 14 118 13 [1,6,0,10,0,4,11,8,12,9,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120292 : Forces 14 118 13 [1,6,0,10,0,4,11,8,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73200 : Forces 14 118 12 [1,6,0,10,0,4,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120289⟩, True.intro⟩, step120290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120291⟩, True.intro⟩, step120292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120293 : Forces 14 118 13 [1,6,0,10,0,4,0,8,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120294 : Forces 14 118 13 [1,6,12,10,0,4,0,8,11,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step120295 : Forces 14 118 13 [1,6,0,10,12,4,0,8,11,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step120296 : Forces 14 118 13 [1,6,0,10,0,4,12,8,11,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step120297 : Forces 14 118 13 [1,6,0,10,0,4,0,8,11,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73201 : Forces 14 118 12 [1,6,0,10,0,4,0,8,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step120293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120294⟩, True.intro⟩, step120295⟩, True.intro⟩, step120296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73202 : Forces 14 118 12 [1,6,0,10,0,4,0,8,0,9,11,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38557 : Forces 14 118 11 [1,6,0,10,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73198⟩, True.intro⟩, step73199⟩, True.intro⟩, step73200⟩, True.intro⟩, step73201⟩, True.intro⟩, step73202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73203 : Forces 14 118 12 [1,6,0,0,10,4,0,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step120298 : Forces 14 118 13 [1,6,11,0,10,4,0,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step120299 : Forces 14 118 13 [1,6,11,12,10,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step154272 : Forces 14 118 14 [1,6,11,0,10,4,12,8,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step154273 : Forces 14 118 14 [1,6,11,13,10,4,12,8,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step179018 : Forces 14 118 16 [1,6,11,0,10,4,12,8,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179019 : Forces 14 118 16 [1,6,11,15,10,4,12,8,13,9,0,3,2] [] Required := by
  refine collision 1 5 6 10 42 ?_
  decide +kernel

theorem step179020 : Forces 14 118 16 [1,6,11,0,10,4,12,8,13,9,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step170421 : Forces 14 118 15 [1,6,11,0,10,4,12,8,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step179018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154274 : Forces 14 118 14 [1,6,11,0,10,4,12,8,13,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170421
  decide +kernel

theorem step154275 : Forces 14 118 14 [1,6,11,0,10,4,12,8,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120300 : Forces 14 118 13 [1,6,11,0,10,4,12,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step154272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154274⟩, True.intro⟩, step154275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154276 : Forces 14 118 14 [1,6,11,0,10,4,0,8,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154277 : Forces 14 118 14 [1,6,11,13,10,4,0,8,12,9,0,3,2] [] Required := by
  refine priced 10002 [(755,p 0x1b356a1ab48d5a0a94730939439c8),(188,p 0x1b2d6a2239cc),(189,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step154278 : Forces 14 118 14 [1,6,11,0,10,4,13,8,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154279 : Forces 14 118 14 [1,6,11,0,10,4,0,8,12,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120301 : Forces 14 118 13 [1,6,11,0,10,4,0,8,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step154276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154277⟩, True.intro⟩, True.intro⟩, step154278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120302 : Forces 14 118 13 [1,6,11,0,10,4,0,8,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step73204 : Forces 14 118 12 [1,6,11,0,10,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120299⟩, True.intro⟩, True.intro⟩, step120300⟩, True.intro⟩, step120301⟩, True.intro⟩, step120302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73205 : Forces 14 118 12 [1,6,0,11,10,4,0,8,0,9,0,3,2] [] Required := by
  refine priced 102 [(2,p 0x366ad46cd4a0a94730939441c83c618830c2),(3,p 0x366ad46cd4a0a94730939441c834618830c2),(6,p 0x1b356a2a525044839839ca24418820c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step120303 : Forces 14 118 13 [1,6,0,0,10,4,11,8,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step120304 : Forces 14 118 13 [1,6,12,0,10,4,11,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step120305 : Forces 14 118 13 [1,6,0,12,10,4,11,8,0,9,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0xd9ab51b352814938a4984a4a3c618830c2),(271,p 0x6cd5a8b94940949c4a4c24418820c2),(810,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step120306 : Forces 14 118 13 [1,6,0,0,10,4,11,8,12,9,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x366ad435691ab4113c618830c2),(555,p 0xd9ab50d1c318818c2)] ?_
  decide +kernel

theorem step120307 : Forces 14 118 13 [1,6,0,0,10,4,11,8,0,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73206 : Forces 14 118 12 [1,6,0,0,10,4,11,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step120303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120304⟩, step120305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120306⟩, True.intro⟩, step120307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73207 : Forces 14 118 12 [1,6,0,0,10,4,0,8,11,9,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad435691ab41528e612728f34618830c2),(416,p 0x366ad435691ab41528e612728f34518828c2)] ?_
  decide +kernel

theorem step73208 : Forces 14 118 12 [1,6,0,0,10,4,0,8,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38558 : Forces 14 118 11 [1,6,0,0,10,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73204⟩, step73205⟩, True.intro⟩, True.intro⟩, step73206⟩, True.intro⟩, step73207⟩, True.intro⟩, step73208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38559 : Forces 14 118 11 [1,6,0,0,0,4,10,8,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step73209 : Forces 14 118 12 [1,6,0,0,0,4,0,8,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73210 : Forces 14 118 12 [1,6,11,0,0,4,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step120308 : Forces 14 118 13 [1,6,0,11,0,4,0,8,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step120309 : Forces 14 118 13 [1,6,12,11,0,4,0,8,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step120310 : Forces 14 118 13 [1,6,0,11,12,4,0,8,10,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step120311 : Forces 14 118 13 [1,6,0,11,0,4,12,8,10,9,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd5a86ad2356826414834618830c2),(1000,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step120312 : Forces 14 118 13 [1,6,0,11,0,4,0,8,10,9,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73211 : Forces 14 118 12 [1,6,0,11,0,4,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step120308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120309⟩, True.intro⟩, step120310⟩, True.intro⟩, step120311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73212 : Forces 14 118 12 [1,6,0,0,11,4,0,8,10,9,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step73213 : Forces 14 118 12 [1,6,0,0,0,4,11,8,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73214 : Forces 14 118 12 [1,6,0,0,0,4,0,8,10,9,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step38560 : Forces 14 118 11 [1,6,0,0,0,4,0,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step73209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73210⟩, step73211⟩, step73212⟩, True.intro⟩, step73213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38561 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,9,10,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20735 : Forces 14 118 10 [1,6,0,0,0,4,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38556⟩, step38557⟩, step38558⟩, True.intro⟩, step38559⟩, True.intro⟩, step38560⟩, True.intro⟩, step38561⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
