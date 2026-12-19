import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12597 : Forces 14 118 10 [1,5,0,0,0,2,0,8,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23579 : Forces 14 118 11 [1,5,9,0,0,2,0,8,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step23580 : Forces 14 118 11 [1,5,9,10,0,2,0,8,0,0,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xdb6a94941320e61e3148),(333,p 0xdb6a94941120e61a3148),(1000,p 0xdaaa92941120e61a3148),(333,p 0xdaaa92940f1ce61a3148)] ?_
  decide +kernel

theorem step23581 : Forces 14 118 11 [1,5,9,0,10,2,0,8,0,0,0,4,3] [] Required := by
  refine priced 10006 [(556,p 0x6db6cd4a0a94730939488e41862083102),(555,p 0xcaa4a523c73982108),(1111,p 0x32a92948739c2108)] ?_
  decide +kernel

theorem step23582 : Forces 14 118 11 [1,5,9,0,0,2,10,8,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x36daa525025271e68841842082102),(476,p 0x1b55325281a2108),(952,p 0x1525291a2108)] ?_
  decide +kernel

theorem step44236 : Forces 14 118 12 [1,5,9,0,0,2,0,8,10,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step44237 : Forces 14 118 12 [1,5,9,11,0,2,0,8,10,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x6d9294914a41120e61a3148),(1,p 0x36a94a49120e61a3148)] ?_
  decide +kernel

theorem step44238 : Forces 14 118 12 [1,5,9,0,11,2,0,8,10,0,0,4,3] [] Required := by
  refine priced 9998 [(571,p 0x36d9aa48d520a94730939478c41862083102),(143,p 0x36d96a48a520992730839478c41862083102),(286,p 0xdaa52924473982108),(143,p 0x3652944473982108),(286,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step44239 : Forces 14 118 12 [1,5,9,0,0,2,11,8,10,0,0,4,3] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e29462688c41862083102),(555,p 0xdb6529229481e68841842082102),(278,p 0xdb2529229481e68841842082102),(556,p 0x6d529491a2908)] ?_
  decide +kernel

theorem step44240 : Forces 14 118 12 [1,5,9,0,0,2,0,8,10,11,0,4,3] [] Required := by
  refine priced 10003 [(471,p 0x366ad435691ab41528e62678c41862083102),(235,p 0x1b356a18b49324e61e68a41842082102),(353,p 0xd9ab51324e61e68841842082102),(117,p 0x1ab58f1ce61a2108)] ?_
  decide +kernel

theorem step44241 : Forces 14 118 12 [1,5,9,0,0,2,0,8,10,0,11,4,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step23583 : Forces 14 118 11 [1,5,9,0,0,2,0,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step44236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44237⟩, step44238⟩, True.intro⟩, step44239⟩, True.intro⟩, True.intro⟩, step44240⟩, step44241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44242 : Forces 14 118 12 [1,5,9,0,0,2,0,8,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44243 : Forces 14 118 12 [1,5,9,11,0,2,0,8,0,10,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step44244 : Forces 14 118 12 [1,5,9,0,11,2,0,8,0,10,0,4,3] [] Required := by
  refine priced 10004 [(179,p 0x366ad46cd4a0a94730939478c41862083102),(357,p 0x366ad46cc4a0a94730939478c41862083102),(357,p 0x366ad454a4a0890730739468841842082102),(893,p 0xc5ac4a523c73982108)] ?_
  decide +kernel

theorem step44245 : Forces 14 118 12 [1,5,9,0,0,2,11,8,0,10,0,4,3] [] Required := by
  refine priced 10002 [(571,p 0x366ad454a4a04a4e25262268a41842082102),(858,p 0x1b356a2a525025271e68841842082102),(285,p 0x1ab59525281a2108),(286,p 0x16b59525281a2108),(286,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step44246 : Forces 14 118 12 [1,5,9,0,0,2,0,8,11,10,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44247 : Forces 14 118 12 [1,5,9,0,0,2,0,8,0,10,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23584 : Forces 14 118 11 [1,5,9,0,0,2,0,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44243⟩, step44244⟩, True.intro⟩, step44245⟩, True.intro⟩, step44246⟩, True.intro⟩, step44247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23585 : Forces 14 118 11 [1,5,9,0,0,2,0,8,0,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12598 : Forces 14 118 10 [1,5,9,0,0,2,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23580⟩, step23581⟩, True.intro⟩, step23582⟩, True.intro⟩, step23583⟩, step23584⟩, step23585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23586 : Forces 14 118 11 [1,5,0,9,0,2,0,8,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23587 : Forces 14 118 11 [1,5,10,9,0,2,0,8,0,0,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xdb6a94941320e61e3148),(333,p 0xdb6a94941120e61a3148),(1000,p 0xdaaa92941120e61a3148),(333,p 0xdaaa92940f1ce61a3148)] ?_
  decide +kernel

theorem step23588 : Forces 14 118 11 [1,5,0,9,10,2,0,8,0,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x6db6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23589 : Forces 14 118 11 [1,5,0,9,0,2,10,8,0,0,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x6db5ca4a04a4e25261e39482c418820c2)] ?_
  decide +kernel

theorem step44248 : Forces 14 118 12 [1,5,0,9,0,2,0,8,10,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44249 : Forces 14 118 12 [1,5,11,9,0,2,0,8,10,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x6d9294914a41120e61a3148),(1,p 0x36a94a49120e61a3148)] ?_
  decide +kernel

theorem step44250 : Forces 14 118 12 [1,5,0,9,11,2,0,8,10,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step44251 : Forces 14 118 12 [1,5,0,9,0,2,11,8,10,0,0,4,3] [] Required := by
  refine priced 10006 [(179,p 0x36d9aa48b520528e29462641483c618830c2),(535,p 0xdb6629229481e394824418820c2),(357,p 0xdb65a9229481e394824418820c2),(358,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step44252 : Forces 14 118 12 [1,5,0,9,0,2,0,8,10,11,0,4,3] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step44253 : Forces 14 118 12 [1,5,0,9,0,2,0,8,10,0,11,4,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step23590 : Forces 14 118 11 [1,5,0,9,0,2,0,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step44248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44249⟩, True.intro⟩, step44250⟩, True.intro⟩, step44251⟩, True.intro⟩, True.intro⟩, step44252⟩, step44253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23591 : Forces 14 118 11 [1,5,0,9,0,2,0,8,0,10,0,4,3] [] Required := by
  refine priced 10003 [(108,p 0x6cd5a8d9a941528e626414834618830c2),(161,p 0x6cd5a8d96941528e622414834618830c2),(161,p 0x6cd5a8d96941524e622394834618830c2),(645,p 0x6cd5a8b94941320e61e314824418820c2),(162,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step44254 : Forces 14 118 12 [1,5,0,9,0,2,0,8,0,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44255 : Forces 14 118 12 [1,5,11,9,0,2,0,8,0,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44256 : Forces 14 118 12 [1,5,0,9,11,2,0,8,0,0,10,4,3] [] Required := by
  refine priced 10004 [(556,p 0x1b6cd4a0a92730939441c834618830c2),(555,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44257 : Forces 14 118 12 [1,5,0,9,0,2,11,8,0,0,10,4,3] [] Required := by
  refine priced 10003 [(278,p 0x1b6cd4a05a4e292626414834618830c2),(278,p 0x1b5ca4a04a4e252622314824418820c2),(277,p 0xdaa525025271e314824418820c2),(556,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step83161 : Forces 14 118 13 [1,5,0,9,0,2,0,8,11,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83162 : Forces 14 118 13 [1,5,12,9,0,2,0,8,11,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83163 : Forces 14 118 13 [1,5,0,9,12,2,0,8,11,0,10,4,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step83164 : Forces 14 118 13 [1,5,0,9,0,2,12,8,11,0,10,4,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step83165 : Forces 14 118 13 [1,5,0,9,0,2,0,8,11,12,10,4,3] [] Required := by
  refine priced 10003 [(185,p 0x1528e626414834618830c2),(371,p 0x1528e622394834618830c2),(370,p 0x1324e61e314824418820c2),(185,p 0x1320e61a294824418820c2)] ?_
  decide +kernel

theorem step44258 : Forces 14 118 12 [1,5,0,9,0,2,0,8,11,0,10,4,3] [] Required := by
  refine splitGap ?_ step83161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83162⟩, True.intro⟩, step83163⟩, True.intro⟩, step83164⟩, True.intro⟩, True.intro⟩, step83165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44259 : Forces 14 118 12 [1,5,0,9,0,2,0,8,0,11,10,4,3] [] Required := by
  refine priced 10002 [(208,p 0xd96941324e622394824418820c2),(1459,p 0xb94941120e61e314824418820c2),(416,p 0x4a523c7398314a),(209,p 0x94a4314a)] ?_
  decide +kernel

theorem step23592 : Forces 14 118 11 [1,5,0,9,0,2,0,8,0,0,10,4,3] [] Required := by
  refine splitGap ?_ step44254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44255⟩, True.intro⟩, step44256⟩, True.intro⟩, step44257⟩, True.intro⟩, step44258⟩, step44259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12599 : Forces 14 118 10 [1,5,0,9,0,2,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23587⟩, True.intro⟩, step23588⟩, True.intro⟩, step23589⟩, True.intro⟩, step23590⟩, step23591⟩, step23592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12600 : Forces 14 118 10 [1,5,0,0,9,2,0,8,0,0,0,4,3] [] Required := by
  refine priced 10001 [(109,p 0xdb6d9a941528e61272913c618830c2),(349,p 0xdb6d9a941528e612729134618830c2),(108,p 0xdb6d98941528e612729134618830c2),(44,p 0xdb6d96941324e610728f34618830c2),(218,p 0xdb6a92941120e60e728d24318818c2),(523,p 0x1b5494a478e73091c318818c2),(130,p 0xa52818c6)] ?_
  decide +kernel

theorem step12601 : Forces 14 118 10 [1,5,0,0,0,2,9,8,0,0,0,4,3] [] Required := by
  refine priced 9998 [(235,p 0xdb6d9a940d49c624c55344818838c2),(824,p 0x6db54a4a04a4e3cd24418820c2),(353,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step23593 : Forces 14 118 11 [1,5,0,0,0,2,0,8,9,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step44260 : Forces 14 118 12 [1,5,10,0,0,2,0,8,9,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step44261 : Forces 14 118 12 [1,5,10,11,0,2,0,8,9,0,0,4,3] [] Required := by
  refine priced 10000 [(294,p 0x36d9aa48d520a9473131ca40c51862883142),(588,p 0xdb65a9229482649cc3c62902946),(589,p 0x36b94a49120e61a3148)] ?_
  decide +kernel

theorem step44262 : Forces 14 118 12 [1,5,10,0,11,2,0,8,9,0,0,4,3] [] Required := by
  refine priced 9998 [(571,p 0x36d9aa48d520a94730939478c41862083102),(143,p 0x36d96a48a520992730839478c41862083102),(286,p 0xdaa52924473982108),(143,p 0x3652944473982108),(286,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step44263 : Forces 14 118 12 [1,5,10,0,0,2,11,8,9,0,0,4,3] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e29462688c41862083102),(555,p 0xdb6529229481e68841842082102),(278,p 0xdb2529229481e68841842082102),(556,p 0x6d529491a2908)] ?_
  decide +kernel

theorem step44264 : Forces 14 118 12 [1,5,10,0,0,2,0,8,9,11,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44265 : Forces 14 118 12 [1,5,10,0,0,2,0,8,9,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23594 : Forces 14 118 11 [1,5,10,0,0,2,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step44260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44261⟩, step44262⟩, True.intro⟩, step44263⟩, True.intro⟩, True.intro⟩, step44264⟩, step44265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44266 : Forces 14 118 12 [1,5,0,10,0,2,0,8,9,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44267 : Forces 14 118 12 [1,5,11,10,0,2,0,8,9,0,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step44268 : Forces 14 118 12 [1,5,0,10,11,2,0,8,9,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step44269 : Forces 14 118 12 [1,5,0,10,0,2,11,8,9,0,0,4,3] [] Required := by
  refine priced 10006 [(179,p 0x36d9aa48b520528e29462641483c618830c2),(535,p 0xdb6629229481e394824418820c2),(357,p 0xdb65a9229481e394824418820c2),(358,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step44270 : Forces 14 118 12 [1,5,0,10,0,2,0,8,9,11,0,4,3] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83166 : Forces 14 118 13 [1,5,0,10,0,2,0,8,9,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83167 : Forces 14 118 13 [1,5,12,10,0,2,0,8,9,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83168 : Forces 14 118 13 [1,5,0,10,12,2,0,8,9,0,11,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83169 : Forces 14 118 13 [1,5,0,10,0,2,12,8,9,0,11,4,3] [] Required := by
  refine priced 10002 [(357,p 0xd9aa48c520528e294626414834618830c2),(833,p 0x325a9229481e314824418820c2),(120,p 0x1729491a314824418820c2)] ?_
  decide +kernel

theorem step83170 : Forces 14 118 13 [1,5,0,10,0,2,0,8,9,12,11,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44271 : Forces 14 118 12 [1,5,0,10,0,2,0,8,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step83166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83167⟩, True.intro⟩, step83168⟩, True.intro⟩, step83169⟩, True.intro⟩, True.intro⟩, step83170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23595 : Forces 14 118 11 [1,5,0,10,0,2,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step44266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44267⟩, True.intro⟩, step44268⟩, True.intro⟩, step44269⟩, True.intro⟩, True.intro⟩, step44270⟩, step44271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23596 : Forces 14 118 11 [1,5,0,0,10,2,0,8,9,0,0,4,3] [] Required := by
  refine priced 10003 [(235,p 0x6db35491aa41528e612729134618830c2),(236,p 0x6db354918a41528e612729134618830c2),(235,p 0x6db354918a41524e612728d34618830c2),(78,p 0x36c94a48a52088e730b1c318818c2),(432,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step23597 : Forces 14 118 11 [1,5,0,0,0,2,10,8,9,0,0,4,3] [] Required := by
  refine priced 10002 [(143,p 0x6db35491aa40b51c528c4d33c618830c2),(143,p 0x6db354916a40a51c528c4cf2c518828c2),(785,p 0x1b6ca52452903cd24418820c2),(72,p 0x1b5ca52452903cd24418820c2),(571,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step23598 : Forces 14 118 11 [1,5,0,0,0,2,0,8,9,10,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23599 : Forces 14 118 11 [1,5,0,0,0,2,0,8,9,0,10,4,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step12602 : Forces 14 118 10 [1,5,0,0,0,2,0,8,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step23593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23594⟩, step23595⟩, step23596⟩, True.intro⟩, step23597⟩, True.intro⟩, True.intro⟩, step23598⟩, step23599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23600 : Forces 14 118 11 [1,5,0,0,0,2,0,8,0,9,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step44272 : Forces 14 118 12 [1,5,10,0,0,2,0,8,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step44273 : Forces 14 118 12 [1,5,10,11,0,2,0,8,0,9,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step83171 : Forces 14 118 13 [1,5,10,0,11,2,0,8,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83172 : Forces 14 118 13 [1,5,10,12,11,2,0,8,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83173 : Forces 14 118 13 [1,5,10,0,11,2,12,8,0,9,0,4,3] [] Required := by
  refine priced 10002 [(323,p 0x1b356a366250292714930949478c41862083102),(967,p 0x6cd5a8a94940949c68841842082102),(645,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step83174 : Forces 14 118 13 [1,5,10,0,11,2,0,8,12,9,0,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83175 : Forces 14 118 13 [1,5,10,0,11,2,0,8,0,9,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44274 : Forces 14 118 12 [1,5,10,0,11,2,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83172⟩, True.intro⟩, True.intro⟩, step83173⟩, True.intro⟩, step83174⟩, True.intro⟩, step83175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44275 : Forces 14 118 12 [1,5,10,0,0,2,11,8,0,9,0,4,3] [] Required := by
  refine priced 10002 [(571,p 0x366ad454a4a04a4e25262268a41842082102),(858,p 0x1b356a2a525025271e68841842082102),(285,p 0x1ab59525281a2108),(286,p 0x16b59525281a2108),(286,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step44276 : Forces 14 118 12 [1,5,10,0,0,2,0,8,11,9,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44277 : Forces 14 118 12 [1,5,10,0,0,2,0,8,0,9,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23601 : Forces 14 118 11 [1,5,10,0,0,2,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44273⟩, step44274⟩, True.intro⟩, step44275⟩, True.intro⟩, step44276⟩, True.intro⟩, step44277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23602 : Forces 14 118 11 [1,5,0,10,0,2,0,8,0,9,0,4,3] [] Required := by
  refine priced 10003 [(108,p 0x6cd5a8d9a941528e626414834618830c2),(161,p 0x6cd5a8d96941528e622414834618830c2),(161,p 0x6cd5a8d96941524e622394834618830c2),(645,p 0x6cd5a8b94941320e61e314824418820c2),(162,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step23603 : Forces 14 118 11 [1,5,0,0,10,2,0,8,0,9,0,4,3] [] Required := by
  refine priced 10005 [(556,p 0x6cd5a8d9a941528e612729134618830c2),(555,p 0x6cd5a8a92941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step23604 : Forces 14 118 11 [1,5,0,0,0,2,10,8,0,9,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23605 : Forces 14 118 11 [1,5,0,0,0,2,0,8,10,9,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23606 : Forces 14 118 11 [1,5,0,0,0,2,0,8,0,9,10,4,3] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12603 : Forces 14 118 10 [1,5,0,0,0,2,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step23600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23601⟩, step23602⟩, step23603⟩, True.intro⟩, step23604⟩, True.intro⟩, step23605⟩, True.intro⟩, step23606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23607 : Forces 14 118 11 [1,5,0,0,0,2,0,8,0,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23608 : Forces 14 118 11 [1,5,10,0,0,2,0,8,0,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step44278 : Forces 14 118 12 [1,5,0,10,0,2,0,8,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44279 : Forces 14 118 12 [1,5,11,10,0,2,0,8,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44280 : Forces 14 118 12 [1,5,0,10,11,2,0,8,0,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44281 : Forces 14 118 12 [1,5,0,10,0,2,11,8,0,0,9,4,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step83176 : Forces 14 118 13 [1,5,0,10,0,2,0,8,11,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83177 : Forces 14 118 13 [1,5,12,10,0,2,0,8,11,0,9,4,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83178 : Forces 14 118 13 [1,5,0,10,12,2,0,8,11,0,9,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83179 : Forces 14 118 13 [1,5,0,10,0,2,12,8,11,0,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83180 : Forces 14 118 13 [1,5,0,10,0,2,0,8,11,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44282 : Forces 14 118 12 [1,5,0,10,0,2,0,8,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step83176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83177⟩, True.intro⟩, step83178⟩, True.intro⟩, step83179⟩, True.intro⟩, True.intro⟩, step83180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44283 : Forces 14 118 12 [1,5,0,10,0,2,0,8,0,11,9,4,3] [] Required := by
  refine priced 10002 [(208,p 0xd96941324e622394824418820c2),(1459,p 0xb94941120e61e314824418820c2),(416,p 0x4a523c7398314a),(209,p 0x94a4314a)] ?_
  decide +kernel

theorem step23609 : Forces 14 118 11 [1,5,0,10,0,2,0,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44279⟩, True.intro⟩, step44280⟩, True.intro⟩, step44281⟩, True.intro⟩, step44282⟩, step44283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23610 : Forces 14 118 11 [1,5,0,0,10,2,0,8,0,0,9,4,3] [] Required := by
  refine priced 10006 [(338,p 0x36d9a941528e612729134618830c2),(203,p 0x36d98941324e612729134618830c2),(67,p 0x36a92941120e60e728d24318818c2),(338,p 0x32a92941120e60e728d24318818c2),(68,p 0x195494a0890730d24318818c2),(540,p 0x174c94a078e73091c318818c2)] ?_
  decide +kernel

theorem step23611 : Forces 14 118 11 [1,5,0,0,0,2,10,8,0,0,9,4,3] [] Required := by
  refine priced 9999 [(345,p 0x36b94940a49c4a4c44f2c518820c2),(345,p 0x36b94940a49c4a4c44f24418820c2),(344,p 0x36a94940949c4a4c44d24418820c2),(345,p 0x1b54a4a04a4e3cd24418820c2),(345,p 0xaa64a503491c318818c2)] ?_
  decide +kernel

theorem step44284 : Forces 14 118 12 [1,5,0,0,0,2,0,8,10,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step44285 : Forces 14 118 12 [1,5,11,0,0,2,0,8,10,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step83181 : Forces 14 118 13 [1,5,0,11,0,2,0,8,10,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83182 : Forces 14 118 13 [1,5,12,11,0,2,0,8,10,0,9,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step83183 : Forces 14 118 13 [1,5,0,11,12,2,0,8,10,0,9,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83184 : Forces 14 118 13 [1,5,0,11,0,2,12,8,10,0,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83185 : Forces 14 118 13 [1,5,0,11,0,2,0,8,10,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44286 : Forces 14 118 12 [1,5,0,11,0,2,0,8,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step83181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83182⟩, True.intro⟩, step83183⟩, True.intro⟩, step83184⟩, True.intro⟩, True.intro⟩, step83185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44287 : Forces 14 118 12 [1,5,0,0,11,2,0,8,10,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44288 : Forces 14 118 12 [1,5,0,0,0,2,11,8,10,0,9,4,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44289 : Forces 14 118 12 [1,5,0,0,0,2,0,8,10,11,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23612 : Forces 14 118 11 [1,5,0,0,0,2,0,8,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step44284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44285⟩, step44286⟩, step44287⟩, True.intro⟩, step44288⟩, True.intro⟩, True.intro⟩, step44289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23613 : Forces 14 118 11 [1,5,0,0,0,2,0,8,0,10,9,4,3] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12604 : Forces 14 118 10 [1,5,0,0,0,2,0,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step23607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23608⟩, step23609⟩, step23610⟩, True.intro⟩, step23611⟩, True.intro⟩, step23612⟩, step23613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5941 : Forces 14 118 9 [1,5,0,0,0,2,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12598⟩, step12599⟩, step12600⟩, True.intro⟩, step12601⟩, True.intro⟩, step12602⟩, step12603⟩, step12604⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
