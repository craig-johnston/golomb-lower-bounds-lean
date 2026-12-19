import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29220 : Forces 14 118 11 [1,3,8,0,0,6,0,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step29221 : Forces 14 118 11 [1,3,8,10,0,6,0,5,0,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step29222 : Forces 14 118 11 [1,3,8,0,10,6,0,5,0,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step29223 : Forces 14 118 11 [1,3,8,0,0,6,10,5,0,0,0,7,2] [] Required := by
  refine priced 10000 [(1064,p 0x36daa525025271e68841842082102),(425,p 0x1b5d525281e58841842082102),(213,p 0x1b55525281a2108),(638,p 0x1755525281a2108),(213,p 0x1755325281a2108),(426,p 0x5d525291a2108)] ?_
  decide +kernel

theorem step29224 : Forces 14 118 11 [1,3,8,0,0,6,0,5,10,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step136326 : Forces 14 118 14 [1,3,8,0,0,6,0,5,0,10,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step136327 : Forces 14 118 14 [1,3,8,13,0,6,0,5,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282241cc3c62902946),(1,p 0x6cb5a8a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step162775 : Forces 14 118 15 [1,3,8,0,13,6,0,5,0,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step162776 : Forces 14 118 15 [1,3,8,14,13,6,0,5,0,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51529282241cc)] ?_
  decide +kernel

theorem step162777 : Forces 14 118 15 [1,3,8,0,13,6,14,5,0,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step162778 : Forces 14 118 15 [1,3,8,0,13,6,0,5,14,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step174534 : Forces 14 118 16 [1,3,8,0,13,6,0,5,0,10,14,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174535 : Forces 14 118 16 [1,3,8,15,13,6,0,5,0,10,14,7,2] [] Required := by
  refine collision 2 4 10 13 23 ?_
  decide +kernel

theorem step174536 : Forces 14 118 16 [1,3,8,0,13,6,15,5,0,10,14,7,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step181264 : Forces 14 118 17 [1,3,8,0,13,6,0,5,15,10,14,7,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step181265 : Forces 14 118 17 [1,3,8,16,13,6,0,5,15,10,14,7,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step181266 : Forces 14 118 17 [1,3,8,0,13,6,16,5,15,10,14,7,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step174537 : Forces 14 118 16 [1,3,8,0,13,6,0,5,15,10,14,7,2] [] Required := by
  refine splitGap ?_ step181264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181265⟩, True.intro⟩, True.intro⟩, step181266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162779 : Forces 14 118 15 [1,3,8,0,13,6,0,5,0,10,14,7,2] [] Required := by
  refine splitGap ?_ step174534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174535⟩, True.intro⟩, True.intro⟩, step174536⟩, True.intro⟩, step174537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136328 : Forces 14 118 14 [1,3,8,0,13,6,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step162775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162776⟩, True.intro⟩, True.intro⟩, step162777⟩, True.intro⟩, step162778⟩, True.intro⟩, step162779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136329 : Forces 14 118 14 [1,3,8,0,0,6,13,5,0,10,0,7,2] [] Required := by
  refine priced 10001 [(1667,p 0xd96b51525281a48841842082102),(1666,p 0x16b59325281a2108),(1667,p 0x5ad625291a2108)] ?_
  decide +kernel

theorem step162780 : Forces 14 118 15 [1,3,8,0,0,6,0,5,13,10,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step162781 : Forces 14 118 15 [1,3,8,14,0,6,0,5,13,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step174538 : Forces 14 118 16 [1,3,8,0,14,6,0,5,13,10,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step174539 : Forces 14 118 16 [1,3,8,15,14,6,0,5,13,10,0,7,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step174540 : Forces 14 118 16 [1,3,8,0,14,6,15,5,13,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step181267 : Forces 14 118 17 [1,3,8,0,14,6,0,5,13,10,15,7,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step181268 : Forces 14 118 17 [1,3,8,16,14,6,0,5,13,10,15,7,2] [] Required := by
  refine collision 2 4 10 13 24 ?_
  decide +kernel

theorem step181269 : Forces 14 118 17 [1,3,8,0,14,6,16,5,13,10,15,7,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step174541 : Forces 14 118 16 [1,3,8,0,14,6,0,5,13,10,15,7,2] [] Required := by
  refine splitGap ?_ step181267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181268⟩, True.intro⟩, True.intro⟩, step181269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162782 : Forces 14 118 15 [1,3,8,0,14,6,0,5,13,10,0,7,2] [] Required := by
  refine splitGap ?_ step174538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174539⟩, True.intro⟩, True.intro⟩, step174540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162783 : Forces 14 118 15 [1,3,8,0,0,6,14,5,13,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a48841842082102)] ?_
  decide +kernel

theorem step162784 : Forces 14 118 15 [1,3,8,0,0,6,0,5,13,10,14,7,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step136330 : Forces 14 118 14 [1,3,8,0,0,6,0,5,13,10,0,7,2] [] Required := by
  refine splitGap ?_ step162780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162781⟩, step162782⟩, True.intro⟩, step162783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136331 : Forces 14 118 14 [1,3,8,0,0,6,0,5,0,10,13,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xa94941120e61a58841842082102),(1428,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step93581 : Forces 14 118 13 [1,3,8,0,0,6,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step136326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136327⟩, step136328⟩, True.intro⟩, step136329⟩, True.intro⟩, step136330⟩, True.intro⟩, step136331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53941 : Forces 14 118 12 [1,3,8,0,0,6,0,5,0,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step93581
  decide +kernel

theorem step29225 : Forces 14 118 11 [1,3,8,0,0,6,0,5,0,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step53941
  decide +kernel

theorem step29226 : Forces 14 118 11 [1,3,8,0,0,6,0,5,0,0,10,7,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step15651 : Forces 14 118 10 [1,3,8,0,0,6,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29221⟩, step29222⟩, True.intro⟩, step29223⟩, True.intro⟩, step29224⟩, step29225⟩, step29226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7579 : Forces 14 118 9 [1,3,8,0,0,6,0,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15651
  decide +kernel

theorem step29227 : Forces 14 118 11 [1,3,0,8,0,6,0,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step29228 : Forces 14 118 11 [1,3,10,8,0,6,0,5,0,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step29229 : Forces 14 118 11 [1,3,0,8,10,6,0,5,0,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x6db6cb4a0a92730939441c834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step29230 : Forces 14 118 11 [1,3,0,8,0,6,10,5,0,0,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(4,p 0x6db5ca4a04a4e252622394824418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x36baa525025271e314824418820c2)] ?_
  decide +kernel

theorem step53942 : Forces 14 118 12 [1,3,0,8,0,6,0,5,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step53943 : Forces 14 118 12 [1,3,11,8,0,6,0,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step53944 : Forces 14 118 12 [1,3,0,8,11,6,0,5,10,0,0,7,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step53945 : Forces 14 118 12 [1,3,0,8,0,6,11,5,10,0,0,7,2] [] Required := by
  refine priced 9996 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb6529229481e314824418820c2),(555,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step53946 : Forces 14 118 12 [1,3,0,8,0,6,0,5,10,11,0,7,2] [] Required := by
  refine priced 10002 [(461,p 0x366ad435691ab41728e626414834618830c2),(92,p 0x1b356a16b49324e61a31482c418820c2),(230,p 0x1b356a16b49320e61a31482c418820c2),(93,p 0x1b356a16b49320e61a314824418820c2),(276,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step93582 : Forces 14 118 13 [1,3,0,8,0,6,0,5,10,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93583 : Forces 14 118 13 [1,3,12,8,0,6,0,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step93584 : Forces 14 118 13 [1,3,0,8,12,6,0,5,10,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step93585 : Forces 14 118 13 [1,3,0,8,0,6,12,5,10,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step93586 : Forces 14 118 13 [1,3,0,8,0,6,0,5,10,12,11,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step53947 : Forces 14 118 12 [1,3,0,8,0,6,0,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step93582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93583⟩, True.intro⟩, step93584⟩, True.intro⟩, step93585⟩, True.intro⟩, True.intro⟩, step93586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29231 : Forces 14 118 11 [1,3,0,8,0,6,0,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step53942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53943⟩, True.intro⟩, step53944⟩, True.intro⟩, step53945⟩, True.intro⟩, True.intro⟩, step53946⟩, step53947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29232 : Forces 14 118 11 [1,3,0,8,0,6,0,5,0,10,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step53948 : Forces 14 118 12 [1,3,0,8,0,6,0,5,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step53949 : Forces 14 118 12 [1,3,11,8,0,6,0,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step53950 : Forces 14 118 12 [1,3,0,8,11,6,0,5,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step53951 : Forces 14 118 12 [1,3,0,8,0,6,11,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step93587 : Forces 14 118 13 [1,3,0,8,0,6,0,5,11,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93588 : Forces 14 118 13 [1,3,12,8,0,6,0,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step93589 : Forces 14 118 13 [1,3,0,8,12,6,0,5,11,0,10,7,2] [] Required := by
  refine priced 9998 [(727,p 0xd9aa48d520a92730939441c834618830c2),(182,p 0x1729492641cc2c418820c2)] ?_
  decide +kernel

theorem step93590 : Forces 14 118 13 [1,3,0,8,0,6,12,5,11,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93591 : Forces 14 118 13 [1,3,0,8,0,6,0,5,11,12,10,7,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step53952 : Forces 14 118 12 [1,3,0,8,0,6,0,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step93587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93588⟩, True.intro⟩, step93589⟩, True.intro⟩, step93590⟩, True.intro⟩, True.intro⟩, step93591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93592 : Forces 14 118 13 [1,3,0,8,0,6,0,5,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step93593 : Forces 14 118 13 [1,3,12,8,0,6,0,5,0,11,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1529282641cc3c62902946),(666,p 0xa94941320e61e3148),(667,p 0xa9494111ce61a3148)] ?_
  decide +kernel

theorem step93594 : Forces 14 118 13 [1,3,0,8,12,6,0,5,0,11,10,7,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd4a0a94730939441c834618830c2),(151,p 0x2a52504c839841ca24418820c2),(606,p 0x2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step93595 : Forces 14 118 13 [1,3,0,8,0,6,12,5,0,11,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93596 : Forces 14 118 13 [1,3,0,8,0,6,0,5,12,11,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53953 : Forces 14 118 12 [1,3,0,8,0,6,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step93592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93593⟩, True.intro⟩, step93594⟩, True.intro⟩, step93595⟩, True.intro⟩, step93596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29233 : Forces 14 118 11 [1,3,0,8,0,6,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step53948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53949⟩, True.intro⟩, step53950⟩, True.intro⟩, step53951⟩, True.intro⟩, step53952⟩, step53953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15652 : Forces 14 118 10 [1,3,0,8,0,6,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29228⟩, True.intro⟩, step29229⟩, True.intro⟩, step29230⟩, True.intro⟩, step29231⟩, step29232⟩, step29233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7580 : Forces 14 118 9 [1,3,0,8,0,6,0,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15652
  decide +kernel

theorem step29234 : Forces 14 118 11 [1,3,0,0,8,6,0,5,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29235 : Forces 14 118 11 [1,3,10,0,8,6,0,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step29236 : Forces 14 118 11 [1,3,0,10,8,6,0,5,0,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x6db6cb4a0a92730939441c834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step29237 : Forces 14 118 11 [1,3,0,0,8,6,10,5,0,0,0,7,2] [] Required := by
  refine priced 9997 [(190,p 0x6db6cd4a06a4e2d2614929344818840c2),(858,p 0x1b6d5292812938d24418820c2),(381,p 0x1b5d5252812938b1c318818c2),(95,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step29238 : Forces 14 118 11 [1,3,0,0,8,6,0,5,10,0,0,7,2] [] Required := by
  refine priced 5002 [(115,p 0x6db35491aa41728e612729134618830c2),(230,p 0x6db35491aa41524e612729134618830c2),(172,p 0x6ca52888e73091c318818c2),(115,p 0x64a52839ce1c318818c2)] ?_
  decide +kernel

theorem step53954 : Forces 14 118 12 [1,3,0,0,8,6,0,5,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53955 : Forces 14 118 12 [1,3,11,0,8,6,0,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step53956 : Forces 14 118 12 [1,3,0,11,8,6,0,5,0,10,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46cd4a0a94730939441c834618830c2),(192,p 0x366ad46cb4a0a92730839441c834618830c2),(385,p 0x1b356a2a525044839839ca24418820c2),(192,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step53957 : Forces 14 118 12 [1,3,0,0,8,6,11,5,0,10,0,7,2] [] Required := by
  refine priced 9999 [(231,p 0x366ad46cd4a05a4e292614929134618830c2),(1112,p 0xd9ab515292812938d24418820c2),(46,p 0xd96b515292812938b1c318818c2),(139,p 0x2d6b264a501c318818c2)] ?_
  decide +kernel

theorem step53958 : Forces 14 118 12 [1,3,0,0,8,6,0,5,11,10,0,7,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step93597 : Forces 14 118 13 [1,3,0,0,8,6,0,5,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step136332 : Forces 14 118 14 [1,3,12,0,8,6,0,5,0,10,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136333 : Forces 14 118 14 [1,3,12,13,8,6,0,5,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step136334 : Forces 14 118 14 [1,3,12,0,8,6,13,5,0,10,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step136335 : Forces 14 118 14 [1,3,12,0,8,6,0,5,13,10,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step93598 : Forces 14 118 13 [1,3,12,0,8,6,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step136332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136333⟩, True.intro⟩, True.intro⟩, step136334⟩, True.intro⟩, step136335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93599 : Forces 14 118 13 [1,3,0,12,8,6,0,5,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step93600 : Forces 14 118 13 [1,3,0,0,8,6,12,5,0,10,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step93601 : Forces 14 118 13 [1,3,0,0,8,6,0,5,12,10,11,7,2] [] Required := by
  refine priced 10003 [(741,p 0x1528e612728f34618830c2),(370,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step53959 : Forces 14 118 12 [1,3,0,0,8,6,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step93597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93598⟩, step93599⟩, True.intro⟩, True.intro⟩, step93600⟩, True.intro⟩, step93601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29239 : Forces 14 118 11 [1,3,0,0,8,6,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step53954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53955⟩, step53956⟩, True.intro⟩, True.intro⟩, step53957⟩, True.intro⟩, step53958⟩, True.intro⟩, step53959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53960 : Forces 14 118 12 [1,3,0,0,8,6,0,5,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53961 : Forces 14 118 12 [1,3,11,0,8,6,0,5,0,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step53962 : Forces 14 118 12 [1,3,0,11,8,6,0,5,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step53963 : Forces 14 118 12 [1,3,0,0,8,6,11,5,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step53964 : Forces 14 118 12 [1,3,0,0,8,6,0,5,11,0,10,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step93602 : Forces 14 118 13 [1,3,0,0,8,6,0,5,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step136336 : Forces 14 118 14 [1,3,12,0,8,6,0,5,0,11,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136337 : Forces 14 118 14 [1,3,12,13,8,6,0,5,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step136338 : Forces 14 118 14 [1,3,12,0,8,6,13,5,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step136339 : Forces 14 118 14 [1,3,12,0,8,6,0,5,13,11,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step93603 : Forces 14 118 13 [1,3,12,0,8,6,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step136336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136337⟩, True.intro⟩, True.intro⟩, step136338⟩, True.intro⟩, step136339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93604 : Forces 14 118 13 [1,3,0,12,8,6,0,5,0,11,10,7,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd4a0a92730939441c834618830c2),(555,p 0x2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step93605 : Forces 14 118 13 [1,3,0,0,8,6,12,5,0,11,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93606 : Forces 14 118 13 [1,3,0,0,8,6,0,5,12,11,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53965 : Forces 14 118 12 [1,3,0,0,8,6,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step93602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93603⟩, step93604⟩, True.intro⟩, True.intro⟩, step93605⟩, True.intro⟩, step93606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29240 : Forces 14 118 11 [1,3,0,0,8,6,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step53960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53961⟩, step53962⟩, True.intro⟩, True.intro⟩, step53963⟩, True.intro⟩, step53964⟩, step53965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15653 : Forces 14 118 10 [1,3,0,0,8,6,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step29234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29235⟩, step29236⟩, True.intro⟩, True.intro⟩, step29237⟩, True.intro⟩, step29238⟩, step29239⟩, step29240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7581 : Forces 14 118 9 [1,3,0,0,8,6,0,5,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15653
  decide +kernel

theorem step7582 : Forces 14 118 9 [1,3,0,0,0,6,8,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(183,p 0xdb6b94940a49c524c44d24418820c2),(639,p 0xdb6a94940949c4a4c44d24418820c2),(228,p 0xdb2a94940949c4a4c44d24418820c2),(92,p 0x6d954a4a04a4e44d24418820c2),(456,p 0x6d954a4a04a4e3cd24418820c2),(91,p 0x36caa4a503cd1c318818c2),(137,p 0x1b5c94a479218c6)] ?_
  decide +kernel

theorem step29241 : Forces 14 118 11 [1,3,0,0,0,6,0,5,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29242 : Forces 14 118 11 [1,3,10,0,0,6,0,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step53966 : Forces 14 118 12 [1,3,0,10,0,6,0,5,8,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step53967 : Forces 14 118 12 [1,3,11,10,0,6,0,5,8,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a3148),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step53968 : Forces 14 118 12 [1,3,0,10,11,6,0,5,8,0,0,7,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step53969 : Forces 14 118 12 [1,3,0,10,0,6,11,5,8,0,0,7,2] [] Required := by
  refine priced 42 [(2,p 0x36d9aa48d5205a8e294626494834618830c2),(1,p 0xdae529229481a314824418820c2),(2,p 0xdae529229481a294824418820c2)] ?_
  decide +kernel

theorem step53970 : Forces 14 118 12 [1,3,0,10,0,6,0,5,8,11,0,7,2] [] Required := by
  refine priced 10002 [(461,p 0x366ad435691ab41728e626414834618830c2),(92,p 0x1b356a16b49324e61a31482c418820c2),(230,p 0x1b356a16b49320e61a31482c418820c2),(93,p 0x1b356a16b49320e61a314824418820c2),(276,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step93607 : Forces 14 118 13 [1,3,0,10,0,6,0,5,8,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93608 : Forces 14 118 13 [1,3,12,10,0,6,0,5,8,0,11,7,2] [] Required := by
  refine priced 10001 [(345,p 0xd9aa48d520a92731118a40c51862883142),(1379,p 0x17294914a41320e61a3148)] ?_
  decide +kernel

theorem step93609 : Forces 14 118 13 [1,3,0,10,12,6,0,5,8,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step93610 : Forces 14 118 13 [1,3,0,10,0,6,12,5,8,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step93611 : Forces 14 118 13 [1,3,0,10,0,6,0,5,8,12,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53971 : Forces 14 118 12 [1,3,0,10,0,6,0,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step93607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93608⟩, True.intro⟩, step93609⟩, True.intro⟩, step93610⟩, True.intro⟩, True.intro⟩, step93611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29243 : Forces 14 118 11 [1,3,0,10,0,6,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step53966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53967⟩, True.intro⟩, step53968⟩, True.intro⟩, step53969⟩, True.intro⟩, True.intro⟩, step53970⟩, step53971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29244 : Forces 14 118 11 [1,3,0,0,10,6,0,5,8,0,0,7,2] [] Required := by
  refine priced 10001 [(235,p 0x6db35491aa41728e612729134618830c2),(118,p 0x6db35491aa41524e612729134618830c2),(235,p 0x6db35491aa41524e612728f34618830c2),(118,p 0x6db354918a41524e612728f34618830c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step29245 : Forces 14 118 11 [1,3,0,0,0,6,10,5,8,0,0,7,2] [] Required := by
  refine priced 10002 [(952,p 0x36d96a48a520528e44f24418820c2),(477,p 0xdae52923cb24418820c2),(476,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step29246 : Forces 14 118 11 [1,3,0,0,0,6,0,5,8,10,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step53972 : Forces 14 118 12 [1,3,0,0,0,6,0,5,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step53973 : Forces 14 118 12 [1,3,11,0,0,6,0,5,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step93612 : Forces 14 118 13 [1,3,0,11,0,6,0,5,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step162785 : Forces 14 118 15 [1,3,12,11,0,6,0,5,8,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step162786 : Forces 14 118 15 [1,3,12,11,14,6,0,5,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step162787 : Forces 14 118 15 [1,3,12,11,0,6,14,5,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162788 : Forces 14 118 15 [1,3,12,11,0,6,0,5,8,14,10,7,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step136340 : Forces 14 118 14 [1,3,12,11,0,6,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step162785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162786⟩, True.intro⟩, step162787⟩, True.intro⟩, True.intro⟩, step162788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93613 : Forces 14 118 13 [1,3,12,11,0,6,0,5,8,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step136340
  decide +kernel

theorem step93614 : Forces 14 118 13 [1,3,0,11,12,6,0,5,8,0,10,7,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step93615 : Forces 14 118 13 [1,3,0,11,0,6,12,5,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93616 : Forces 14 118 13 [1,3,0,11,0,6,0,5,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53974 : Forces 14 118 12 [1,3,0,11,0,6,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step93612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93613⟩, True.intro⟩, step93614⟩, True.intro⟩, step93615⟩, True.intro⟩, True.intro⟩, step93616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53975 : Forces 14 118 12 [1,3,0,0,11,6,0,5,8,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step53976 : Forces 14 118 12 [1,3,0,0,0,6,11,5,8,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step53977 : Forces 14 118 12 [1,3,0,0,0,6,0,5,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step29247 : Forces 14 118 11 [1,3,0,0,0,6,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step53972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53973⟩, step53974⟩, step53975⟩, True.intro⟩, step53976⟩, True.intro⟩, True.intro⟩, step53977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15654 : Forces 14 118 10 [1,3,0,0,0,6,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step29241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29242⟩, step29243⟩, step29244⟩, True.intro⟩, step29245⟩, True.intro⟩, True.intro⟩, step29246⟩, step29247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7583 : Forces 14 118 9 [1,3,0,0,0,6,0,5,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15654
  decide +kernel

theorem step29248 : Forces 14 118 11 [1,3,0,0,0,6,0,5,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step53978 : Forces 14 118 12 [1,3,10,0,0,6,0,5,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step53979 : Forces 14 118 12 [1,3,10,11,0,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46cb4a0a9473111ca40c51862883142),(741,p 0x6cd5a8a94941320e61e3148),(370,p 0x6cc5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step93617 : Forces 14 118 13 [1,3,10,0,11,6,0,5,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93618 : Forces 14 118 13 [1,3,10,12,11,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step93619 : Forces 14 118 13 [1,3,10,0,11,6,12,5,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step93620 : Forces 14 118 13 [1,3,10,0,11,6,0,5,12,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step93621 : Forces 14 118 13 [1,3,10,0,11,6,0,5,0,8,12,7,2] [] Required := by
  refine priced 11 [(2,p 0x2a525044839858841842082102),(1,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step53980 : Forces 14 118 12 [1,3,10,0,11,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step93617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93618⟩, True.intro⟩, True.intro⟩, step93619⟩, True.intro⟩, step93620⟩, True.intro⟩, step93621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53981 : Forces 14 118 12 [1,3,10,0,0,6,11,5,0,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step53982 : Forces 14 118 12 [1,3,10,0,0,6,0,5,11,8,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x366ad435691ab41528e62678c41862083102),(1,p 0xd98b51320e61a58841842082102),(1,p 0x365ad44483986922106)] ?_
  decide +kernel

theorem step53983 : Forces 14 118 12 [1,3,10,0,0,6,0,5,0,8,11,7,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step29249 : Forces 14 118 11 [1,3,10,0,0,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step53978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53979⟩, step53980⟩, True.intro⟩, step53981⟩, True.intro⟩, step53982⟩, True.intro⟩, step53983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29250 : Forces 14 118 11 [1,3,0,10,0,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step53984 : Forces 14 118 12 [1,3,0,0,10,6,0,5,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93622 : Forces 14 118 13 [1,3,11,0,10,6,0,5,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93623 : Forces 14 118 13 [1,3,11,12,10,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136341 : Forces 14 118 14 [1,3,11,0,10,6,12,5,0,8,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136342 : Forces 14 118 14 [1,3,11,13,10,6,12,5,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step136343 : Forces 14 118 14 [1,3,11,0,10,6,12,5,13,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136344 : Forces 14 118 14 [1,3,11,0,10,6,12,5,0,8,13,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step93624 : Forces 14 118 13 [1,3,11,0,10,6,12,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step136341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136343⟩, True.intro⟩, step136344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93625 : Forces 14 118 13 [1,3,11,0,10,6,0,5,12,8,0,7,2] [] Required := by
  refine priced 40 [(3,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0x365ad44483982108)] ?_
  decide +kernel

theorem step136345 : Forces 14 118 14 [1,3,11,0,10,6,0,5,0,8,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136346 : Forces 14 118 14 [1,3,11,13,10,6,0,5,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step136347 : Forces 14 118 14 [1,3,11,0,10,6,13,5,0,8,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step136348 : Forces 14 118 14 [1,3,11,0,10,6,0,5,13,8,12,7,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step93626 : Forces 14 118 13 [1,3,11,0,10,6,0,5,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step136345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136346⟩, True.intro⟩, True.intro⟩, step136347⟩, True.intro⟩, step136348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53985 : Forces 14 118 12 [1,3,11,0,10,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step93622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93623⟩, True.intro⟩, True.intro⟩, step93624⟩, True.intro⟩, step93625⟩, True.intro⟩, step93626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53986 : Forces 14 118 12 [1,3,0,11,10,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46cd4a0a94730939441c834618830c2),(192,p 0x366ad46cb4a0a92730839441c834618830c2),(385,p 0x1b356a2a525044839839ca24418820c2),(192,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step53987 : Forces 14 118 12 [1,3,0,0,10,6,11,5,0,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step53988 : Forces 14 118 12 [1,3,0,0,10,6,0,5,11,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step93627 : Forces 14 118 13 [1,3,0,0,10,6,0,5,0,8,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93628 : Forces 14 118 13 [1,3,12,0,10,6,0,5,0,8,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step93629 : Forces 14 118 13 [1,3,0,12,10,6,0,5,0,8,11,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step93630 : Forces 14 118 13 [1,3,0,0,10,6,12,5,0,8,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step93631 : Forces 14 118 13 [1,3,0,0,10,6,0,5,12,8,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53989 : Forces 14 118 12 [1,3,0,0,10,6,0,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step93627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93628⟩, step93629⟩, True.intro⟩, True.intro⟩, step93630⟩, True.intro⟩, step93631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29251 : Forces 14 118 11 [1,3,0,0,10,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step53984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53985⟩, step53986⟩, True.intro⟩, True.intro⟩, step53987⟩, True.intro⟩, step53988⟩, True.intro⟩, step53989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29252 : Forces 14 118 11 [1,3,0,0,0,6,10,5,0,8,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step29253 : Forces 14 118 11 [1,3,0,0,0,6,0,5,10,8,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step29254 : Forces 14 118 11 [1,3,0,0,0,6,0,5,0,8,10,7,2] [] Required := by
  refine priced 9998 [(161,p 0x1b35282e51cc4d134618830c2),(968,p 0x1729282241cc3cd24418820c2),(323,p 0x1529282241cc3cd24318818c2),(322,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step15655 : Forces 14 118 10 [1,3,0,0,0,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step29248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29249⟩, step29250⟩, step29251⟩, True.intro⟩, step29252⟩, True.intro⟩, step29253⟩, True.intro⟩, step29254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7584 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15655
  decide +kernel

end Pure14L118
