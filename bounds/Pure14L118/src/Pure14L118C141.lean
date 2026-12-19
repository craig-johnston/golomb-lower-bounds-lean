import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13565 : Forces 14 118 10 [1,7,0,0,0,6,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step26072 : Forces 14 118 11 [1,7,9,0,0,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step26073 : Forces 14 118 11 [1,7,9,10,0,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step26074 : Forces 14 118 11 [1,7,9,0,10,6,0,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step26075 : Forces 14 118 11 [1,7,9,0,0,6,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step48224 : Forces 14 118 12 [1,7,9,0,0,6,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step48225 : Forces 14 118 12 [1,7,9,11,0,6,0,4,10,0,0,2,3] [] Required := by
  refine priced 10002 [(349,p 0x36d9aa48d520a94731320a40c51862883142),(116,p 0x36d9aa48d520a92731118a40c51862883142),(640,p 0x6d9294914a41320e61a3148),(407,p 0x365294447398314a)] ?_
  decide +kernel

theorem step48226 : Forces 14 118 12 [1,7,9,0,11,6,0,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step48227 : Forces 14 118 12 [1,7,9,0,0,6,11,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step48228 : Forces 14 118 12 [1,7,9,0,0,6,0,4,10,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48229 : Forces 14 118 12 [1,7,9,0,0,6,0,4,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26076 : Forces 14 118 11 [1,7,9,0,0,6,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step48224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48225⟩, step48226⟩, True.intro⟩, step48227⟩, True.intro⟩, True.intro⟩, step48228⟩, step48229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48230 : Forces 14 118 12 [1,7,9,0,0,6,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48231 : Forces 14 118 12 [1,7,9,11,0,6,0,4,0,10,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94731120a40c51862883142),(833,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step48232 : Forces 14 118 12 [1,7,9,0,11,6,0,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step48233 : Forces 14 118 12 [1,7,9,0,0,6,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step48234 : Forces 14 118 12 [1,7,9,0,0,6,0,4,11,10,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48235 : Forces 14 118 12 [1,7,9,0,0,6,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26077 : Forces 14 118 11 [1,7,9,0,0,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48231⟩, step48232⟩, True.intro⟩, step48233⟩, True.intro⟩, step48234⟩, True.intro⟩, step48235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26078 : Forces 14 118 11 [1,7,9,0,0,6,0,4,0,0,10,2,3] [] Required := by
  refine priced 10001 [(1154,p 0x36a94941120e61a68841842082102),(1538,p 0x2a99294111ce61a2108),(770,p 0xaa64a501ce71a2108),(769,p 0x152529162108)] ?_
  decide +kernel

theorem step13566 : Forces 14 118 10 [1,7,9,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26073⟩, step26074⟩, True.intro⟩, step26075⟩, True.intro⟩, step26076⟩, step26077⟩, step26078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26079 : Forces 14 118 11 [1,7,0,9,0,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26080 : Forces 14 118 11 [1,7,10,9,0,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step26081 : Forces 14 118 11 [1,7,0,9,10,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step26082 : Forces 14 118 11 [1,7,0,9,0,6,10,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step48236 : Forces 14 118 12 [1,7,0,9,0,6,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48237 : Forces 14 118 12 [1,7,11,9,0,6,0,4,10,0,0,2,3] [] Required := by
  refine priced 10002 [(349,p 0x36d9aa48d520a94731320a40c51862883142),(116,p 0x36d9aa48d520a92731118a40c51862883142),(640,p 0x6d9294914a41320e61a3148),(407,p 0x365294447398314a)] ?_
  decide +kernel

theorem step48238 : Forces 14 118 12 [1,7,0,9,11,6,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48239 : Forces 14 118 12 [1,7,0,9,0,6,11,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48240 : Forces 14 118 12 [1,7,0,9,0,6,0,4,10,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step86447 : Forces 14 118 13 [1,7,0,9,0,6,0,4,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86448 : Forces 14 118 13 [1,7,12,9,0,6,0,4,10,0,11,2,3] [] Required := by
  refine priced 20 [(3,p 0x36529229482641cc3462902946),(1,p 0x14a5111ce61a2948),(1,p 0x14a50839c314a)] ?_
  decide +kernel

theorem step86449 : Forces 14 118 13 [1,7,0,9,12,6,0,4,10,0,11,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86450 : Forces 14 118 13 [1,7,0,9,0,6,12,4,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step86451 : Forces 14 118 13 [1,7,0,9,0,6,0,4,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step48241 : Forces 14 118 12 [1,7,0,9,0,6,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step86447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86448⟩, True.intro⟩, step86449⟩, True.intro⟩, step86450⟩, True.intro⟩, True.intro⟩, step86451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26083 : Forces 14 118 11 [1,7,0,9,0,6,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step48236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48237⟩, True.intro⟩, step48238⟩, True.intro⟩, step48239⟩, True.intro⟩, True.intro⟩, step48240⟩, step48241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26084 : Forces 14 118 11 [1,7,0,9,0,6,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step48242 : Forces 14 118 12 [1,7,0,9,0,6,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step48243 : Forces 14 118 12 [1,7,11,9,0,6,0,4,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d529282241cc3462902946),(1428,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step48244 : Forces 14 118 12 [1,7,0,9,11,6,0,4,0,0,10,2,3] [] Required := by
  refine priced 50 [(2,p 0x1b6cd4a0a92730939441c834618830c2),(1,p 0x1b6cd4a0992730839441c834618830c2),(2,p 0x1b54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step48245 : Forces 14 118 12 [1,7,0,9,0,6,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step48246 : Forces 14 118 12 [1,7,0,9,0,6,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48247 : Forces 14 118 12 [1,7,0,9,0,6,0,4,0,11,10,2,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2),(2,p 0x294a)] ?_
  decide +kernel

theorem step26085 : Forces 14 118 11 [1,7,0,9,0,6,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step48242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48243⟩, True.intro⟩, step48244⟩, True.intro⟩, step48245⟩, True.intro⟩, step48246⟩, step48247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13567 : Forces 14 118 10 [1,7,0,9,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26080⟩, True.intro⟩, step26081⟩, True.intro⟩, step26082⟩, True.intro⟩, step26083⟩, step26084⟩, step26085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26086 : Forces 14 118 11 [1,7,0,0,9,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step48248 : Forces 14 118 12 [1,7,10,0,9,6,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step48249 : Forces 14 118 12 [1,7,10,11,9,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step48250 : Forces 14 118 12 [1,7,10,0,9,6,11,4,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step48251 : Forces 14 118 12 [1,7,10,0,9,6,0,4,11,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step86452 : Forces 14 118 13 [1,7,10,0,9,6,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86453 : Forces 14 118 13 [1,7,10,12,9,6,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86454 : Forces 14 118 13 [1,7,10,0,9,6,12,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step86455 : Forces 14 118 13 [1,7,10,0,9,6,0,4,12,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x1b356a1ab48d5a0a94730939488c41862083102),(185,p 0x1b356a1ab48d5a0a92730839468c41852082902),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step86456 : Forces 14 118 13 [1,7,10,0,9,6,0,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48252 : Forces 14 118 12 [1,7,10,0,9,6,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86453⟩, True.intro⟩, True.intro⟩, step86454⟩, True.intro⟩, step86455⟩, True.intro⟩, step86456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48253 : Forces 14 118 12 [1,7,10,0,9,6,0,4,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step26087 : Forces 14 118 11 [1,7,10,0,9,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48249⟩, True.intro⟩, True.intro⟩, step48250⟩, True.intro⟩, step48251⟩, step48252⟩, step48253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26088 : Forces 14 118 11 [1,7,0,10,9,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step26089 : Forces 14 118 11 [1,7,0,0,9,6,10,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(208,p 0x6db6cd4a0524e292612929134518828c2),(417,p 0x36daa5250292712930d2c418820c2),(625,p 0x1b6d5292812938d24418820c2),(417,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step26090 : Forces 14 118 11 [1,7,0,0,9,6,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step26091 : Forces 14 118 11 [1,7,0,0,9,6,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(46,p 0x6cd5a8a94941324e610728d2c418820c2),(139,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step26092 : Forces 14 118 11 [1,7,0,0,9,6,0,4,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step13568 : Forces 14 118 10 [1,7,0,0,9,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26087⟩, step26088⟩, True.intro⟩, True.intro⟩, step26089⟩, True.intro⟩, step26090⟩, step26091⟩, step26092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13569 : Forces 14 118 10 [1,7,0,0,0,6,9,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step26093 : Forces 14 118 11 [1,7,0,0,0,6,0,4,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step48254 : Forces 14 118 12 [1,7,10,0,0,6,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step48255 : Forces 14 118 12 [1,7,10,11,0,6,0,4,9,0,0,2,3] [] Required := by
  refine priced 10002 [(349,p 0x36d9aa48d520a94731320a40c51862883142),(116,p 0x36d9aa48d520a92731118a40c51862883142),(640,p 0x6d9294914a41320e61a3148),(407,p 0x365294447398314a)] ?_
  decide +kernel

theorem step48256 : Forces 14 118 12 [1,7,10,0,11,6,0,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48257 : Forces 14 118 12 [1,7,10,0,0,6,11,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48258 : Forces 14 118 12 [1,7,10,0,0,6,0,4,9,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48259 : Forces 14 118 12 [1,7,10,0,0,6,0,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26094 : Forces 14 118 11 [1,7,10,0,0,6,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step48254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48255⟩, step48256⟩, True.intro⟩, step48257⟩, True.intro⟩, True.intro⟩, step48258⟩, step48259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48260 : Forces 14 118 12 [1,7,0,10,0,6,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48261 : Forces 14 118 12 [1,7,11,10,0,6,0,4,9,0,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x36d9aa48d520a94731320a40c51862883142),(681,p 0x6d9294914a41320e61a3148),(228,p 0x365294447398314a)] ?_
  decide +kernel

theorem step48262 : Forces 14 118 12 [1,7,0,10,11,6,0,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48263 : Forces 14 118 12 [1,7,0,10,0,6,11,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48264 : Forces 14 118 12 [1,7,0,10,0,6,0,4,9,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48265 : Forces 14 118 12 [1,7,0,10,0,6,0,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26095 : Forces 14 118 11 [1,7,0,10,0,6,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step48260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48261⟩, True.intro⟩, step48262⟩, True.intro⟩, step48263⟩, True.intro⟩, True.intro⟩, step48264⟩, step48265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26096 : Forces 14 118 11 [1,7,0,0,10,6,0,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step26097 : Forces 14 118 11 [1,7,0,0,0,6,10,4,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step26098 : Forces 14 118 11 [1,7,0,0,0,6,0,4,9,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step26099 : Forces 14 118 11 [1,7,0,0,0,6,0,4,9,0,10,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366a9235482a49cc44d2c418820c2),(3077,p 0x739c59218c6),(1539,p 0x59218c6)] ?_
  decide +kernel

theorem step13570 : Forces 14 118 10 [1,7,0,0,0,6,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step26093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26094⟩, step26095⟩, step26096⟩, True.intro⟩, step26097⟩, True.intro⟩, True.intro⟩, step26098⟩, step26099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26100 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step48266 : Forces 14 118 12 [1,7,10,0,0,6,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48267 : Forces 14 118 12 [1,7,10,11,0,6,0,4,0,9,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94731120a40c51862883142),(833,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step48268 : Forces 14 118 12 [1,7,10,0,11,6,0,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48269 : Forces 14 118 12 [1,7,10,0,0,6,11,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48270 : Forces 14 118 12 [1,7,10,0,0,6,0,4,11,9,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48271 : Forces 14 118 12 [1,7,10,0,0,6,0,4,0,9,11,2,3] [] Required := by
  refine priced 10001 [(1667,p 0xa9494111ce61a58841842082102),(1666,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step26101 : Forces 14 118 11 [1,7,10,0,0,6,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step48266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48267⟩, step48268⟩, True.intro⟩, step48269⟩, True.intro⟩, step48270⟩, True.intro⟩, step48271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26102 : Forces 14 118 11 [1,7,0,10,0,6,0,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step26103 : Forces 14 118 11 [1,7,0,0,10,6,0,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(46,p 0x6cd5a8a94941324e610728d2c418820c2),(139,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step26104 : Forces 14 118 11 [1,7,0,0,0,6,10,4,0,9,0,2,3] [] Required := by
  refine priced 9999 [(81,p 0x6cd5a8d9a940d49c524c55134618830c2),(569,p 0x6cd5a8a94940a49c4a4c44d2c418820c2),(732,p 0x366ad454a4a04a4e3cd24418820c2),(163,p 0x366ad454a4a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step26105 : Forces 14 118 11 [1,7,0,0,0,6,0,4,10,9,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step26106 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,9,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13571 : Forces 14 118 10 [1,7,0,0,0,6,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step26100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26101⟩, step26102⟩, step26103⟩, True.intro⟩, step26104⟩, True.intro⟩, step26105⟩, True.intro⟩, step26106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26107 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step26108 : Forces 14 118 11 [1,7,10,0,0,6,0,4,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1154,p 0x36a94941120e61a68841842082102),(1538,p 0x2a99294111ce61a2108),(770,p 0xaa64a501ce71a2108),(769,p 0x152529162108)] ?_
  decide +kernel

theorem step86457 : Forces 14 118 13 [1,7,0,10,0,6,0,4,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step86458 : Forces 14 118 13 [1,7,12,10,0,6,0,4,0,0,9,2,3] [] Required := by
  refine priced 11 [(2,p 0x36a92941120e61a3148),(1,p 0xaa64a50447398314a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step86459 : Forces 14 118 13 [1,7,0,10,12,6,0,4,0,0,9,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b6cd4a0a92730939441c834618830c2),(1,p 0x65325282241cc24318818c2)] ?_
  decide +kernel

theorem step86460 : Forces 14 118 13 [1,7,0,10,0,6,12,4,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e314824418820c2),(1428,p 0x2a992940529418c6)] ?_
  decide +kernel

theorem step132716 : Forces 14 118 14 [1,7,0,10,0,6,0,4,12,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132717 : Forces 14 118 14 [1,7,13,10,0,6,0,4,12,0,9,2,3] [] Required := by
  refine priced 10000 [(1538,p 0x1b294914a41320e61a3148),(770,p 0x5294447398314a),(2307,p 0x294a)] ?_
  decide +kernel

theorem step132718 : Forces 14 118 14 [1,7,0,10,13,6,0,4,12,0,9,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step132719 : Forces 14 118 14 [1,7,0,10,0,6,13,4,12,0,9,2,3] [] Required := by
  refine priced 9998 [(833,p 0x366a92294822314824418820c2),(1250,p 0xa528314a1c318818c2),(1250,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step132720 : Forces 14 118 14 [1,7,0,10,0,6,0,4,12,13,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step86461 : Forces 14 118 13 [1,7,0,10,0,6,0,4,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step132716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132717⟩, True.intro⟩, step132718⟩, True.intro⟩, step132719⟩, True.intro⟩, True.intro⟩, step132720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86462 : Forces 14 118 13 [1,7,0,10,0,6,0,4,0,12,9,2,3] [] Required := by
  refine priced 20 [(1,p 0xb94941320e61e314824418820c2),(1,p 0xa94941320e61a314824418820c2),(1,p 0xa94941320e61a314824318818c2),(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step48272 : Forces 14 118 12 [1,7,0,10,0,6,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step86457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86458⟩, True.intro⟩, step86459⟩, True.intro⟩, step86460⟩, True.intro⟩, step86461⟩, step86462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26109 : Forces 14 118 11 [1,7,0,10,0,6,0,4,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step48272
  decide +kernel

theorem step26110 : Forces 14 118 11 [1,7,0,0,10,6,0,4,0,0,9,2,3] [] Required := by
  refine priced 10003 [(435,p 0x36d9a941524e612729134618830c2),(435,p 0x1b5494a0890730d24318818c2),(869,p 0x174c94a088e730b1c318818c2),(435,p 0xaa64a501ce71218c6)] ?_
  decide +kernel

theorem step26111 : Forces 14 118 11 [1,7,0,0,0,6,10,4,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step26112 : Forces 14 118 11 [1,7,0,0,0,6,0,4,10,0,9,2,3] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step26113 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,10,9,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13572 : Forces 14 118 10 [1,7,0,0,0,6,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step26107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26108⟩, step26109⟩, step26110⟩, True.intro⟩, step26111⟩, True.intro⟩, step26112⟩, step26113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6435 : Forces 14 118 9 [1,7,0,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13566⟩, step13567⟩, step13568⟩, True.intro⟩, step13569⟩, True.intro⟩, step13570⟩, step13571⟩, step13572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2840 : Forces 14 118 8 [1,7,0,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6435
  decide +kernel

theorem step6436 : Forces 14 118 9 [1,0,7,0,0,6,0,4,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26114 : Forces 14 118 11 [1,8,7,0,0,6,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step26115 : Forces 14 118 11 [1,8,7,10,0,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step26116 : Forces 14 118 11 [1,8,7,0,10,6,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step26117 : Forces 14 118 11 [1,8,7,0,0,6,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step26118 : Forces 14 118 11 [1,8,7,0,0,6,0,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x6db35491aa41528e62678c41862083102),(176,p 0x6db294914a41324e61e68a41842082102),(175,p 0x6db294914a41320e61a58841842082102),(527,p 0x3652944473986922106)] ?_
  decide +kernel

theorem step48273 : Forces 14 118 12 [1,8,7,0,0,6,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48274 : Forces 14 118 12 [1,8,7,11,0,6,0,4,0,10,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94731120a40c51862883142),(833,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step86463 : Forces 14 118 13 [1,8,7,0,11,6,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86464 : Forces 14 118 13 [1,8,7,12,11,6,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86465 : Forces 14 118 13 [1,8,7,0,11,6,12,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86466 : Forces 14 118 13 [1,8,7,0,11,6,0,4,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86467 : Forces 14 118 13 [1,8,7,0,11,6,0,4,0,10,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48275 : Forces 14 118 12 [1,8,7,0,11,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86464⟩, True.intro⟩, True.intro⟩, step86465⟩, True.intro⟩, step86466⟩, True.intro⟩, step86467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48276 : Forces 14 118 12 [1,8,7,0,0,6,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step48277 : Forces 14 118 12 [1,8,7,0,0,6,0,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48278 : Forces 14 118 12 [1,8,7,0,0,6,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26119 : Forces 14 118 11 [1,8,7,0,0,6,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48274⟩, step48275⟩, True.intro⟩, step48276⟩, True.intro⟩, step48277⟩, True.intro⟩, step48278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26120 : Forces 14 118 11 [1,8,7,0,0,6,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13573 : Forces 14 118 10 [1,8,7,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26115⟩, step26116⟩, True.intro⟩, step26117⟩, True.intro⟩, step26118⟩, step26119⟩, step26120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6437 : Forces 14 118 9 [1,8,7,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13573
  decide +kernel

theorem step6438 : Forces 14 118 9 [1,0,7,8,0,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0xdb6a94941320e61e314818a3122082),(834,p 0x6db54a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step6439 : Forces 14 118 9 [1,0,7,0,8,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(23,p 0xdb6d9a941528e61272911c831a3082),(452,p 0xdb6d9a941524e612728f18831a3082),(458,p 0xdb6a94941320e610728d1483122082),(53,p 0xdb6a94941120e60e728b10830e1882),(411,p 0x1b55325282239cc10840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step6440 : Forces 14 118 9 [1,0,7,0,0,6,8,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0xdb6c94940a49c524c44d1883122082),(790,p 0xdb6a94940949c4a4c44d1483122082),(263,p 0x6db54a4a04a4e3cd1083122082),(263,p 0x36aaa4a5034910830e1882),(263,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step6441 : Forces 14 118 9 [1,0,7,0,0,6,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(531,p 0xdb66a9235482a51cc4cf18831a3082),(133,p 0xdb6629229482649cc34d1883122082),(29,p 0x6d529492641cc34d1083122082),(620,p 0x6d529492241cc34910830e1882),(206,p 0x6ca52839ce34910830e1882),(207,p 0x10840a1082)] ?_
  decide +kernel

theorem step6442 : Forces 14 118 9 [1,0,7,0,0,6,0,4,0,8,0,2,3] [] Required := by
  refine priced 10003 [(159,p 0xd9ab51b35282a51cc4d11c831a3082),(238,p 0xd9ab51b35282a51cc4cf18831a3082),(555,p 0xd9ab51529282641cc3cd1083122082),(80,p 0xd9ab51529282241cc3cd1083122082),(238,p 0xd9ab51529282241cc3cb10830e1882)] ?_
  decide +kernel

theorem step6443 : Forces 14 118 9 [1,0,7,0,0,6,0,4,0,0,8,2,3] [] Required := by
  refine priced 10000 [(313,p 0x6db2d282649cc44d1883162882),(244,p 0x6d929282649cc44d1883122082),(190,p 0x6d929282649cc3cd1883122082),(245,p 0x6d729282641cc3cd1883122082),(81,p 0x6d525282641cc34d1483122082),(136,p 0x6d525282241cc34910830e1882),(598,p 0x154c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step2841 : Forces 14 118 8 [1,0,7,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6437⟩, True.intro⟩, step6438⟩, step6439⟩, True.intro⟩, step6440⟩, True.intro⟩, step6441⟩, step6442⟩, step6443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2842 : Forces 14 118 8 [1,0,0,7,0,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x1b6db35282a49cc4c829069a3082),(416,p 0x1b6d529282649cc3c62904922082),(417,p 0x1b6d525282641cc3462904922082)] ?_
  decide +kernel

theorem step2843 : Forces 14 118 8 [1,0,0,0,7,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(544,p 0x1b6db35282a49cc24e52269a3082),(214,p 0x1b6d529282641cc20e51a5922082),(229,p 0x1b6d529282241cc20e51648e1882),(200,p 0xdaa99294111ce61238e1882),(72,p 0x6ca52838a1082),(386,p 0x38a1082)] ?_
  decide +kernel

theorem step2844 : Forces 14 118 8 [1,0,0,0,0,6,7,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(85,p 0x1b6db35281a938d498daa9a64882),(86,p 0x1b6db35281a938d498aaa8a24082),(940,p 0xdb6a94940949c79a4922082),(342,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step2845 : Forces 14 118 8 [1,0,0,0,0,6,0,4,7,0,0,2,3] [] Required := by
  refine priced 10001 [(499,p 0x1b6cd5246a9054a3989a269a3082),(78,p 0x1b6cd5245a904c939879a5922082),(210,p 0x1b6ca52452904c939879a4922082),(473,p 0xdaa529244739869248e1882),(26,p 0x36529444739869238e1882),(236,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step2846 : Forces 14 118 8 [1,0,0,0,0,6,0,4,0,7,0,2,3] [] Required := by
  refine priced 9998 [(347,p 0x1b356a366a5054a39899e69a3082),(70,p 0x1b356a2a52504c839889a4922082),(764,p 0x1b356a2a52504c839879a4922082),(69,p 0x1b356a2a52504c839879a48e1882),(69,p 0x1b356a2a525044839879648e1882),(278,p 0x529438a1082)] ?_
  decide +kernel

end Pure14L118
