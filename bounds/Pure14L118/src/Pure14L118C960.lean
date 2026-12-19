import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11855 : Forces 14 118 9 [1,0,0,0,0,7,6,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94838941889e6962882),(2,p 0x1b356a2aa92838841879a4922082),(2,p 0x1ab5934c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41137 : Forces 14 118 11 [1,8,0,0,0,7,6,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step79266 : Forces 14 118 12 [1,8,10,0,0,7,6,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step79267 : Forces 14 118 12 [1,8,10,11,0,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 303 [(1,p 0x366ad46d5290714831120a40e51862883142),(14,p 0x366ad46d529071483111ca40c51852882942),(4,p 0xd9ab51b54941c420c3c62902946),(18,p 0x6cd5a8aaa4a0e21061e3148),(4,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step79268 : Forces 14 118 12 [1,8,10,0,11,7,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step79269 : Forces 14 118 12 [1,8,10,0,0,7,6,11,0,4,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x366ad45ca4a0524e25262278a41842082102),(1,p 0x1b356a2a525025271e68841842082102),(1,p 0x366ad454a4a07962106)] ?_
  decide +kernel

theorem step79270 : Forces 14 118 12 [1,8,10,0,0,7,6,0,11,4,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad435692a520e29062278c41852082902),(277,p 0x366ad435692a520e29062268a41842082102),(278,p 0x366ad435692a4a0e21061e68a41842082102)] ?_
  decide +kernel

theorem step79271 : Forces 14 118 12 [1,8,10,0,0,7,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41138 : Forces 14 118 11 [1,8,10,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79267⟩, step79268⟩, True.intro⟩, True.intro⟩, step79269⟩, step79270⟩, True.intro⟩, step79271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41139 : Forces 14 118 11 [1,8,0,10,0,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(444,p 0x6cd5a8daa520e290622394834518828c2),(223,p 0x6cd5a8daa520e25062239482c418820c2),(222,p 0x6cd5a8aaa4a0e21061e314824418820c2),(444,p 0x6cd5a8aaa420e21061e314824418820c2)] ?_
  decide +kernel

theorem step41140 : Forces 14 118 11 [1,8,0,0,10,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x6cd5a8daa520e290610828f34518828c2),(513,p 0x6cd5a8daa520e250610828f34518828c2),(513,p 0x366ad4555210710830b24318818c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step41141 : Forces 14 118 11 [1,8,0,0,0,7,6,10,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step41142 : Forces 14 118 11 [1,8,0,0,0,7,6,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step41143 : Forces 14 118 11 [1,8,0,0,0,7,6,0,0,4,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step22025 : Forces 14 118 10 [1,8,0,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41138⟩, step41139⟩, step41140⟩, True.intro⟩, True.intro⟩, step41141⟩, step41142⟩, True.intro⟩, step41143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11856 : Forces 14 118 9 [1,8,0,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step22025
  decide +kernel

theorem step11857 : Forces 14 118 9 [1,0,8,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b54a41c520c44f1883162882),(333,p 0xd9ab51554941c420c3cb1083122082),(333,p 0xd9ab5154c841c420c3cb10830e1882)] ?_
  decide +kernel

theorem step11858 : Forces 14 118 9 [1,0,0,8,0,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c4a0c4472906962882),(1,p 0xd9ab51554941c420c3c62904922082)] ?_
  decide +kernel

theorem step11859 : Forces 14 118 9 [1,0,0,0,8,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 9997 [(294,p 0xd9ab51b6ca41c520c29052279a3082),(392,p 0xd9ab51b54a41c4a0c21051e6962882),(392,p 0x6cd5a8aa6420e21061648e1882),(98,p 0x366ad455121071238e1882),(393,p 0x38a1082)] ?_
  decide +kernel

theorem step11860 : Forces 14 118 9 [1,0,0,0,0,7,6,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11861 : Forces 14 118 9 [1,0,0,0,0,7,6,0,8,4,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11862 : Forces 14 118 9 [1,0,0,0,0,7,6,0,0,4,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step4980 : Forces 14 118 8 [1,0,0,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11856⟩, step11857⟩, step11858⟩, step11859⟩, True.intro⟩, True.intro⟩, step11860⟩, step11861⟩, True.intro⟩, step11862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4981 : Forces 14 118 8 [1,0,0,0,0,0,6,7,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272289a5922082)] ?_
  decide +kernel

theorem step4982 : Forces 14 118 8 [1,0,0,0,0,0,6,0,7,4,0,3,2] [] Required := by
  refine priced 10002 [(283,p 0x1b356a1ab49729072a89e6962882),(377,p 0x1b356a1ab49729072689e6962882),(283,p 0x1b356a1ab49529072689e5922082),(95,p 0x1b356a1ab4952507227964922082),(47,p 0x3c529438a1082)] ?_
  decide +kernel

theorem step4983 : Forces 14 118 8 [1,0,0,0,0,0,6,0,0,4,7,3,2] [] Required := by
  refine priced 58 [(4,p 0x6d729072689e6962882),(2,p 0x55525072279a4922082),(2,p 0x4d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4984 : Forces 14 118 8 [1,0,0,0,0,0,0,6,0,4,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0aa689e6962882),(2,p 0x366ad454a4a09a279a4922082),(2,p 0x6ad64c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step22026 : Forces 14 118 10 [1,7,0,0,0,0,0,6,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step41144 : Forces 14 118 11 [1,7,9,0,0,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step41145 : Forces 14 118 11 [1,7,9,10,0,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 9998 [(1111,p 0x6cd5a8b94941544f18a40a51852882942),(370,p 0xd9ab51529282689a2948),(371,p 0x25291e318c)] ?_
  decide +kernel

theorem step79272 : Forces 14 118 12 [1,7,9,0,10,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79273 : Forces 14 118 12 [1,7,9,11,10,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step127567 : Forces 14 118 13 [1,7,9,0,10,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127568 : Forces 14 118 13 [1,7,9,12,10,11,0,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step158141 : Forces 14 118 14 [1,7,9,0,10,11,12,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158142 : Forces 14 118 14 [1,7,9,13,10,11,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step158143 : Forces 14 118 14 [1,7,9,0,10,11,12,6,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158144 : Forces 14 118 14 [1,7,9,0,10,11,12,6,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127569 : Forces 14 118 13 [1,7,9,0,10,11,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158143⟩, True.intro⟩, step158144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127570 : Forces 14 118 13 [1,7,9,0,10,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127571 : Forces 14 118 13 [1,7,9,0,10,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79274 : Forces 14 118 12 [1,7,9,0,10,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127568⟩, True.intro⟩, True.intro⟩, step127569⟩, True.intro⟩, step127570⟩, True.intro⟩, step127571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79275 : Forces 14 118 12 [1,7,9,0,10,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step79276 : Forces 14 118 12 [1,7,9,0,10,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step79277 : Forces 14 118 12 [1,7,9,0,10,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41146 : Forces 14 118 11 [1,7,9,0,10,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79273⟩, True.intro⟩, step79274⟩, step79275⟩, True.intro⟩, step79276⟩, True.intro⟩, step79277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79278 : Forces 14 118 12 [1,7,9,0,0,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79279 : Forces 14 118 12 [1,7,9,11,0,10,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127572 : Forces 14 118 13 [1,7,9,0,11,10,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127573 : Forces 14 118 13 [1,7,9,12,11,10,0,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step158145 : Forces 14 118 14 [1,7,9,0,11,10,12,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158146 : Forces 14 118 14 [1,7,9,13,11,10,12,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step158147 : Forces 14 118 14 [1,7,9,0,11,10,12,6,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158148 : Forces 14 118 14 [1,7,9,0,11,10,12,6,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127574 : Forces 14 118 13 [1,7,9,0,11,10,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158147⟩, True.intro⟩, step158148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127575 : Forces 14 118 13 [1,7,9,0,11,10,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127576 : Forces 14 118 13 [1,7,9,0,11,10,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79280 : Forces 14 118 12 [1,7,9,0,11,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127573⟩, True.intro⟩, True.intro⟩, step127574⟩, True.intro⟩, step127575⟩, True.intro⟩, step127576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79281 : Forces 14 118 12 [1,7,9,0,0,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step79282 : Forces 14 118 12 [1,7,9,0,0,10,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step79283 : Forces 14 118 12 [1,7,9,0,0,10,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41147 : Forces 14 118 11 [1,7,9,0,0,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79279⟩, step79280⟩, True.intro⟩, step79281⟩, True.intro⟩, step79282⟩, True.intro⟩, step79283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41148 : Forces 14 118 11 [1,7,9,0,0,0,10,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step41149 : Forces 14 118 11 [1,7,9,0,0,0,0,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step41150 : Forces 14 118 11 [1,7,9,0,0,0,0,6,0,4,10,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step22027 : Forces 14 118 10 [1,7,9,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41145⟩, step41146⟩, step41147⟩, step41148⟩, True.intro⟩, step41149⟩, True.intro⟩, step41150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22028 : Forces 14 118 10 [1,7,0,9,0,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step41151 : Forces 14 118 11 [1,7,0,0,9,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step79284 : Forces 14 118 12 [1,7,10,0,9,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79285 : Forces 14 118 12 [1,7,10,11,9,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step127577 : Forces 14 118 13 [1,7,10,0,9,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127578 : Forces 14 118 13 [1,7,10,12,9,11,0,6,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step127579 : Forces 14 118 13 [1,7,10,0,9,11,12,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step127580 : Forces 14 118 13 [1,7,10,0,9,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step127581 : Forces 14 118 13 [1,7,10,0,9,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step79286 : Forces 14 118 12 [1,7,10,0,9,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127578⟩, True.intro⟩, True.intro⟩, step127579⟩, True.intro⟩, step127580⟩, True.intro⟩, step127581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79287 : Forces 14 118 12 [1,7,10,0,9,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step79288 : Forces 14 118 12 [1,7,10,0,9,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step79289 : Forces 14 118 12 [1,7,10,0,9,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41152 : Forces 14 118 11 [1,7,10,0,9,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79285⟩, True.intro⟩, step79286⟩, step79287⟩, True.intro⟩, step79288⟩, True.intro⟩, step79289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41153 : Forces 14 118 11 [1,7,0,10,9,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step79290 : Forces 14 118 12 [1,7,0,0,9,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79291 : Forces 14 118 12 [1,7,11,0,9,10,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step79292 : Forces 14 118 12 [1,7,0,11,9,10,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(167,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x366ad46cd4a0a94730839441c834518828c2),(333,p 0x1b356a2a52504c839841ca2c418820c2),(334,p 0x1b356a2a525044839839ca2c418820c2)] ?_
  decide +kernel

theorem step127582 : Forces 14 118 13 [1,7,0,0,9,10,11,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127583 : Forces 14 118 13 [1,7,12,0,9,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step127584 : Forces 14 118 13 [1,7,0,12,9,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step127585 : Forces 14 118 13 [1,7,0,0,9,10,11,6,12,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad4356916b40f34518828c2),(172,p 0x1b356a1ab48d2c418820c2)] ?_
  decide +kernel

theorem step127586 : Forces 14 118 13 [1,7,0,0,9,10,11,6,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79293 : Forces 14 118 12 [1,7,0,0,9,10,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127583⟩, step127584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127585⟩, True.intro⟩, step127586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79294 : Forces 14 118 12 [1,7,0,0,9,10,0,6,11,4,0,3,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step79295 : Forces 14 118 12 [1,7,0,0,9,10,0,6,0,4,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a088e730b24318818c2)] ?_
  decide +kernel

theorem step41154 : Forces 14 118 11 [1,7,0,0,9,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79291⟩, step79292⟩, True.intro⟩, True.intro⟩, step79293⟩, True.intro⟩, step79294⟩, True.intro⟩, step79295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79296 : Forces 14 118 12 [1,7,0,0,9,0,10,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step127587 : Forces 14 118 13 [1,7,11,0,9,0,10,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127588 : Forces 14 118 13 [1,7,11,12,9,0,10,6,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step158149 : Forces 14 118 14 [1,7,11,0,9,12,10,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158150 : Forces 14 118 14 [1,7,11,13,9,12,10,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step158151 : Forces 14 118 14 [1,7,11,0,9,12,10,6,13,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step158152 : Forces 14 118 14 [1,7,11,0,9,12,10,6,0,4,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step127589 : Forces 14 118 13 [1,7,11,0,9,12,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158151⟩, True.intro⟩, step158152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127590 : Forces 14 118 13 [1,7,11,0,9,0,10,6,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127591 : Forces 14 118 13 [1,7,11,0,9,0,10,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step79297 : Forces 14 118 12 [1,7,11,0,9,0,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127588⟩, True.intro⟩, step127589⟩, True.intro⟩, True.intro⟩, step127590⟩, True.intro⟩, step127591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127592 : Forces 14 118 13 [1,7,0,11,9,0,10,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127593 : Forces 14 118 13 [1,7,12,11,9,0,10,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step127594 : Forces 14 118 13 [1,7,0,11,9,12,10,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49c524c34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step127595 : Forces 14 118 13 [1,7,0,11,9,0,10,6,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127596 : Forces 14 118 13 [1,7,0,11,9,0,10,6,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step79298 : Forces 14 118 12 [1,7,0,11,9,0,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127593⟩, True.intro⟩, True.intro⟩, step127594⟩, True.intro⟩, True.intro⟩, step127595⟩, True.intro⟩, step127596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127597 : Forces 14 118 13 [1,7,0,0,9,11,10,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127598 : Forces 14 118 13 [1,7,12,0,9,11,10,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step127599 : Forces 14 118 13 [1,7,0,12,9,11,10,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step127600 : Forces 14 118 13 [1,7,0,0,9,11,10,6,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127601 : Forces 14 118 13 [1,7,0,0,9,11,10,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step79299 : Forces 14 118 12 [1,7,0,0,9,11,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127598⟩, step127599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127600⟩, True.intro⟩, step127601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79300 : Forces 14 118 12 [1,7,0,0,9,0,10,6,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79301 : Forces 14 118 12 [1,7,0,0,9,0,10,6,0,4,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step41155 : Forces 14 118 11 [1,7,0,0,9,0,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79297⟩, step79298⟩, True.intro⟩, step79299⟩, True.intro⟩, True.intro⟩, step79300⟩, True.intro⟩, step79301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41156 : Forces 14 118 11 [1,7,0,0,9,0,0,6,10,4,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step41157 : Forces 14 118 11 [1,7,0,0,9,0,0,6,0,4,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22029 : Forces 14 118 10 [1,7,0,0,9,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41152⟩, step41153⟩, True.intro⟩, step41154⟩, step41155⟩, True.intro⟩, step41156⟩, True.intro⟩, step41157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41158 : Forces 14 118 11 [1,7,0,0,0,9,0,6,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step79302 : Forces 14 118 12 [1,7,10,0,0,9,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79303 : Forces 14 118 12 [1,7,10,11,0,9,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127602 : Forces 14 118 13 [1,7,10,0,11,9,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127603 : Forces 14 118 13 [1,7,10,12,11,9,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step127604 : Forces 14 118 13 [1,7,10,0,11,9,12,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step127605 : Forces 14 118 13 [1,7,10,0,11,9,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step127606 : Forces 14 118 13 [1,7,10,0,11,9,0,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step79304 : Forces 14 118 12 [1,7,10,0,11,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127603⟩, True.intro⟩, True.intro⟩, step127604⟩, True.intro⟩, step127605⟩, True.intro⟩, step127606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79305 : Forces 14 118 12 [1,7,10,0,0,9,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step79306 : Forces 14 118 12 [1,7,10,0,0,9,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step79307 : Forces 14 118 12 [1,7,10,0,0,9,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41159 : Forces 14 118 11 [1,7,10,0,0,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79303⟩, step79304⟩, True.intro⟩, step79305⟩, True.intro⟩, step79306⟩, True.intro⟩, step79307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41160 : Forces 14 118 11 [1,7,0,10,0,9,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79308 : Forces 14 118 12 [1,7,0,0,10,9,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step79309 : Forces 14 118 12 [1,7,11,0,10,9,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step79310 : Forces 14 118 12 [1,7,0,11,10,9,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(167,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x366ad46cd4a0a94730839441c834518828c2),(333,p 0x1b356a2a52504c839841ca2c418820c2),(334,p 0x1b356a2a525044839839ca2c418820c2)] ?_
  decide +kernel

theorem step127607 : Forces 14 118 13 [1,7,0,0,10,9,11,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127608 : Forces 14 118 13 [1,7,12,0,10,9,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step127609 : Forces 14 118 13 [1,7,0,12,10,9,11,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49c524c34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step127610 : Forces 14 118 13 [1,7,0,0,10,9,11,6,12,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step127611 : Forces 14 118 13 [1,7,0,0,10,9,11,6,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79311 : Forces 14 118 12 [1,7,0,0,10,9,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127608⟩, step127609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127610⟩, True.intro⟩, step127611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79312 : Forces 14 118 12 [1,7,0,0,10,9,0,6,11,4,0,3,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step79313 : Forces 14 118 12 [1,7,0,0,10,9,0,6,0,4,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a088e730b24318818c2)] ?_
  decide +kernel

theorem step41161 : Forces 14 118 11 [1,7,0,0,10,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79309⟩, step79310⟩, True.intro⟩, True.intro⟩, step79311⟩, True.intro⟩, step79312⟩, True.intro⟩, step79313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79314 : Forces 14 118 12 [1,7,0,0,0,9,10,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step79315 : Forces 14 118 12 [1,7,11,0,0,9,10,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step79316 : Forces 14 118 12 [1,7,0,11,0,9,10,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0524e292622414834518828c2),(555,p 0x1b356a2a525029272231482c418820c2),(556,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step127612 : Forces 14 118 13 [1,7,0,0,11,9,10,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step127613 : Forces 14 118 13 [1,7,12,0,11,9,10,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step127614 : Forces 14 118 13 [1,7,0,12,11,9,10,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49c524c34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step127615 : Forces 14 118 13 [1,7,0,0,11,9,10,6,12,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127616 : Forces 14 118 13 [1,7,0,0,11,9,10,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step79317 : Forces 14 118 12 [1,7,0,0,11,9,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127613⟩, step127614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127615⟩, True.intro⟩, step127616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79318 : Forces 14 118 12 [1,7,0,0,0,9,10,6,11,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step79319 : Forces 14 118 12 [1,7,0,0,0,9,10,6,0,4,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step41162 : Forces 14 118 11 [1,7,0,0,0,9,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79315⟩, step79316⟩, step79317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79318⟩, True.intro⟩, step79319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41163 : Forces 14 118 11 [1,7,0,0,0,9,0,6,10,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x6cd5a86ad235682a51cc4cf34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step41164 : Forces 14 118 11 [1,7,0,0,0,9,0,6,0,4,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step22030 : Forces 14 118 10 [1,7,0,0,0,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41159⟩, step41160⟩, step41161⟩, True.intro⟩, step41162⟩, True.intro⟩, step41163⟩, True.intro⟩, step41164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22031 : Forces 14 118 10 [1,7,0,0,0,0,9,6,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step22032 : Forces 14 118 10 [1,7,0,0,0,0,0,6,9,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step22033 : Forces 14 118 10 [1,7,0,0,0,0,0,6,0,4,9,3,2] [] Required := by
  refine priced 10000 [(357,p 0x366a5055144d2c418820c2),(1429,p 0x264a5044f34b1c318818c2),(1428,p 0x4c94a089a59218c6),(1786,p 0x1a59218c6)] ?_
  decide +kernel

theorem step11863 : Forces 14 118 9 [1,7,0,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22027⟩, step22028⟩, step22029⟩, step22030⟩, step22031⟩, True.intro⟩, step22032⟩, True.intro⟩, step22033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4985 : Forces 14 118 8 [1,7,0,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11863
  decide +kernel

end Pure14L118
