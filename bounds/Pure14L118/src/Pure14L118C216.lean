import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7012 : Forces 14 118 9 [1,3,7,0,0,5,0,6,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e62278c41852082902),(2,p 0x36db6a94941320e61e68841842082102),(2,p 0x36daa99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7013 : Forces 14 118 9 [1,3,7,8,0,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6db6cd4a0a9473131ca40e51862883142),(31,p 0x1b6db6cb4a0a9473131ca40e51862883142),(427,p 0x1b6db6ca4a0a92731118a40c51852882942),(183,p 0x1b6db64a4a0992731118a40c51852882942),(183,p 0x6db6d529282641cc4452902946),(122,p 0x6db6d529282641cc3c52902946),(365,p 0xdb6baa4a50447398314a),(244,p 0xdb6aaa4a50447398314a),(61,p 0xd630a92948739c294a),(366,p 0x6318)] ?_
  decide +kernel

theorem step7014 : Forces 14 118 9 [1,3,7,0,8,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1b6db5cb4a0992730839468c41852082902),(2,p 0x6d75494a439ce)] ?_
  decide +kernel

theorem step7015 : Forces 14 118 9 [1,3,7,0,0,5,8,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(129,p 0x1b6db6cd4a05a4e2d262a99041882084102),(1078,p 0xdb6daa525025271e68841842082102),(302,p 0x6db55525281a2108),(215,p 0x6d755525281a2108),(302,p 0x6d755325281a2108)] ?_
  decide +kernel

theorem step7016 : Forces 14 118 9 [1,3,7,0,0,5,0,6,8,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6db35491aa41528e62678c41862083102),(113,p 0x1b6db2d4916a41324e61e68c41862083102),(341,p 0x1b6d7294914a41320e61a48841842082102),(341,p 0x36d94a5111ce61a2108),(1023,p 0xdae52941ce7162108)] ?_
  decide +kernel

theorem step14577 : Forces 14 118 10 [1,3,7,0,0,5,0,6,0,8,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14578 : Forces 14 118 10 [1,3,7,9,0,5,0,6,0,8,0,0,2] [] Required := by
  refine priced 58 [(4,p 0xdb66ad46cb4a0a9273111ca40c51852882942),(2,p 0x1b6cd5a8a94941320e61e3148),(2,p 0x1b356b264a50447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14579 : Forces 14 118 10 [1,3,7,0,9,5,0,6,0,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xdb66ad45cb4a0992730839468c41852082902),(2,p 0xd96b5894a439ce)] ?_
  decide +kernel

theorem step14580 : Forces 14 118 10 [1,3,7,0,0,5,9,6,0,8,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0x6db356a2a525025272268841842082102),(555,p 0x6db356a2a525025271e68841842082102),(556,p 0x6db2d6a2a525025271e58841842082102),(555,p 0x36b96b51525281e2108)] ?_
  decide +kernel

theorem step14581 : Forces 14 118 10 [1,3,7,0,0,5,0,6,9,8,0,0,2] [] Required := by
  refine priced 9998 [(508,p 0xdb66ad435691ab41728e62268c41862083102),(339,p 0xdb66ad42d6916b41528e62268c41852082902),(85,p 0x36d96b51324e61a48841842082102),(85,p 0xd9ab5911ce61a2108),(85,p 0xd96b5911ce61a2108),(1017,p 0x6b18)] ?_
  decide +kernel

theorem step14582 : Forces 14 118 10 [1,3,7,0,0,5,0,6,0,8,9,0,2] [] Required := by
  refine priced 9999 [(41,p 0xd9ac58d628d9a941728e62268c41862083102),(779,p 0xd9ac58d628b96941324e62268a41842082102),(532,p 0xd9ac58d628b94941120e61e68a41842082102),(164,p 0x1b358b2a4a504483986922106),(533,p 0xd630294a)] ?_
  decide +kernel

theorem step14583 : Forces 14 118 10 [1,3,7,0,0,5,0,6,0,8,0,9,2] [] Required := by
  refine collision 0 3 11 13 11 ?_
  decide +kernel

theorem step7017 : Forces 14 118 9 [1,3,7,0,0,5,0,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step14577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14578⟩, step14579⟩, True.intro⟩, step14580⟩, True.intro⟩, step14581⟩, True.intro⟩, step14582⟩, step14583⟩, True.intro⟩
  decide +kernel

theorem step7018 : Forces 14 118 9 [1,3,7,0,0,5,0,6,0,0,8,0,2] [] Required := by
  refine priced 10001 [(625,p 0x1b358b36d96941324e62268c41862083102),(417,p 0x1b358b2ea92941120e61a48841842082102),(833,p 0x1b358b2ea92941120e61a2108)] ?_
  decide +kernel

theorem step7019 : Forces 14 118 9 [1,3,7,0,0,5,0,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 11 13 10 ?_
  decide +kernel

theorem step3103 : Forces 14 118 8 [1,3,7,0,0,5,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7013⟩, step7014⟩, True.intro⟩, step7015⟩, True.intro⟩, step7016⟩, step7017⟩, step7018⟩, step7019⟩, True.intro⟩
  decide +kernel

theorem step7020 : Forces 14 118 9 [1,3,0,7,0,5,0,6,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e622394834518828c2),(2,p 0x36db6a94941320e61e314824418820c2),(2,p 0xdb6aa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7021 : Forces 14 118 9 [1,3,8,7,0,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(165,p 0x1b6db6cb4a0a9273111ca40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51852882942),(1208,p 0x36daea9494111ce61a2948),(275,p 0xdb6aaa4a50447398314a),(110,p 0x36baaa92940739c294a),(275,p 0x36baa992940739c294a)] ?_
  decide +kernel

theorem step7022 : Forces 14 118 9 [1,3,0,7,8,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b6db6cb4a0a92730839441c834618830c2),(645,p 0x1b6db6cb4a0a92730839439c834518828c2),(162,p 0x1b6db5ca4a0992730839439c834518828c2),(322,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step7023 : Forces 14 118 9 [1,3,0,7,0,5,8,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(122,p 0x1b6db6cb4a0524e292622414834518828c2),(488,p 0x1b6db5ca4a04a4e252622394824418820c2),(244,p 0x1b6db54a4a04a4e25261e394824418820c2),(487,p 0xdb6daa525025271e314824418820c2),(244,p 0xdb6baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step7024 : Forces 14 118 9 [1,3,0,7,0,5,0,6,8,0,0,0,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db354916a41524e622394834618830c2),(238,p 0x1b6db2d4914a41324e61a314824418820c2),(381,p 0xdb6b94a49320e61a314824418820c2),(500,p 0x325ad6)] ?_
  decide +kernel

theorem step7025 : Forces 14 118 9 [1,3,0,7,0,5,0,6,0,8,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cd5a8d9a941528e622414834618830c2),(833,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step14584 : Forces 14 118 10 [1,3,0,7,0,5,0,6,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14585 : Forces 14 118 10 [1,3,9,7,0,5,0,6,0,0,8,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step14586 : Forces 14 118 10 [1,3,0,7,9,5,0,6,0,0,8,0,2] [] Required := by
  refine priced 9999 [(58,p 0xd9ac59b6cc4a0b94730939449c844718838c2),(175,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(523,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(174,p 0xd9ac59b5ca4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step14587 : Forces 14 118 10 [1,3,0,7,0,5,9,6,0,0,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ac59b5ca4a04a4e252622394824418820c2),(278,p 0xd9ac59b54a4a04a4e25261e314824418820c2),(278,p 0x6cd62cdaa525025271e314824418820c2),(278,p 0x6cd62cbaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step14588 : Forces 14 118 10 [1,3,0,7,0,5,0,6,9,0,8,0,2] [] Required := by
  refine priced 10000 [(394,p 0xd9ac59b35491aa41728e626414834618830c2),(78,p 0xd9ac59b354916a41324e622394834518828c2),(79,p 0xd9ac59b354916a41324e61e39482c518828c2),(630,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step14589 : Forces 14 118 10 [1,3,0,7,0,5,0,6,0,9,8,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step27771 : Forces 14 118 11 [1,3,0,7,0,5,0,6,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27772 : Forces 14 118 11 [1,3,10,7,0,5,0,6,0,0,8,9,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step27773 : Forces 14 118 11 [1,3,0,7,10,5,0,6,0,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step27774 : Forces 14 118 11 [1,3,0,7,0,5,10,6,0,0,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step90289 : Forces 14 118 13 [1,3,0,7,0,5,0,6,10,0,8,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90290 : Forces 14 118 13 [1,3,12,7,0,5,0,6,10,0,8,9,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step90291 : Forces 14 118 13 [1,3,0,7,12,5,0,6,10,0,8,9,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step90292 : Forces 14 118 13 [1,3,0,7,0,5,12,6,10,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step90293 : Forces 14 118 13 [1,3,0,7,0,5,0,6,10,12,8,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51338 : Forces 14 118 12 [1,3,0,7,0,5,0,6,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step90289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90290⟩, True.intro⟩, step90291⟩, True.intro⟩, step90292⟩, True.intro⟩, True.intro⟩, step90293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27775 : Forces 14 118 11 [1,3,0,7,0,5,0,6,10,0,8,9,2] [] Required := by
  refine advance 11 13 ?_ step51338
  decide +kernel

theorem step27776 : Forces 14 118 11 [1,3,0,7,0,5,0,6,0,10,8,9,2] [] Required := by
  refine priced 10003 [(323,p 0xd9a941728e626414834618830c2),(322,p 0xb94941320e61e31482c418820c2),(323,p 0xa94941320e61e314824418820c2),(322,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step14590 : Forces 14 118 10 [1,3,0,7,0,5,0,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step27771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27772⟩, True.intro⟩, step27773⟩, True.intro⟩, step27774⟩, True.intro⟩, step27775⟩, step27776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7026 : Forces 14 118 9 [1,3,0,7,0,5,0,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step14584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14585⟩, True.intro⟩, step14586⟩, True.intro⟩, step14587⟩, True.intro⟩, step14588⟩, step14589⟩, True.intro⟩, step14590⟩, True.intro⟩
  decide +kernel

theorem step14591 : Forces 14 118 10 [1,3,0,7,0,5,0,6,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14592 : Forces 14 118 10 [1,3,9,7,0,5,0,6,0,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1b65529282241cc3462902946),(1,p 0xdaea94941120e61a3148),(1,p 0xdaea9494111ce61a3148),(1,p 0xdaaa9494111ce61a2948),(1,p 0x36aa64a50447398314a),(1,p 0x2eaa64a50447398314a)] ?_
  decide +kernel

theorem step14593 : Forces 14 118 10 [1,3,0,7,9,5,0,6,0,0,0,8,2] [] Required := by
  refine priced 9999 [(521,p 0x6db6cd4a0a94730939441c834618830c2),(312,p 0x6db5ca4a0992730839441c834618830c2),(104,p 0x5ca52839ce),(417,p 0x2e5294),(104,p 0x5ad6)] ?_
  decide +kernel

theorem step14594 : Forces 14 118 10 [1,3,0,7,0,5,9,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(521,p 0x6db5ca4a0524e252622394824418820c2),(312,p 0x6db54a4a04a4e252622394824418820c2),(105,p 0x6db54a4a04a4e25261e314824418820c2),(312,p 0x36daa525025271e314824418820c2),(104,p 0x36caa525025271e314824418820c2),(313,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step14595 : Forces 14 118 10 [1,3,0,7,0,5,0,6,9,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(238,p 0x6d92d4914a41324e61a314824418820c2),(476,p 0x6d7294914a41320e61a314824418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step14596 : Forces 14 118 10 [1,3,0,7,0,5,0,6,0,9,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step51339 : Forces 14 118 12 [1,3,0,7,0,5,0,6,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51340 : Forces 14 118 12 [1,3,11,7,0,5,0,6,0,0,9,8,2] [] Required := by
  refine priced 10000 [(741,p 0x6d529282641cc3c62902946),(370,p 0x36a94941320e61e3148),(741,p 0x32a9294111ce61a3148),(370,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step51341 : Forces 14 118 12 [1,3,0,7,11,5,0,6,0,0,9,8,2] [] Required := by
  refine priced 12 [(1,p 0x1b6cc4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step51342 : Forces 14 118 12 [1,3,0,7,0,5,11,6,0,0,9,8,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step51343 : Forces 14 118 12 [1,3,0,7,0,5,0,6,11,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step51344 : Forces 14 118 12 [1,3,0,7,0,5,0,6,0,11,9,8,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step27777 : Forces 14 118 11 [1,3,0,7,0,5,0,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step51339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51340⟩, True.intro⟩, step51341⟩, True.intro⟩, step51342⟩, True.intro⟩, step51343⟩, step51344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14597 : Forces 14 118 10 [1,3,0,7,0,5,0,6,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step27777
  decide +kernel

theorem step7027 : Forces 14 118 9 [1,3,0,7,0,5,0,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step14591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14592⟩, True.intro⟩, step14593⟩, True.intro⟩, step14594⟩, True.intro⟩, step14595⟩, step14596⟩, step14597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3104 : Forces 14 118 8 [1,3,0,7,0,5,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7021⟩, True.intro⟩, step7022⟩, True.intro⟩, step7023⟩, True.intro⟩, step7024⟩, step7025⟩, step7026⟩, step7027⟩, True.intro⟩
  decide +kernel

theorem step7028 : Forces 14 118 9 [1,3,0,0,7,5,0,6,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e610728f34518828c2),(2,p 0x36db6a94941320e60e728d24418820c2),(2,p 0x1b6d54c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7029 : Forces 14 118 9 [1,3,8,0,7,5,0,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step7030 : Forces 14 118 9 [1,3,0,8,7,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b6db6cb4a0a92730839441c834618830c2),(645,p 0x1b6db6cb4a0a92730839439c834518828c2),(162,p 0x1b6db5ca4a0992730839439c834518828c2),(322,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step7031 : Forces 14 118 9 [1,3,0,0,7,5,8,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(238,p 0x1b6db6cd4a06a4e2d2616929544818840c2),(714,p 0x6db6d5292812938d24418820c2),(477,p 0x36daa99294091c318818c2)] ?_
  decide +kernel

theorem step7032 : Forces 14 118 9 [1,3,0,0,7,5,0,6,8,0,0,0,2] [] Required := by
  refine priced 10000 [(142,p 0x1b6db35491aa41728e614729134618830c2),(284,p 0x1b6db35491aa41524e612729134618830c2),(141,p 0x1b6db35491aa41524e612728f34618830c2),(142,p 0x1b6db354918a41524e612728d34618830c2),(497,p 0x1b6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step14598 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,8,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14599 : Forces 14 118 10 [1,3,9,0,7,5,0,6,0,8,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14600 : Forces 14 118 10 [1,3,0,9,7,5,0,6,0,8,0,0,2] [] Required := by
  refine priced 82 [(1,p 0xdb66ad46cb4a0a92730839439c834618830c2),(6,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0xdb66ad45ca4a0890730839439c834518828c2)] ?_
  decide +kernel

theorem step14601 : Forces 14 118 10 [1,3,0,0,7,5,9,6,0,8,0,0,2] [] Required := by
  refine priced 10001 [(427,p 0xdb66ad46cc4a05a4e29261492913c718838c2),(171,p 0x36d9ab517292812938d24418820c2),(200,p 0x36d9ab515292812938d24418820c2),(171,p 0x36d9ab515292812938d1c318818c2),(285,p 0x6cb5ac4a521c318818c2),(1168,p 0x365ad6)] ?_
  decide +kernel

theorem step14602 : Forces 14 118 10 [1,3,0,0,7,5,0,6,9,8,0,0,2] [] Required := by
  refine priced 12 [(1,p 0xdb66ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step14603 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,8,9,0,2] [] Required := by
  refine priced 10005 [(385,p 0xd9ac58d628d9a941728e612729134618830c2),(769,p 0xd9ac58d628b94941120e610728d24418820c2),(256,p 0x6b181c318818c2)] ?_
  decide +kernel

theorem step27778 : Forces 14 118 11 [1,3,0,0,7,5,0,6,0,8,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27779 : Forces 14 118 11 [1,3,10,0,7,5,0,6,0,8,0,9,2] [] Required := by
  refine priced 9998 [(500,p 0x366ad46cb4a0a94730939488c41862083102),(333,p 0x366ad45ca4a0990730839468a41852082902),(1167,p 0x16b5894a439ce),(333,p 0xb5ac4a52),(1167,p 0x5ad6)] ?_
  decide +kernel

theorem step27780 : Forces 14 118 11 [1,3,0,10,7,5,0,6,0,8,0,9,2] [] Required := by
  refine priced 10003 [(171,p 0x366ad46cd4a0a92730839441c834618830c2),(256,p 0x366ad46cb4a0a92730839441c834518828c2),(342,p 0x366ad46cb4a0a90730839439c82c518828c2),(257,p 0x366ad45ca4a0990730839439c82c518828c2),(171,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step27781 : Forces 14 118 11 [1,3,0,0,7,5,10,6,0,8,0,9,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930d24418820c2),(834,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step27782 : Forces 14 118 11 [1,3,0,0,7,5,0,6,10,8,0,9,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step27783 : Forces 14 118 11 [1,3,0,0,7,5,0,6,0,8,10,9,2] [] Required := by
  refine priced 10004 [(488,p 0xd9a941528e612729134618830c2),(244,p 0xb94941120e610728d2c418820c2),(366,p 0xa94941120e610728d24318818c2),(975,p 0x18c6)] ?_
  decide +kernel

theorem step14604 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step27778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27779⟩, step27780⟩, True.intro⟩, True.intro⟩, step27781⟩, True.intro⟩, step27782⟩, True.intro⟩, step27783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7033 : Forces 14 118 9 [1,3,0,0,7,5,0,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step14598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14599⟩, step14600⟩, True.intro⟩, True.intro⟩, step14601⟩, True.intro⟩, step14602⟩, True.intro⟩, step14603⟩, step14604⟩, True.intro⟩
  decide +kernel

theorem step14605 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14606 : Forces 14 118 10 [1,3,9,0,7,5,0,6,0,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14607 : Forces 14 118 10 [1,3,0,9,7,5,0,6,0,0,8,0,2] [] Required := by
  refine priced 9999 [(58,p 0xd9ac59b6cc4a0b94730939449c844718838c2),(175,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(523,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(174,p 0xd9ac59b5ca4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step14608 : Forces 14 118 10 [1,3,0,0,7,5,9,6,0,0,8,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step14609 : Forces 14 118 10 [1,3,0,0,7,5,0,6,9,0,8,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step14610 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,9,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0xd9ac58d628d9a941728e612729134618830c2),(769,p 0xd9ac58d628b94941120e610728d24418820c2),(256,p 0x6b181c318818c2)] ?_
  decide +kernel

theorem step27784 : Forces 14 118 11 [1,3,0,0,7,5,0,6,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step27785 : Forces 14 118 11 [1,3,10,0,7,5,0,6,0,0,8,9,2] [] Required := by
  refine priced 11 [(1,p 0x1b5ca4a0990730839468a41852082902),(1,p 0x2e992940839c2908),(1,p 0x154c94a039ce),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step27786 : Forces 14 118 11 [1,3,0,10,7,5,0,6,0,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step27787 : Forces 14 118 11 [1,3,0,0,7,5,10,6,0,0,8,9,2] [] Required := by
  refine priced 10004 [(323,p 0xdb65250252712930f34518828c2),(645,p 0x36a92940d1c318818c2),(1613,p 0x2e992940b1c318818c2),(645,p 0x5494a42908)] ?_
  decide +kernel

theorem step27788 : Forces 14 118 11 [1,3,0,0,7,5,0,6,10,0,8,9,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa41524e612728f34618830c2),(1,p 0x1b354916a41524e612728f34518828c2),(1,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step27789 : Forces 14 118 11 [1,3,0,0,7,5,0,6,0,10,8,9,2] [] Required := by
  refine priced 99 [(2,p 0xd9a941528e612729134618830c2),(2,p 0xd9a941524e612728f34618830c2),(7,p 0xb94941120e610728d24418820c2),(3,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step14611 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step27784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27785⟩, step27786⟩, True.intro⟩, True.intro⟩, step27787⟩, True.intro⟩, step27788⟩, step27789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7034 : Forces 14 118 9 [1,3,0,0,7,5,0,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step14605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14606⟩, step14607⟩, True.intro⟩, True.intro⟩, step14608⟩, True.intro⟩, step14609⟩, step14610⟩, True.intro⟩, step14611⟩, True.intro⟩
  decide +kernel

theorem step14612 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step14613 : Forces 14 118 10 [1,3,9,0,7,5,0,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14614 : Forces 14 118 10 [1,3,0,9,7,5,0,6,0,0,0,8,2] [] Required := by
  refine priced 9999 [(521,p 0x6db6cd4a0a94730939441c834618830c2),(312,p 0x6db5ca4a0992730839441c834618830c2),(104,p 0x5ca52839ce),(417,p 0x2e5294),(104,p 0x5ad6)] ?_
  decide +kernel

theorem step14615 : Forces 14 118 10 [1,3,0,0,7,5,9,6,0,0,0,8,2] [] Required := by
  refine priced 9997 [(182,p 0x6db6cd4a0524e292614929134618830c2),(30,p 0x6db6cd4a0524e292612929134618830c2),(91,p 0x6db6cd4a04a4e252612929134618830c2),(30,p 0x36db66a50252712930d34618830c2),(182,p 0x36dae5a50252712930d34418820c2),(606,p 0x1b6d5292812938d24418820c2),(303,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step14616 : Forces 14 118 10 [1,3,0,0,7,5,0,6,9,0,0,8,2] [] Required := by
  refine priced 9998 [(56,p 0x6db35491aa41728e614729134618830c2),(281,p 0x6db35491aa41528e612729134618830c2),(112,p 0x6db354918a41524e612729134618830c2),(225,p 0x6db354918a41524e612728d34618830c2),(56,p 0x6db354918a41524e612728d34518828c2),(450,p 0x6ca52888e73091c318818c2),(224,p 0x5ad6)] ?_
  decide +kernel

theorem step51345 : Forces 14 118 12 [1,3,0,0,7,5,0,6,0,9,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134634 : Forces 14 118 14 [1,3,11,0,7,5,0,6,0,9,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step134635 : Forces 14 118 14 [1,3,11,13,7,5,0,6,0,9,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step134636 : Forces 14 118 14 [1,3,11,0,7,5,13,6,0,9,0,8,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a365a50292714930949488c41862083102),(715,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step134637 : Forces 14 118 14 [1,3,11,0,7,5,0,6,13,9,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step181004 : Forces 14 118 17 [1,3,11,0,7,5,0,6,0,9,13,8,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step181005 : Forces 14 118 17 [1,3,11,16,7,5,0,6,0,9,13,8,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step181006 : Forces 14 118 17 [1,3,11,0,7,5,16,6,0,9,13,8,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step181007 : Forces 14 118 17 [1,3,11,0,7,5,0,6,16,9,13,8,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step174093 : Forces 14 118 16 [1,3,11,0,7,5,0,6,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step181004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181005⟩, True.intro⟩, True.intro⟩, step181006⟩, True.intro⟩, step181007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161568 : Forces 14 118 15 [1,3,11,0,7,5,0,6,0,9,13,8,2] [] Required := by
  refine advance 0 3 ?_ step174093
  decide +kernel

theorem step134638 : Forces 14 118 14 [1,3,11,0,7,5,0,6,0,9,13,8,2] [] Required := by
  refine advance 1 3 ?_ step161568
  decide +kernel

theorem step90294 : Forces 14 118 13 [1,3,11,0,7,5,0,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step134634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134635⟩, True.intro⟩, True.intro⟩, step134636⟩, True.intro⟩, step134637⟩, True.intro⟩, step134638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51346 : Forces 14 118 12 [1,3,11,0,7,5,0,6,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step90294
  decide +kernel

theorem step51347 : Forces 14 118 12 [1,3,0,11,7,5,0,6,0,9,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step51348 : Forces 14 118 12 [1,3,0,0,7,5,11,6,0,9,0,8,2] [] Required := by
  refine priced 10006 [(556,p 0x366ad46cb4a0524e252612929134618830c2),(1111,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step51349 : Forces 14 118 12 [1,3,0,0,7,5,0,6,11,9,0,8,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step134639 : Forces 14 118 14 [1,3,0,0,7,5,0,6,0,9,11,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step161569 : Forces 14 118 15 [1,3,13,0,7,5,0,6,0,9,11,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161570 : Forces 14 118 15 [1,3,13,14,7,5,0,6,0,9,11,8,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step161571 : Forces 14 118 15 [1,3,13,0,7,5,14,6,0,9,11,8,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step161572 : Forces 14 118 15 [1,3,13,0,7,5,0,6,14,9,11,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134640 : Forces 14 118 14 [1,3,13,0,7,5,0,6,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step161569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161570⟩, True.intro⟩, True.intro⟩, step161571⟩, True.intro⟩, step161572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134641 : Forces 14 118 14 [1,3,0,13,7,5,0,6,0,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step134642 : Forces 14 118 14 [1,3,0,0,7,5,13,6,0,9,11,8,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step134643 : Forces 14 118 14 [1,3,0,0,7,5,0,6,13,9,11,8,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step90295 : Forces 14 118 13 [1,3,0,0,7,5,0,6,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step134639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134640⟩, step134641⟩, True.intro⟩, True.intro⟩, step134642⟩, True.intro⟩, step134643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51350 : Forces 14 118 12 [1,3,0,0,7,5,0,6,0,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step90295
  decide +kernel

theorem step27790 : Forces 14 118 11 [1,3,0,0,7,5,0,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step51345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51346⟩, step51347⟩, True.intro⟩, True.intro⟩, step51348⟩, True.intro⟩, step51349⟩, True.intro⟩, step51350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14617 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,9,0,8,2] [] Required := by
  refine advance 11 13 ?_ step27790
  decide +kernel

theorem step51351 : Forces 14 118 12 [1,3,0,0,7,5,0,6,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51352 : Forces 14 118 12 [1,3,11,0,7,5,0,6,0,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step51353 : Forces 14 118 12 [1,3,0,11,7,5,0,6,0,0,9,8,2] [] Required := by
  refine priced 12 [(1,p 0x1b6cc4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step51354 : Forces 14 118 12 [1,3,0,0,7,5,11,6,0,0,9,8,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step51355 : Forces 14 118 12 [1,3,0,0,7,5,0,6,11,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step134644 : Forces 14 118 14 [1,3,0,0,7,5,0,6,0,11,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step134645 : Forces 14 118 14 [1,3,13,0,7,5,0,6,0,11,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step134646 : Forces 14 118 14 [1,3,0,13,7,5,0,6,0,11,9,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step134647 : Forces 14 118 14 [1,3,0,0,7,5,13,6,0,11,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step134648 : Forces 14 118 14 [1,3,0,0,7,5,0,6,13,11,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step90296 : Forces 14 118 13 [1,3,0,0,7,5,0,6,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step134644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134645⟩, step134646⟩, True.intro⟩, True.intro⟩, step134647⟩, True.intro⟩, step134648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51356 : Forces 14 118 12 [1,3,0,0,7,5,0,6,0,11,9,8,2] [] Required := by
  refine advance 4 6 ?_ step90296
  decide +kernel

theorem step27791 : Forces 14 118 11 [1,3,0,0,7,5,0,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step51351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51352⟩, step51353⟩, True.intro⟩, True.intro⟩, step51354⟩, True.intro⟩, step51355⟩, step51356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14618 : Forces 14 118 10 [1,3,0,0,7,5,0,6,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step27791
  decide +kernel

theorem step7035 : Forces 14 118 9 [1,3,0,0,7,5,0,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step14612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14613⟩, step14614⟩, True.intro⟩, True.intro⟩, step14615⟩, True.intro⟩, step14616⟩, step14617⟩, step14618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3105 : Forces 14 118 8 [1,3,0,0,7,5,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7029⟩, step7030⟩, True.intro⟩, True.intro⟩, step7031⟩, True.intro⟩, step7032⟩, step7033⟩, step7034⟩, step7035⟩, True.intro⟩
  decide +kernel

theorem step3106 : Forces 14 118 8 [1,3,0,0,0,5,7,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

end Pure14L118
