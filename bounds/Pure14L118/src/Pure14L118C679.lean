import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4220 : Forces 14 118 8 [1,0,0,0,0,0,0,3,0,5,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0aa689e6962882),(2,p 0x366ad454a4a09a279a4922082),(2,p 0x6ad64c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19042 : Forces 14 118 10 [1,7,0,0,0,0,0,3,0,5,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step36011 : Forces 14 118 11 [1,7,9,0,0,0,0,3,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step36012 : Forces 14 118 11 [1,7,9,10,0,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946)] ?_
  decide +kernel

theorem step68294 : Forces 14 118 12 [1,7,9,0,10,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68295 : Forces 14 118 12 [1,7,9,11,10,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873103186),(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step114691 : Forces 14 118 13 [1,7,9,0,10,11,0,3,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114692 : Forces 14 118 13 [1,7,9,12,10,11,0,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step114693 : Forces 14 118 13 [1,7,9,0,10,11,12,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c68a41842082102),(1,p 0x6cd5a8a94940a49c58a41842082102)] ?_
  decide +kernel

theorem step114694 : Forces 14 118 13 [1,7,9,0,10,11,0,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step114695 : Forces 14 118 13 [1,7,9,0,10,11,0,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68296 : Forces 14 118 12 [1,7,9,0,10,11,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step114691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114692⟩, True.intro⟩, True.intro⟩, step114693⟩, True.intro⟩, step114694⟩, True.intro⟩, step114695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68297 : Forces 14 118 12 [1,7,9,0,10,0,11,3,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e44831468a41842082102)] ?_
  decide +kernel

theorem step68298 : Forces 14 118 12 [1,7,9,0,10,0,0,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step68299 : Forces 14 118 12 [1,7,9,0,10,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36013 : Forces 14 118 11 [1,7,9,0,10,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step68294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68295⟩, True.intro⟩, step68296⟩, step68297⟩, True.intro⟩, step68298⟩, True.intro⟩, step68299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68300 : Forces 14 118 12 [1,7,9,0,0,10,0,3,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68301 : Forces 14 118 12 [1,7,9,11,0,10,0,3,0,5,0,4,2] [] Required := by
  refine priced 10000 [(353,p 0x366ad46cd4a0a94731320a40c51862883142),(118,p 0xd9ab51729282641cc3c62902946),(705,p 0x6cd5a8a94941320e61e3148),(118,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step114696 : Forces 14 118 13 [1,7,9,0,11,10,0,3,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114697 : Forces 14 118 13 [1,7,9,12,11,10,0,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step114698 : Forces 14 118 13 [1,7,9,0,11,10,12,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c68a41842082102),(1,p 0x6cd5a8a94940a49c58a41842082102)] ?_
  decide +kernel

theorem step114699 : Forces 14 118 13 [1,7,9,0,11,10,0,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step114700 : Forces 14 118 13 [1,7,9,0,11,10,0,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68302 : Forces 14 118 12 [1,7,9,0,11,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step114696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114697⟩, True.intro⟩, True.intro⟩, step114698⟩, True.intro⟩, step114699⟩, True.intro⟩, step114700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68303 : Forces 14 118 12 [1,7,9,0,0,10,11,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262268a41842082102),(1,p 0x1b356a2a525025271e68841842082102)] ?_
  decide +kernel

theorem step68304 : Forces 14 118 12 [1,7,9,0,0,10,0,3,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step68305 : Forces 14 118 12 [1,7,9,0,0,10,0,3,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36014 : Forces 14 118 11 [1,7,9,0,0,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step68300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68301⟩, step68302⟩, True.intro⟩, step68303⟩, True.intro⟩, step68304⟩, True.intro⟩, step68305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36015 : Forces 14 118 11 [1,7,9,0,0,0,10,3,0,5,0,4,2] [] Required := by
  refine priced 10001 [(233,p 0x6cd5a8b94940a49c8a278a41852082902),(232,p 0x6cd5a8a94940a49c8a258a41852082902),(930,p 0x6cd5a8a94940a49c8a258841842082102),(233,p 0x6cd5a8a94940a49c89e58841842082102)] ?_
  decide +kernel

theorem step36016 : Forces 14 118 11 [1,7,9,0,0,0,0,3,10,5,0,4,2] [] Required := by
  refine priced 10000 [(182,p 0x6cd5a86ad235682eaa278c41852082902),(545,p 0x6cd5a86ad22d682a9a278c41852082902),(182,p 0x6cd5a86ad22d682a9a268a41852082902),(364,p 0x2d6b226962108)] ?_
  decide +kernel

theorem step36017 : Forces 14 118 11 [1,7,9,0,0,0,0,3,0,5,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19043 : Forces 14 118 10 [1,7,9,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step36011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36012⟩, step36013⟩, step36014⟩, step36015⟩, True.intro⟩, step36016⟩, True.intro⟩, step36017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19044 : Forces 14 118 10 [1,7,0,9,0,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 10001 [(32,p 0xd9ab51b35282aaa2414834618830c2),(63,p 0xd9ab51b35282aaa2414834518828c2),(286,p 0xd9ab51b31282aaa2414834518828c2),(32,p 0xd9ab51b31282a9a2414834518828c2),(63,p 0xd9ab51b31282a99e31482c518828c2),(667,p 0xd9ab51529282689e31482c418820c2),(95,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step36018 : Forces 14 118 11 [1,7,0,0,9,0,0,3,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step68306 : Forces 14 118 12 [1,7,10,0,9,0,0,3,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step68307 : Forces 14 118 12 [1,7,10,11,9,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873103186),(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step114701 : Forces 14 118 13 [1,7,10,0,9,11,0,3,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114702 : Forces 14 118 13 [1,7,10,12,9,11,0,3,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step114703 : Forces 14 118 13 [1,7,10,0,9,11,12,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c68a41842082102),(1,p 0x6cd5a8a94940a49c58a41842082102)] ?_
  decide +kernel

theorem step114704 : Forces 14 118 13 [1,7,10,0,9,11,0,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step114705 : Forces 14 118 13 [1,7,10,0,9,11,0,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step68308 : Forces 14 118 12 [1,7,10,0,9,11,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step114701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114702⟩, True.intro⟩, True.intro⟩, step114703⟩, True.intro⟩, step114704⟩, True.intro⟩, step114705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68309 : Forces 14 118 12 [1,7,10,0,9,0,11,3,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e44831468a41842082102)] ?_
  decide +kernel

theorem step68310 : Forces 14 118 12 [1,7,10,0,9,0,0,3,11,5,0,4,2] [] Required := by
  refine priced 10005 [(81,p 0x366ad435691ab41554931478c41862083102),(326,p 0x366ad435691ab41554931468c41852082902),(569,p 0x366ad4316916b4154c831468c41852082902),(162,p 0x22318c)] ?_
  decide +kernel

theorem step68311 : Forces 14 118 12 [1,7,10,0,9,0,0,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36019 : Forces 14 118 11 [1,7,10,0,9,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step68306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68307⟩, True.intro⟩, step68308⟩, step68309⟩, True.intro⟩, step68310⟩, True.intro⟩, step68311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36020 : Forces 14 118 11 [1,7,0,10,9,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a8d9a94154c8314418834518828c2),(278,p 0x6cd5a8d9894154c8314418834518828c2),(277,p 0x6cd5a8b94941344831431882c518828c2),(278,p 0x6cd5a8a94941344831431882c418820c2)] ?_
  decide +kernel

theorem step68312 : Forces 14 118 12 [1,7,0,0,9,10,0,3,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step68313 : Forces 14 118 12 [1,7,11,0,9,10,0,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step68314 : Forces 14 118 12 [1,7,0,11,9,10,0,3,0,5,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad46cd4a0a94730939441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step68315 : Forces 14 118 12 [1,7,0,0,9,10,11,3,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab515292814938d24418820c2)] ?_
  decide +kernel

theorem step68316 : Forces 14 118 12 [1,7,0,0,9,10,0,3,11,5,0,4,2] [] Required := by
  refine collision 4 6 7 10 19 ?_
  decide +kernel

theorem step68317 : Forces 14 118 12 [1,7,0,0,9,10,0,3,0,5,11,4,2] [] Required := by
  refine priced 10006 [(455,p 0xd9a941524e612729134618830c2),(909,p 0xa94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step36021 : Forces 14 118 11 [1,7,0,0,9,10,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step68312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68313⟩, step68314⟩, True.intro⟩, True.intro⟩, step68315⟩, True.intro⟩, step68316⟩, True.intro⟩, step68317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36022 : Forces 14 118 11 [1,7,0,0,9,0,10,3,0,5,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8b96940a49c890628d2c418820c2),(715,p 0x6cd5a8a94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step36023 : Forces 14 118 11 [1,7,0,0,9,0,0,3,10,5,0,4,2] [] Required := by
  refine priced 115 [(3,p 0x6cd5a86ad235682ea94629134618830c2),(2,p 0x6cd5a86ad235682e990628f34518828c2),(3,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step36024 : Forces 14 118 11 [1,7,0,0,9,0,0,3,0,5,10,4,2] [] Required := by
  refine priced 10001 [(513,p 0x1b35282a990629134518828c2),(256,p 0x15292826890628d2c418820c2),(513,p 0x1325282278c628b1c318818c2),(513,p 0x1325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step19045 : Forces 14 118 10 [1,7,0,0,9,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step36018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36019⟩, step36020⟩, True.intro⟩, step36021⟩, step36022⟩, True.intro⟩, step36023⟩, True.intro⟩, step36024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36025 : Forces 14 118 11 [1,7,0,0,0,9,0,3,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step68318 : Forces 14 118 12 [1,7,10,0,0,9,0,3,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68319 : Forces 14 118 12 [1,7,10,11,0,9,0,3,0,5,0,4,2] [] Required := by
  refine priced 10000 [(353,p 0x366ad46cd4a0a94731320a40c51862883142),(118,p 0xd9ab51729282641cc3c62902946),(705,p 0x6cd5a8a94941320e61e3148),(118,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step114706 : Forces 14 118 13 [1,7,10,0,11,9,0,3,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114707 : Forces 14 118 13 [1,7,10,12,11,9,0,3,0,5,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step114708 : Forces 14 118 13 [1,7,10,0,11,9,12,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41842082102),(1,p 0x6cd5a8a94940949c68841842082102)] ?_
  decide +kernel

theorem step114709 : Forces 14 118 13 [1,7,10,0,11,9,0,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step114710 : Forces 14 118 13 [1,7,10,0,11,9,0,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step68320 : Forces 14 118 12 [1,7,10,0,11,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step114706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114707⟩, True.intro⟩, True.intro⟩, step114708⟩, True.intro⟩, step114709⟩, True.intro⟩, step114710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68321 : Forces 14 118 12 [1,7,10,0,0,9,11,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262268a41842082102),(1,p 0x1b356a2a525025271e68841842082102)] ?_
  decide +kernel

theorem step68322 : Forces 14 118 12 [1,7,10,0,0,9,0,3,11,5,0,4,2] [] Required := by
  refine priced 102 [(4,p 0x366ad435691ab41528e62688c41862083102),(3,p 0x366ad435691ab41528e62268c41852082902),(2,p 0xd9ab51324e61a68841842082102),(2,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step68323 : Forces 14 118 12 [1,7,10,0,0,9,0,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36026 : Forces 14 118 11 [1,7,10,0,0,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step68318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68319⟩, step68320⟩, True.intro⟩, step68321⟩, True.intro⟩, step68322⟩, True.intro⟩, step68323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36027 : Forces 14 118 11 [1,7,0,10,0,9,0,3,0,5,0,4,2] [] Required := by
  refine priced 10000 [(353,p 0x6cd5a8d9a941528e626414834618830c2),(118,p 0x6cd5a8a94941320e61e31482c418820c2),(705,p 0x6cd5a8a94941320e61e314824418820c2),(118,p 0x6cd5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step68324 : Forces 14 118 12 [1,7,0,0,10,9,0,3,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step68325 : Forces 14 118 12 [1,7,11,0,10,9,0,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step68326 : Forces 14 118 12 [1,7,0,11,10,9,0,3,0,5,0,4,2] [] Required := by
  refine priced 10004 [(278,p 0x366ad46cd4a0a94730939441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step68327 : Forces 14 118 12 [1,7,0,0,10,9,11,3,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab515292814938d24418820c2)] ?_
  decide +kernel

theorem step68328 : Forces 14 118 12 [1,7,0,0,10,9,0,3,11,5,0,4,2] [] Required := by
  refine collision 4 6 7 10 19 ?_
  decide +kernel

theorem step68329 : Forces 14 118 12 [1,7,0,0,10,9,0,3,0,5,11,4,2] [] Required := by
  refine priced 10006 [(455,p 0xd9a941524e612729134618830c2),(909,p 0xa94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step36028 : Forces 14 118 11 [1,7,0,0,10,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step68324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68325⟩, step68326⟩, True.intro⟩, True.intro⟩, step68327⟩, True.intro⟩, step68328⟩, True.intro⟩, step68329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36029 : Forces 14 118 11 [1,7,0,0,0,9,10,3,0,5,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(527,p 0x366ad454a4a0524e44d24418820c2),(526,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step36030 : Forces 14 118 11 [1,7,0,0,0,9,0,3,10,5,0,4,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36031 : Forces 14 118 11 [1,7,0,0,0,9,0,3,0,5,10,4,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step19046 : Forces 14 118 10 [1,7,0,0,0,9,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step36025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36026⟩, step36027⟩, step36028⟩, True.intro⟩, step36029⟩, True.intro⟩, step36030⟩, True.intro⟩, step36031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19047 : Forces 14 118 10 [1,7,0,0,0,0,9,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(204,p 0xd9ab51b35281693954d134518828c2),(612,p 0xd9ab515292814939144d2c418820c2),(613,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step19048 : Forces 14 118 10 [1,7,0,0,0,0,0,3,9,5,0,4,2] [] Required := by
  refine priced 9999 [(131,p 0xd9ab50d5a46ad05d54cf34518828c2),(196,p 0xd9ab50d5a462d055544f34518828c2),(392,p 0xd9ab50d5a45ad055344f34518828c2),(196,p 0xd9ab50d5a45ad055344d2c518828c2),(65,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step19049 : Forces 14 118 10 [1,7,0,0,0,0,0,3,0,5,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x2e5a504d144d2c418820c2)] ?_
  decide +kernel

theorem step9937 : Forces 14 118 9 [1,7,0,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step19042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19043⟩, step19044⟩, step19045⟩, step19046⟩, step19047⟩, True.intro⟩, step19048⟩, True.intro⟩, step19049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4221 : Forces 14 118 8 [1,7,0,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9937
  decide +kernel

theorem step4222 : Forces 14 118 8 [1,0,7,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(238,p 0x1b356a366a505554cf18831a3082),(119,p 0x1b356a366a5055544d1883162882),(238,p 0x1b356a2a52504d144b1483122082),(715,p 0x1b356a2a52504d13cb1483122082),(476,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step4223 : Forces 14 118 8 [1,0,0,7,0,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step4224 : Forces 14 118 8 [1,0,0,0,7,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(345,p 0x1b356a366a5055324c51e6962882),(115,p 0x1b356a366a5055320c51a6962882),(689,p 0x1b356a2a52504d120c51a5922082),(58,p 0x1b356a2a525045120c51658e1882),(287,p 0x38a1082)] ?_
  decide +kernel

theorem step4225 : Forces 14 118 8 [1,0,0,0,0,7,0,3,0,5,0,4,2] [] Required := by
  refine priced 10004 [(388,p 0x1b356a366a5054a3989a269a3082),(38,p 0x1b356a2a52504c839889a4922082),(543,p 0x1b356a2a52504c839879a4922082),(39,p 0x1b356a2a52504c839879a48e1882),(116,p 0x1b356a2a525044839879a48e1882),(155,p 0x1b356a2a525044839869648e1882),(620,p 0x38a1082)] ?_
  decide +kernel

theorem step4226 : Forces 14 118 8 [1,0,0,0,0,0,7,3,0,5,0,4,2] [] Required := by
  refine priced 10000 [(46,p 0x1b356a366a5035272aaa289a3082),(139,p 0x1b356a366a5035272a9a27962882),(602,p 0x1b356a2a525029272289a5922082),(602,p 0x1b356a2a52502527227964922082),(602,p 0xa1082)] ?_
  decide +kernel

theorem step4227 : Forces 14 118 8 [1,0,0,0,0,0,0,3,7,5,0,4,2] [] Required := by
  refine priced 10001 [(70,p 0x1b356a1ab48d5a0caa9a679a3082),(71,p 0x1b356a1ab48d5a0aa689e6962882),(598,p 0x1b356a1ab48b5a0aa689e6962882),(71,p 0x1b356a1ab48b5a09a669a6922082),(105,p 0xd5ac9a66964922082),(36,p 0xd5ac89e69248e1882),(317,p 0xd5ac89e69238e1882),(35,p 0x6ad618c61238e1882),(598,p 0xa1082)] ?_
  decide +kernel

theorem step4228 : Forces 14 118 8 [1,0,0,0,0,0,0,3,0,5,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0aa689e6962882),(2,p 0x54a4a09a279a4922082),(2,p 0x4c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1922 : Forces 14 118 7 [1,0,0,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step4220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4221⟩, step4222⟩, step4223⟩, step4224⟩, step4225⟩, step4226⟩, True.intro⟩, step4227⟩, True.intro⟩, step4228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1028 : Forces 14 118 6 [1,0,0,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine advance 11 13 ?_ step1922
  decide +kernel

theorem step1029 : Forces 14 118 6 [1,0,0,0,0,0,0,3,0,0,5,4,2] [] Required := by
  refine priced 10005 [(455,p 0x1b6cd4a0aa68a26962882),(795,p 0x1b4c94a08a269648e1882),(114,p 0x174c94a089e69648e1882),(227,p 0x174c94a089a69648e1882),(114,p 0x174c94a089a69638a1082),(795,p 0x4c94a079a59238a1082)] ?_
  decide +kernel

theorem step391 : Forces 14 118 5 [1,0,0,0,0,0,0,0,3,0,0,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b6db35492eaa689e6962882),(2,p 0x1b6db29492a9a279a4922082),(2,p 0x6db294a2689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1923 : Forces 14 118 7 [1,4,0,0,0,0,0,0,3,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6d9aa49755344f34518828c2),(2,p 0xdb6d94a4954d13cd24418820c2),(2,p 0x36d94a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4229 : Forces 14 118 8 [1,4,6,0,0,0,0,0,3,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa9a278c41852082902),(2,p 0x6db6ca524aa689e68841842082102),(2,p 0x1b6ca5289a279a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4230 : Forces 14 118 8 [1,4,6,7,0,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(80,p 0x36db66a926d54d31ca40c51862883142),(16,p 0x36db66a925d54d31ca40c51862883142),(605,p 0x36db66a925d54d11ca40c51852882942),(127,p 0xdb6d98a4954d33c62902946),(159,p 0x6db64b5249a699e2948),(32,p 0x6db54a5249a679a2948),(255,p 0x6db294a2689e314a),(1401,p 0x6318)] ?_
  decide +kernel

theorem step4231 : Forces 14 118 8 [1,4,6,0,7,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10005 [(138,p 0x36db66a925d54c931478c41862083102),(690,p 0x36db66a925d54c831478c41852082902),(69,p 0x36db66a925d54c731468a41852082902),(137,p 0x6d7294a2679a318a),(345,p 0x6cb5ac99e318c),(207,p 0x1b2d6b1e318c),(345,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step4232 : Forces 14 118 8 [1,4,6,0,0,7,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(333,p 0x36db66a925d528e62678c41862083102),(223,p 0x36db66a9255524e61e68c41852082902),(166,p 0x36dae5a9255320e61e58841842082102),(278,p 0x36dae52924d31ce61a48841842082102),(444,p 0xdb6a94a4933c73986922106),(167,p 0x36daa52924cf1ce61a2108),(445,p 0x36caa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step4233 : Forces 14 118 8 [1,4,6,0,0,0,7,0,3,0,0,0,2] [] Required := by
  refine priced 10002 [(313,p 0x36db66a925ca41c9a678c41852082902),(208,p 0x36db66a9254a41c99e68a41852082902),(417,p 0x36dae5a924c941c79e58841842082102),(416,p 0x36dae52924c941c79e58841842082102),(521,p 0xdaea94a4894207962108),(521,p 0xdae529421081a294a),(208,p 0x1b2d6b1a294a)] ?_
  decide +kernel

theorem step4234 : Forces 14 118 8 [1,4,6,0,0,0,0,7,3,0,0,0,2] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step4235 : Forces 14 118 8 [1,4,6,0,0,0,0,0,3,7,0,0,2] [] Required := by
  refine collision 1 3 8 10 10 ?_
  decide +kernel

theorem step4236 : Forces 14 118 8 [1,4,6,0,0,0,0,0,3,0,7,0,2] [] Required := by
  refine priced 10000 [(652,p 0x366b166cd524baa9a278c41852082902),(435,p 0x366b165cb5249a679a58841842082102),(217,p 0x366b1654a5249a279a2108),(218,p 0x366b1654a52499e79a2108),(217,p 0xd9ac58a52899e79a2108),(218,p 0x358c2279a294a)] ?_
  decide +kernel

theorem step4237 : Forces 14 118 8 [1,4,6,0,0,0,0,0,3,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ca52889e6962108)] ?_
  decide +kernel

theorem step1924 : Forces 14 118 7 [1,4,6,0,0,0,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step4229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4230⟩, step4231⟩, step4232⟩, step4233⟩, step4234⟩, True.intro⟩, step4235⟩, step4236⟩, step4237⟩, True.intro⟩
  decide +kernel

theorem step4238 : Forces 14 118 8 [1,4,0,6,0,0,0,0,3,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa9a2394834518828c2),(2,p 0x6db6ca524aa689e314824418820c2),(2,p 0x6db294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4239 : Forces 14 118 8 [1,4,7,6,0,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(80,p 0x36db66a926d54d31ca40c51862883142),(16,p 0x36db66a925d54d31ca40c51862883142),(605,p 0x36db66a925d54d11ca40c51852882942),(127,p 0xdb6d98a4954d33c62902946),(159,p 0x6db64b5249a699e2948),(32,p 0x6db54a5249a679a2948),(255,p 0x6db294a2689e314a),(1401,p 0x6318)] ?_
  decide +kernel

theorem step4240 : Forces 14 118 8 [1,4,0,6,7,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x36db66a925d54c8314398834518828c2),(217,p 0x6db294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step9938 : Forces 14 118 9 [1,4,0,6,0,7,0,0,3,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925d524e622394834518828c2),(2,p 0x36db6529255320e61e314824418820c2),(2,p 0x36d94a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9939 : Forces 14 118 9 [1,4,8,6,0,7,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(80,p 0x1b6db354936a9273131ca40c51862883142),(16,p 0x1b6db35492ea9273131ca40c51862883142),(605,p 0x1b6db35492ea9273111ca40c51852882942),(127,p 0x6db6cc524aa649cc3c62902946),(159,p 0x36db25a924d324e61e2948),(32,p 0x36daa52924d31ce61a2948),(255,p 0x36d94a513447398314a),(1401,p 0x6318)] ?_
  decide +kernel

theorem step9940 : Forces 14 118 9 [1,4,0,6,8,7,0,0,3,0,0,0,2] [] Required := by
  refine priced 10002 [(80,p 0x1b6db354936a92730939439c834618830c2),(16,p 0x1b6db35492ea92730939439c834618830c2),(605,p 0x1b6db35492ea92730839439c834518828c2),(127,p 0xdb6d98a4954c939839ca2c418820c2),(159,p 0xdb6c96a4934c939839ca24418820c2),(32,p 0x6db54a5249a639cc24418820c2),(255,p 0x1b6ca5289a239cc1c318818c2),(1401,p 0x6318)] ?_
  decide +kernel

theorem step9941 : Forces 14 118 9 [1,4,0,6,0,7,8,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0x1b6db35492e520e250622394834518828c2),(435,p 0x1b6db31492a4a0e25061e39482c418820c2),(434,p 0x1b6d72d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step9942 : Forces 14 118 9 [1,4,0,6,0,7,0,8,3,0,0,0,2] [] Required := by
  refine priced 10005 [(164,p 0x1b6db35491aa41b2ce62649483c618830c2),(361,p 0x1b6db35491aa41524e622394834618830c2),(164,p 0x1b6d7294914a41324e61e314824418820c2),(426,p 0x1b6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step9943 : Forces 14 118 9 [1,4,0,6,0,7,0,0,3,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a86ad25d524e622394834518828c2),(1,p 0xdb66ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step9944 : Forces 14 118 9 [1,4,0,6,0,7,0,0,3,0,8,0,2] [] Required := by
  refine priced 10003 [(116,p 0x1b358b366a925d524e622394834618830c2),(349,p 0x1b358b366a925d524e622394834518828c2),(233,p 0x1b358b366a925d524e61e394834518828c2),(465,p 0x1b358b2e5a9255324e61e314824418820c2)] ?_
  decide +kernel

theorem step19050 : Forces 14 118 10 [1,4,0,6,0,7,0,0,3,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step19051 : Forces 14 118 10 [1,4,9,6,0,7,0,0,3,0,0,8,2] [] Required := by
  refine priced 10003 [(448,p 0x6db35492ea9473111ca40c51862883142),(149,p 0x36b94a493448398314a),(1343,p 0x36a94a4933c7398314a),(299,p 0xb94a5133c7398314a),(597,p 0xb94a5113c7398294a),(597,p 0xa5284210)] ?_
  decide +kernel

theorem step19052 : Forces 14 118 10 [1,4,0,6,9,7,0,0,3,0,0,8,2] [] Required := by
  refine priced 10000 [(270,p 0x6db354936a94730939441c83c618830c2),(271,p 0x6db35492e992730939439c834518828c2),(270,p 0x6db35492a992730839439c834418820c2),(540,p 0x1b54a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step19053 : Forces 14 118 10 [1,4,0,6,0,7,9,0,3,0,0,8,2] [] Required := by
  refine priced 10001 [(435,p 0x6db35492e520e250622394834518828c2),(435,p 0x6db31492a4a0e25061e39482c418820c2),(434,p 0x6d72d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19054 : Forces 14 118 10 [1,4,0,6,0,7,0,9,3,0,0,8,2] [] Required := by
  refine priced 10001 [(235,p 0x6db35491aa41728e626494834618830c2),(236,p 0x6db35491aa41528e622414834618830c2),(117,p 0x6db2d4914a41324e61a31482c418820c2),(588,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step19055 : Forces 14 118 10 [1,4,0,6,0,7,0,0,3,9,0,8,2] [] Required := by
  refine priced 10003 [(128,p 0x6cd5a86ad26d528e62a39483c618830c2),(128,p 0x6cd5a86ad25d528e62639483c618830c2),(129,p 0x6cd5a86ad25d528e626394834618830c2),(128,p 0x6cd5a86ad25d528e622394834618830c2),(513,p 0x6cd5a86ad255324e61e314824418820c2)] ?_
  decide +kernel

theorem step68330 : Forces 14 118 12 [1,4,0,6,0,7,0,0,3,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68331 : Forces 14 118 12 [1,4,11,6,0,7,0,0,3,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step68332 : Forces 14 118 12 [1,4,0,6,11,7,0,0,3,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step114711 : Forces 14 118 13 [1,4,0,6,0,7,11,0,3,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step114712 : Forces 14 118 13 [1,4,12,6,0,7,11,0,3,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114713 : Forces 14 118 13 [1,4,0,6,12,7,11,0,3,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step114714 : Forces 14 118 13 [1,4,0,6,0,7,11,12,3,0,9,8,2] [] Required := by
  refine priced 9996 [(270,p 0xd9aa48d5205a8e29462649483c618830c2),(811,p 0x325a9229481e314824418820c2),(270,p 0x172d491e314824418820c2)] ?_
  decide +kernel

theorem step114715 : Forces 14 118 13 [1,4,0,6,0,7,11,0,3,12,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68333 : Forces 14 118 12 [1,4,0,6,0,7,11,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step114711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114712⟩, True.intro⟩, step114713⟩, True.intro⟩, True.intro⟩, step114714⟩, True.intro⟩, step114715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114716 : Forces 14 118 13 [1,4,0,6,0,7,0,11,3,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114717 : Forces 14 118 13 [1,4,12,6,0,7,0,11,3,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step114718 : Forces 14 118 13 [1,4,0,6,12,7,0,11,3,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step114719 : Forces 14 118 13 [1,4,0,6,0,7,12,11,3,0,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step114720 : Forces 14 118 13 [1,4,0,6,0,7,0,11,3,12,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68334 : Forces 14 118 12 [1,4,0,6,0,7,0,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step114716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114717⟩, True.intro⟩, step114718⟩, True.intro⟩, step114719⟩, True.intro⟩, True.intro⟩, step114720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68335 : Forces 14 118 12 [1,4,0,6,0,7,0,0,3,11,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36032 : Forces 14 118 11 [1,4,0,6,0,7,0,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step68330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68331⟩, True.intro⟩, step68332⟩, True.intro⟩, step68333⟩, step68334⟩, True.intro⟩, step68335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19056 : Forces 14 118 10 [1,4,0,6,0,7,0,0,3,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step36032
  decide +kernel

theorem step9945 : Forces 14 118 9 [1,4,0,6,0,7,0,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step19050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19051⟩, True.intro⟩, step19052⟩, True.intro⟩, step19053⟩, step19054⟩, True.intro⟩, step19055⟩, step19056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4241 : Forces 14 118 8 [1,4,0,6,0,7,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step9938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9939⟩, True.intro⟩, step9940⟩, True.intro⟩, step9941⟩, step9942⟩, True.intro⟩, step9943⟩, step9944⟩, step9945⟩, True.intro⟩
  decide +kernel

theorem step4242 : Forces 14 118 8 [1,4,0,6,0,0,7,0,3,0,0,0,2] [] Required := by
  refine priced 10000 [(377,p 0x36db66a925ca41c9a2394834518828c2),(283,p 0x36db66a925ca41c9a239482c518828c2),(95,p 0x36db66a9254a41c99e39482c518828c2),(377,p 0x36dae5a924c941c99e314824418820c2),(94,p 0x36dae52924c941c79a294824418820c2),(283,p 0x325ad6)] ?_
  decide +kernel

theorem step4243 : Forces 14 118 8 [1,4,0,6,0,0,0,7,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x36db66a922d482a9a2394834518828c2),(370,p 0x36dae5a9229482699a31482c418820c2),(370,p 0x1b2d6b1e318c)] ?_
  decide +kernel

theorem step4244 : Forces 14 118 8 [1,4,0,6,0,0,0,0,3,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab50d5a4baa9a2394834518828c2),(1,p 0x1b6cd5a8aa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
