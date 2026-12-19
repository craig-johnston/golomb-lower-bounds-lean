import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2940 : Forces 14 118 8 [1,0,0,0,0,0,0,6,0,4,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0aa689e6962882),(2,p 0x366ad454a4a09a279a4922082),(2,p 0x6ad64c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step13739 : Forces 14 118 10 [1,7,0,0,0,0,0,6,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step26627 : Forces 14 118 11 [1,7,9,0,0,0,0,6,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step26628 : Forces 14 118 11 [1,7,9,10,0,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d9694154d11ca40c51852882942),(1,p 0xd9ab51529282689e3148)] ?_
  decide +kernel

theorem step49163 : Forces 14 118 12 [1,7,9,0,10,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step49164 : Forces 14 118 12 [1,7,9,11,10,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step87240 : Forces 14 118 13 [1,7,9,0,10,11,0,6,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87241 : Forces 14 118 13 [1,7,9,12,10,11,0,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step133106 : Forces 14 118 14 [1,7,9,0,10,11,12,6,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133107 : Forces 14 118 14 [1,7,9,13,10,11,12,6,0,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step133108 : Forces 14 118 14 [1,7,9,0,10,11,12,6,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step133109 : Forces 14 118 14 [1,7,9,0,10,11,12,6,0,4,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step87242 : Forces 14 118 13 [1,7,9,0,10,11,12,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133108⟩, True.intro⟩, step133109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87243 : Forces 14 118 13 [1,7,9,0,10,11,0,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87244 : Forces 14 118 13 [1,7,9,0,10,11,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step49165 : Forces 14 118 12 [1,7,9,0,10,11,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87241⟩, True.intro⟩, True.intro⟩, step87242⟩, True.intro⟩, step87243⟩, True.intro⟩, step87244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49166 : Forces 14 118 12 [1,7,9,0,10,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step49167 : Forces 14 118 12 [1,7,9,0,10,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step49168 : Forces 14 118 12 [1,7,9,0,10,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26629 : Forces 14 118 11 [1,7,9,0,10,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49164⟩, True.intro⟩, step49165⟩, step49166⟩, True.intro⟩, step49167⟩, True.intro⟩, step49168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49169 : Forces 14 118 12 [1,7,9,0,0,10,0,6,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49170 : Forces 14 118 12 [1,7,9,11,0,10,0,6,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87245 : Forces 14 118 13 [1,7,9,0,11,10,0,6,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87246 : Forces 14 118 13 [1,7,9,12,11,10,0,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step133110 : Forces 14 118 14 [1,7,9,0,11,10,12,6,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step133111 : Forces 14 118 14 [1,7,9,13,11,10,12,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step133112 : Forces 14 118 14 [1,7,9,0,11,10,12,6,13,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step133113 : Forces 14 118 14 [1,7,9,0,11,10,12,6,0,4,13,2,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step87247 : Forces 14 118 13 [1,7,9,0,11,10,12,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step133110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133112⟩, True.intro⟩, step133113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87248 : Forces 14 118 13 [1,7,9,0,11,10,0,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step87249 : Forces 14 118 13 [1,7,9,0,11,10,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step49171 : Forces 14 118 12 [1,7,9,0,11,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87246⟩, True.intro⟩, True.intro⟩, step87247⟩, True.intro⟩, step87248⟩, True.intro⟩, step87249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49172 : Forces 14 118 12 [1,7,9,0,0,10,11,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step49173 : Forces 14 118 12 [1,7,9,0,0,10,0,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step49174 : Forces 14 118 12 [1,7,9,0,0,10,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26630 : Forces 14 118 11 [1,7,9,0,0,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49170⟩, step49171⟩, True.intro⟩, step49172⟩, True.intro⟩, step49173⟩, True.intro⟩, step49174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26631 : Forces 14 118 11 [1,7,9,0,0,0,10,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step26632 : Forces 14 118 11 [1,7,9,0,0,0,0,6,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step26633 : Forces 14 118 11 [1,7,9,0,0,0,0,6,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step13740 : Forces 14 118 10 [1,7,9,0,0,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26628⟩, step26629⟩, step26630⟩, step26631⟩, True.intro⟩, step26632⟩, True.intro⟩, step26633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13741 : Forces 14 118 10 [1,7,0,9,0,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step26634 : Forces 14 118 11 [1,7,0,0,9,0,0,6,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step49175 : Forces 14 118 12 [1,7,10,0,9,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step49176 : Forces 14 118 12 [1,7,10,11,9,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step87250 : Forces 14 118 13 [1,7,10,0,9,11,0,6,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87251 : Forces 14 118 13 [1,7,10,12,9,11,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step87252 : Forces 14 118 13 [1,7,10,0,9,11,12,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step87253 : Forces 14 118 13 [1,7,10,0,9,11,0,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step87254 : Forces 14 118 13 [1,7,10,0,9,11,0,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step49177 : Forces 14 118 12 [1,7,10,0,9,11,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87251⟩, True.intro⟩, True.intro⟩, step87252⟩, True.intro⟩, step87253⟩, True.intro⟩, step87254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49178 : Forces 14 118 12 [1,7,10,0,9,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step49179 : Forces 14 118 12 [1,7,10,0,9,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step49180 : Forces 14 118 12 [1,7,10,0,9,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step26635 : Forces 14 118 11 [1,7,10,0,9,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49176⟩, True.intro⟩, step49177⟩, step49178⟩, True.intro⟩, step49179⟩, True.intro⟩, step49180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26636 : Forces 14 118 11 [1,7,0,10,9,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step49181 : Forces 14 118 12 [1,7,0,0,9,10,0,6,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step49182 : Forces 14 118 12 [1,7,11,0,9,10,0,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step49183 : Forces 14 118 12 [1,7,0,11,9,10,0,6,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(370,p 0x1b356a2a525044839839ca2c418820c2),(185,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step49184 : Forces 14 118 12 [1,7,0,0,9,10,11,6,0,4,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step49185 : Forces 14 118 12 [1,7,0,0,9,10,0,6,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step49186 : Forces 14 118 12 [1,7,0,0,9,10,0,6,0,4,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26637 : Forces 14 118 11 [1,7,0,0,9,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49182⟩, step49183⟩, True.intro⟩, True.intro⟩, step49184⟩, True.intro⟩, step49185⟩, True.intro⟩, step49186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26638 : Forces 14 118 11 [1,7,0,0,9,0,10,6,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x6cd5a8c94940a49c890628d2c418820c2),(715,p 0x6cd5a8a94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step26639 : Forces 14 118 11 [1,7,0,0,9,0,0,6,10,4,0,2,3] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34518828c2),(2,p 0x6cd5a86ad22d682a990628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step26640 : Forces 14 118 11 [1,7,0,0,9,0,0,6,0,4,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step13742 : Forces 14 118 10 [1,7,0,0,9,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26635⟩, step26636⟩, True.intro⟩, step26637⟩, step26638⟩, True.intro⟩, step26639⟩, True.intro⟩, step26640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26641 : Forces 14 118 11 [1,7,0,0,0,9,0,6,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step49187 : Forces 14 118 12 [1,7,10,0,0,9,0,6,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step49188 : Forces 14 118 12 [1,7,10,11,0,9,0,6,0,4,0,2,3] [] Required := by
  refine priced 9998 [(526,p 0x366ad46cc4a0a9473111ca40c51862883142),(351,p 0xd9ab51529282641cc3c62902946),(351,p 0x6cd5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step87255 : Forces 14 118 13 [1,7,10,0,11,9,0,6,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step87256 : Forces 14 118 13 [1,7,10,12,11,9,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step87257 : Forces 14 118 13 [1,7,10,0,11,9,12,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step87258 : Forces 14 118 13 [1,7,10,0,11,9,0,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step87259 : Forces 14 118 13 [1,7,10,0,11,9,0,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step49189 : Forces 14 118 12 [1,7,10,0,11,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step87255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87256⟩, True.intro⟩, True.intro⟩, step87257⟩, True.intro⟩, step87258⟩, True.intro⟩, step87259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49190 : Forces 14 118 12 [1,7,10,0,0,9,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step49191 : Forces 14 118 12 [1,7,10,0,0,9,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step49192 : Forces 14 118 12 [1,7,10,0,0,9,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step26642 : Forces 14 118 11 [1,7,10,0,0,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step49188⟩, step49189⟩, True.intro⟩, step49190⟩, True.intro⟩, step49191⟩, True.intro⟩, step49192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26643 : Forces 14 118 11 [1,7,0,10,0,9,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(96,p 0x6cd5a8d9a941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834618830c2),(96,p 0x6cd5a8d98941528e622414834518828c2),(193,p 0x6cd5a8d98941528e622394834518828c2),(192,p 0x6cd5a8a94941320e61e31482c418820c2),(385,p 0x6cd5a8a94941320e61e314824418820c2),(192,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step49193 : Forces 14 118 12 [1,7,0,0,10,9,0,6,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step49194 : Forces 14 118 12 [1,7,11,0,10,9,0,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step49195 : Forces 14 118 12 [1,7,0,11,10,9,0,6,0,4,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(370,p 0x1b356a2a525044839839ca2c418820c2),(185,p 0x1b356a2a525044839839ca24318818c2)] ?_
  decide +kernel

theorem step49196 : Forces 14 118 12 [1,7,0,0,10,9,11,6,0,4,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step49197 : Forces 14 118 12 [1,7,0,0,10,9,0,6,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e612728f34518828c2),(454,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step49198 : Forces 14 118 12 [1,7,0,0,10,9,0,6,0,4,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26644 : Forces 14 118 11 [1,7,0,0,10,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step49193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49194⟩, step49195⟩, True.intro⟩, True.intro⟩, step49196⟩, True.intro⟩, step49197⟩, True.intro⟩, step49198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26645 : Forces 14 118 11 [1,7,0,0,0,9,10,6,0,4,0,2,3] [] Required := by
  refine priced 9999 [(81,p 0x6cd5a8d9a940d49c524c55134618830c2),(569,p 0x6cd5a8a94940a49c4a4c44d2c418820c2),(732,p 0x366ad454a4a04a4e3cd24418820c2),(163,p 0x366ad454a4a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step26646 : Forces 14 118 11 [1,7,0,0,0,9,0,6,10,4,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x6cd5a86ad235682a51cc4cf34518828c2)] ?_
  decide +kernel

theorem step26647 : Forces 14 118 11 [1,7,0,0,0,9,0,6,0,4,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step13743 : Forces 14 118 10 [1,7,0,0,0,9,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26642⟩, step26643⟩, step26644⟩, True.intro⟩, step26645⟩, True.intro⟩, step26646⟩, True.intro⟩, step26647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13744 : Forces 14 118 10 [1,7,0,0,0,0,9,6,0,4,0,2,3] [] Required := by
  refine priced 9998 [(227,p 0xd9ab51b352814939344f2c518828c2),(985,p 0xd9ab515292814939144d2c418820c2),(76,p 0xd9ab51529281293913cb24418820c2),(76,p 0xd9ab51529281293913cb24318818c2),(75,p 0xd9ab515292812939134b24318818c2)] ?_
  decide +kernel

theorem step13745 : Forces 14 118 10 [1,7,0,0,0,0,0,6,9,4,0,2,3] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step13746 : Forces 14 118 10 [1,7,0,0,0,0,0,6,0,4,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6511 : Forces 14 118 9 [1,7,0,0,0,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13740⟩, step13741⟩, step13742⟩, step13743⟩, step13744⟩, True.intro⟩, step13745⟩, True.intro⟩, step13746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2941 : Forces 14 118 8 [1,7,0,0,0,0,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6511
  decide +kernel

theorem step2942 : Forces 14 118 8 [1,0,7,0,0,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 10001 [(157,p 0x1b356a366a505554d118831a3082),(49,p 0x1b356a366a5055544d1883162882),(127,p 0x1b356a36625055544d1883162882),(49,p 0x1b356a36625055344d1883162882),(108,p 0x1b356a2a525055144d1483122082),(775,p 0x1b356a2a52504d13cb1483122082),(49,p 0x1b356a2a52504513cb10830e1882),(568,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step2943 : Forces 14 118 8 [1,0,0,7,0,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step2944 : Forces 14 118 8 [1,0,0,0,7,0,0,6,0,4,0,2,3] [] Required := by
  refine priced 9997 [(588,p 0x1b356a36625055320c51e6962882),(294,p 0x1b356a2a52504d120c51a5922082),(294,p 0x1b356a2a52504d120c51a58e1882),(589,p 0x38a1082)] ?_
  decide +kernel

theorem step2945 : Forces 14 118 8 [1,0,0,0,0,7,0,6,0,4,0,2,3] [] Required := by
  refine priced 9998 [(347,p 0x1b356a366a5054a39899e69a3082),(70,p 0x1b356a2a52504c839889a4922082),(764,p 0x1b356a2a52504c839879a4922082),(69,p 0x1b356a2a52504c839879a48e1882),(69,p 0x1b356a2a525044839879648e1882),(278,p 0x529438a1082)] ?_
  decide +kernel

theorem step2946 : Forces 14 118 8 [1,0,0,0,0,0,7,6,0,4,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x1b356a365a5029272689e6962882),(303,p 0x1b356a2a525029272289a5922082),(151,p 0x1b356a2a525029272289a4922082),(303,p 0x1b356a2a52502527227964922082),(152,p 0x1b356a2a525025272279648e1882)] ?_
  decide +kernel

theorem step2947 : Forces 14 118 8 [1,0,0,0,0,0,0,6,7,4,0,2,3] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab48d5a0aaa99e6962882),(578,p 0x1b356a1ab48b5a0aa689e6962882),(144,p 0x1b356a1ab48b5a0aa689a6962882),(116,p 0xd9ab50d5a49a27964922082),(29,p 0xf1cc61238e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2948 : Forces 14 118 8 [1,0,0,0,0,0,0,6,0,4,7,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0aa689e6962882),(2,p 0x54a4a09a279a4922082),(2,p 0x4c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1447 : Forces 14 118 7 [1,0,0,0,0,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step2940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2941⟩, step2942⟩, step2943⟩, step2944⟩, step2945⟩, step2946⟩, True.intro⟩, step2947⟩, True.intro⟩, step2948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1448 : Forces 14 118 7 [1,0,0,0,0,0,0,0,6,4,0,2,3] [] Required := by
  refine priced 10000 [(120,p 0x366ad435692eaaa89e6962882),(723,p 0x366ad435692eaa689e6962882),(121,p 0x366ad435692eaa67964922082),(120,p 0x356b2689e69238e1882),(61,p 0x3c731838a1082),(843,p 0xa1082)] ?_
  decide +kernel

theorem step1449 : Forces 14 118 7 [1,0,0,0,0,0,0,0,0,4,6,2,3] [] Required := by
  refine priced 58 [(4,p 0xdaeaa689e6962882),(2,p 0xaaa9a279a4922082),(2,p 0x9a689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step323 : Forces 14 118 5 [1,0,0,0,0,0,0,0,0,0,4,2,3] [] Required := by
  refine priced 9999 [(426,p 0x36db29a689e6962882),(284,p 0x36ca69a279a5922082),(57,p 0x36ba69a279a58e1882),(85,p 0x36ba69a279a48e1882),(426,p 0x36aa69a269648e1882),(57,p 0x2e9a689e69648e1882),(57,p 0x2a9a689e69638a1082),(170,p 0x2a9a279a59238a1082),(796,p 0x9a279a59238a1082),(170,p 0x2279a59238a1082),(86,p 0x294a)] ?_
  decide +kernel

theorem step132 : Forces 14 118 4 [1,0,0,0,0,0,0,0,0,0,0,0,2] [3] Required := by
  refine priced 58 [(4,p 0x36db6daeaa689e6962882),(2,p 0x36db6aaa9a279a4922082),(2,p 0x36daa9a689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step634 : Forces 14 118 6 [1,3,0,0,0,0,0,0,0,0,0,0,2] [5] Required := by
  refine priced 58 [(4,p 0x1b6db6d755344f34518828c2),(2,p 0x1b6db5554d13cd24418820c2),(2,p 0x1b6d54d344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step635 : Forces 14 118 6 [1,3,5,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0xdb6db6baaaa678e41862083102),(76,p 0xdb6db6baa9a268c41862083102),(113,p 0xdb6daeaa69a268c41852082902),(114,p 0xdb6daeaa689e68a41852082902),(757,p 0xdb6caeaa689e58a41842082102),(38,p 0xdb6baaaa689e58841842082102),(228,p 0xdb6baa9a279a58841842082102),(1287,p 0x36baa9a279a294a)] ?_
  decide +kernel

theorem step1450 : Forces 14 118 7 [1,3,0,5,0,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6baa9a2394834518828c2),(2,p 0xdb6daaaa689e314824418820c2),(2,p 0x36daa9a689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1451 : Forces 14 118 7 [1,3,6,5,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x6db6db5d54d11ca40c51852882942),(2,p 0xdb6daaaa689e3148),(2,p 0x36daa9a689e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1452 : Forces 14 118 7 [1,3,0,5,6,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(222,p 0x6db6db5d54c8314418834618830c2),(445,p 0x6db6db5d54c8314398834518828c2),(222,p 0x6db6db5d34c8314398834518828c2),(74,p 0x6db65755344731431882c518828c2),(667,p 0x1b2d6b2239ce)] ?_
  decide +kernel

theorem step2949 : Forces 14 118 8 [1,3,0,5,0,6,0,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5d524e622394834518828c2),(2,p 0x6db6d555320e61e314824418820c2),(2,p 0x1b6d54d3447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2950 : Forces 14 118 8 [1,3,7,5,0,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x36db6daea9273111ca40c51852882942),(2,p 0x6db6d555320e61e3148),(2,p 0x1b6d54d3447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2951 : Forces 14 118 8 [1,3,0,5,7,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(181,p 0x36db6daea92730839441c834618830c2),(602,p 0x36db6daea92730839439c834518828c2),(181,p 0x36db6baa992730839439c834518828c2),(120,p 0xdb6aa68a239cc)] ?_
  decide +kernel

theorem step2952 : Forces 14 118 8 [1,3,0,5,0,6,7,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(59,p 0x36db6dae520e29062239483c618830c2),(119,p 0x36db6daa4a0e25062239483c618830c2),(59,p 0x36db6daa4a0e250622394834518828c2),(946,p 0x36db6baa4a0e25061e394824418820c2),(119,p 0x36db6aaa4a0e21061e314824418820c2),(118,p 0x36daeaa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step6512 : Forces 14 118 9 [1,3,0,5,0,6,0,7,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e622394834518828c2),(2,p 0x36db6a94941320e61e314824418820c2),(2,p 0xdb6aa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6513 : Forces 14 118 9 [1,3,8,5,0,6,0,7,0,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db6cb4a0a9273111ca40c51852882942),(2,p 0x36db6a94941320e61e3148),(2,p 0xdb6aa64a50447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6514 : Forces 14 118 9 [1,3,0,5,8,6,0,7,0,0,0,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b6db6cb4a0a92730839441c834618830c2),(645,p 0x1b6db6cb4a0a92730839439c834518828c2),(162,p 0x1b6db5ca4a0992730839439c834518828c2),(322,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step6515 : Forces 14 118 9 [1,3,0,5,0,6,8,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(122,p 0x1b6db6cb4a0524e292622414834518828c2),(488,p 0x1b6db5ca4a04a4e252622394824418820c2),(244,p 0x1b6db54a4a04a4e25261e394824418820c2),(487,p 0xdb6daa525025271e314824418820c2),(244,p 0xdb6baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step6516 : Forces 14 118 9 [1,3,0,5,0,6,0,7,8,0,0,0,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db354916a41524e622394834618830c2),(238,p 0x1b6db2d4914a41324e61a314824418820c2),(381,p 0xdb6b94a49320e61a314824418820c2),(500,p 0x325ad6)] ?_
  decide +kernel

theorem step6517 : Forces 14 118 9 [1,3,0,5,0,6,0,7,0,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96941524e622394834518828c2),(1,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step13747 : Forces 14 118 10 [1,3,0,5,0,6,0,7,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13748 : Forces 14 118 10 [1,3,9,5,0,6,0,7,0,0,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(2,p 0x1b358b36a94941320e61e3148),(2,p 0x6cd62caa64a50447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13749 : Forces 14 118 10 [1,3,0,5,9,6,0,7,0,0,8,0,2] [] Required := by
  refine priced 9999 [(58,p 0xd9ac59b6cc4a0b94730939449c844718838c2),(175,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(523,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(174,p 0xd9ac59b5ca4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step13750 : Forces 14 118 10 [1,3,0,5,0,6,9,7,0,0,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ac59b5ca4a04a4e252622394824418820c2),(278,p 0xd9ac59b54a4a04a4e25261e314824418820c2),(278,p 0x6cd62cdaa525025271e314824418820c2),(278,p 0x6cd62cbaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step13751 : Forces 14 118 10 [1,3,0,5,0,6,0,7,9,0,8,0,2] [] Required := by
  refine priced 9998 [(476,p 0xd9ac59b35491aa41728e626414834618830c2),(179,p 0xd9ac59b2d4914a41324e61a314824418820c2),(59,p 0x6cd62cb94a49324e61a314824418820c2),(476,p 0x6cd62cb94a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step13752 : Forces 14 118 10 [1,3,0,5,0,6,0,7,0,9,8,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step26648 : Forces 14 118 11 [1,3,0,5,0,6,0,7,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26649 : Forces 14 118 11 [1,3,10,5,0,6,0,7,0,0,8,9,2] [] Required := by
  refine collision 0 4 10 13 19 ?_
  decide +kernel

theorem step26650 : Forces 14 118 11 [1,3,0,5,10,6,0,7,0,0,8,9,2] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(263,p 0x1b54a4a0990730839439c82c418820c2),(264,p 0xdaa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step26651 : Forces 14 118 11 [1,3,0,5,0,6,10,7,0,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step26652 : Forces 14 118 11 [1,3,0,5,0,6,0,7,10,0,8,9,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step26653 : Forces 14 118 11 [1,3,0,5,0,6,0,7,0,10,8,9,2] [] Required := by
  refine priced 10003 [(323,p 0xd9a941728e626414834618830c2),(322,p 0xb94941320e61e31482c418820c2),(323,p 0xa94941320e61e314824418820c2),(322,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step13753 : Forces 14 118 10 [1,3,0,5,0,6,0,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step26648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26649⟩, True.intro⟩, step26650⟩, True.intro⟩, step26651⟩, True.intro⟩, step26652⟩, step26653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6518 : Forces 14 118 9 [1,3,0,5,0,6,0,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step13747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13748⟩, True.intro⟩, step13749⟩, True.intro⟩, step13750⟩, True.intro⟩, step13751⟩, step13752⟩, True.intro⟩, step13753⟩, True.intro⟩
  decide +kernel

theorem step13754 : Forces 14 118 10 [1,3,0,5,0,6,0,7,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13755 : Forces 14 118 10 [1,3,9,5,0,6,0,7,0,0,0,8,2] [] Required := by
  refine priced 9999 [(175,p 0x6db54a4a0a9273111ca40c51852882942),(1053,p 0x1b6d529282641cc3462902946),(176,p 0x1b55529282641cc3452902946),(526,p 0xdaaa9494111ce61a2948),(175,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step13756 : Forces 14 118 10 [1,3,0,5,9,6,0,7,0,0,0,8,2] [] Required := by
  refine priced 9998 [(215,p 0x6db6cd4a0a94730939449c83c618830c2),(24,p 0x6db6cc4a0992730839441c83c618830c2),(383,p 0x6db6cc4a0992730839441c834618830c2),(24,p 0x6db6ca4a0992730839441c834618830c2),(143,p 0x6db6ca4a0990730839439c834518828c2),(144,p 0x36daa4a5044839839ca24318818c2),(287,p 0x65525291e39cc)] ?_
  decide +kernel

theorem step13757 : Forces 14 118 10 [1,3,0,5,0,6,9,7,0,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step13758 : Forces 14 118 10 [1,3,0,5,0,6,0,7,9,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(238,p 0x6d92d4914a41324e61a314824418820c2),(476,p 0x6d7294914a41320e61a314824418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step13759 : Forces 14 118 10 [1,3,0,5,0,6,0,7,0,9,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step49199 : Forces 14 118 12 [1,3,0,5,0,6,0,7,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49200 : Forces 14 118 12 [1,3,11,5,0,6,0,7,0,0,9,8,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49201 : Forces 14 118 12 [1,3,0,5,11,6,0,7,0,0,9,8,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step49202 : Forces 14 118 12 [1,3,0,5,0,6,11,7,0,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step87260 : Forces 14 118 13 [1,3,0,5,0,6,0,7,11,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87261 : Forces 14 118 13 [1,3,12,5,0,6,0,7,11,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87262 : Forces 14 118 13 [1,3,0,5,12,6,0,7,11,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step87263 : Forces 14 118 13 [1,3,0,5,0,6,12,7,11,0,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step87264 : Forces 14 118 13 [1,3,0,5,0,6,0,7,11,12,9,8,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step49203 : Forces 14 118 12 [1,3,0,5,0,6,0,7,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step87260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87261⟩, True.intro⟩, step87262⟩, True.intro⟩, step87263⟩, True.intro⟩, True.intro⟩, step87264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49204 : Forces 14 118 12 [1,3,0,5,0,6,0,7,0,11,9,8,2] [] Required := by
  refine priced 9997 [(333,p 0xd9a941528e622414834618830c2),(167,p 0xb94941320e622394824418820c2),(500,p 0xb94941320e61e314824418820c2),(333,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26654 : Forces 14 118 11 [1,3,0,5,0,6,0,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step49199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49200⟩, True.intro⟩, step49201⟩, True.intro⟩, step49202⟩, True.intro⟩, step49203⟩, step49204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13760 : Forces 14 118 10 [1,3,0,5,0,6,0,7,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step26654
  decide +kernel

theorem step6519 : Forces 14 118 9 [1,3,0,5,0,6,0,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step13754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13755⟩, True.intro⟩, step13756⟩, True.intro⟩, step13757⟩, True.intro⟩, step13758⟩, step13759⟩, step13760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2953 : Forces 14 118 8 [1,3,0,5,0,6,0,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6513⟩, True.intro⟩, step6514⟩, True.intro⟩, step6515⟩, True.intro⟩, step6516⟩, step6517⟩, step6518⟩, step6519⟩, True.intro⟩
  decide +kernel

end Pure14L118
