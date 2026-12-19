import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3612 : Forces 14 118 8 [1,0,0,3,0,0,0,5,0,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a505534472906962882),(2,p 0x36daa52504d13c62904922082),(2,p 0xdaa99294113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step17893 : Forces 14 118 10 [1,7,0,3,0,0,0,5,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step17894 : Forces 14 118 10 [1,7,9,3,0,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xdb6a94941544d18a40a51852882942),(541,p 0xdb6a94941344d14a40a51852882942),(270,p 0xdaea9494133cd14a40a51852882942),(541,p 0x1b55529282679a2948),(810,p 0x6d54c94a089e314a)] ?_
  decide +kernel

theorem step17895 : Forces 14 118 10 [1,7,0,3,9,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(690,p 0xdb6d9694154c8314418834518828c2),(344,p 0xdb6b94941344731431882c518828c2),(345,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step33627 : Forces 14 118 11 [1,7,0,3,0,9,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step33628 : Forces 14 118 11 [1,7,10,3,0,9,0,5,0,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step33629 : Forces 14 118 11 [1,7,0,3,10,9,0,5,0,0,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6cb4a0a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step64326 : Forces 14 118 12 [1,7,0,3,0,9,10,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step64327 : Forces 14 118 12 [1,7,11,3,0,9,10,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step64328 : Forces 14 118 12 [1,7,0,3,11,9,10,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step64329 : Forces 14 118 12 [1,7,0,3,0,9,10,5,11,0,0,4,2] [] Required := by
  refine priced 99 [(3,p 0x36d9aa48d5205a8e29462649483c618830c2),(8,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step64330 : Forces 14 118 12 [1,7,0,3,0,9,10,5,0,11,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad46cb4a0524e25262241482c518828c2),(232,p 0x366ad464a4a0524e25262239482c518828c2),(233,p 0x366ad45ca4a0524e25261e39482c418820c2),(697,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step64331 : Forces 14 118 12 [1,7,0,3,0,9,10,5,0,0,11,4,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step33630 : Forces 14 118 11 [1,7,0,3,0,9,10,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step64326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64327⟩, True.intro⟩, step64328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64329⟩, step64330⟩, step64331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64332 : Forces 14 118 12 [1,7,0,3,0,9,0,5,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64333 : Forces 14 118 12 [1,7,11,3,0,9,0,5,10,0,0,4,2] [] Required := by
  refine priced 5 [(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step64334 : Forces 14 118 12 [1,7,0,3,11,9,0,5,10,0,0,4,2] [] Required := by
  refine priced 10004 [(234,p 0x36d9aa48b520a92730939449c834618830c2),(78,p 0x36d9aa48b520a92730839439c834618830c2),(547,p 0x36d9aa48b520a92730839439c834518828c2),(79,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step111290 : Forces 14 118 13 [1,7,0,3,0,9,11,5,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111291 : Forces 14 118 13 [1,7,12,3,0,9,11,5,10,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step111292 : Forces 14 118 13 [1,7,0,3,12,9,11,5,10,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step111293 : Forces 14 118 13 [1,7,0,3,0,9,11,5,10,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step111294 : Forces 14 118 13 [1,7,0,3,0,9,11,5,10,0,12,4,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step64335 : Forces 14 118 12 [1,7,0,3,0,9,11,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step111290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111291⟩, True.intro⟩, step111292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111293⟩, step111294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64336 : Forces 14 118 12 [1,7,0,3,0,9,0,5,10,11,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step64337 : Forces 14 118 12 [1,7,0,3,0,9,0,5,10,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step33631 : Forces 14 118 11 [1,7,0,3,0,9,0,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step64332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64333⟩, True.intro⟩, step64334⟩, True.intro⟩, step64335⟩, True.intro⟩, True.intro⟩, step64336⟩, step64337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33632 : Forces 14 118 11 [1,7,0,3,0,9,0,5,0,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622414834518828c2),(1,p 0x6cd5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step64338 : Forces 14 118 12 [1,7,0,3,0,9,0,5,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64339 : Forces 14 118 12 [1,7,11,3,0,9,0,5,0,0,10,4,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step64340 : Forces 14 118 12 [1,7,0,3,11,9,0,5,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step64341 : Forces 14 118 12 [1,7,0,3,0,9,11,5,0,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step64342 : Forces 14 118 12 [1,7,0,3,0,9,0,5,11,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step64343 : Forces 14 118 12 [1,7,0,3,0,9,0,5,0,11,10,4,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33633 : Forces 14 118 11 [1,7,0,3,0,9,0,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step64338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64339⟩, True.intro⟩, step64340⟩, True.intro⟩, step64341⟩, True.intro⟩, step64342⟩, step64343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17896 : Forces 14 118 10 [1,7,0,3,0,9,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step33627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33628⟩, True.intro⟩, step33629⟩, True.intro⟩, step33630⟩, True.intro⟩, step33631⟩, step33632⟩, step33633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33634 : Forces 14 118 11 [1,7,0,3,0,0,9,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step33635 : Forces 14 118 11 [1,7,10,3,0,0,9,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(215,p 0x6db54a4a04a4e44f18a40a51852882942),(108,p 0x6d754a4a04a4e44f18a40a51852882942),(215,p 0x6d754a4a04a4e3cd14a40a51852882942),(1182,p 0xdaaa92940949c79a2948),(1291,p 0x1b55325281e314a)] ?_
  decide +kernel

theorem step33636 : Forces 14 118 11 [1,7,0,3,10,0,9,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(187,p 0x6db6cb4a0524e4c8314418834518828c2),(561,p 0x6db6cb4a0524e4c8314398834518828c2),(187,p 0x6db5ca4a04a4e4c831439882c518828c2),(93,p 0x6db5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step64344 : Forces 14 118 12 [1,7,0,3,0,10,9,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step64345 : Forces 14 118 12 [1,7,11,3,0,10,9,5,0,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step64346 : Forces 14 118 12 [1,7,0,3,11,10,9,5,0,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step111295 : Forces 14 118 13 [1,7,0,3,0,10,9,5,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111296 : Forces 14 118 13 [1,7,12,3,0,10,9,5,11,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step111297 : Forces 14 118 13 [1,7,0,3,12,10,9,5,11,0,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step111298 : Forces 14 118 13 [1,7,0,3,0,10,9,5,11,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step111299 : Forces 14 118 13 [1,7,0,3,0,10,9,5,11,0,12,4,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step64347 : Forces 14 118 12 [1,7,0,3,0,10,9,5,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step111295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111296⟩, True.intro⟩, step111297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111298⟩, step111299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64348 : Forces 14 118 12 [1,7,0,3,0,10,9,5,0,11,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad46cb4a0524e25262241482c518828c2),(232,p 0x366ad464a4a0524e25262239482c518828c2),(233,p 0x366ad45ca4a0524e25261e39482c418820c2),(697,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step111300 : Forces 14 118 13 [1,7,0,3,0,10,9,5,0,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111301 : Forces 14 118 13 [1,7,12,3,0,10,9,5,0,0,11,4,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step111302 : Forces 14 118 13 [1,7,0,3,12,10,9,5,0,0,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111303 : Forces 14 118 13 [1,7,0,3,0,10,9,5,12,0,11,4,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step111304 : Forces 14 118 13 [1,7,0,3,0,10,9,5,0,12,11,4,2] [] Required := by
  refine priced 10001 [(192,p 0x6cd4a05a4e292626414834618830c2),(193,p 0x6cb4a0524e252622414834518828c2),(961,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step64349 : Forces 14 118 12 [1,7,0,3,0,10,9,5,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step111300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111301⟩, True.intro⟩, step111302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111303⟩, step111304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33637 : Forces 14 118 11 [1,7,0,3,0,10,9,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step64344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64345⟩, True.intro⟩, step64346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64347⟩, step64348⟩, step64349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64350 : Forces 14 118 12 [1,7,0,3,0,0,9,5,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64351 : Forces 14 118 12 [1,7,11,3,0,0,9,5,10,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step64352 : Forces 14 118 12 [1,7,0,3,11,0,9,5,10,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step111305 : Forces 14 118 13 [1,7,0,3,0,11,9,5,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step111306 : Forces 14 118 13 [1,7,12,3,0,11,9,5,10,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step111307 : Forces 14 118 13 [1,7,0,3,12,11,9,5,10,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step111308 : Forces 14 118 13 [1,7,0,3,0,11,9,5,10,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad22d682239482c518828c2),(417,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step149691 : Forces 14 118 14 [1,7,0,3,0,11,9,5,10,0,12,4,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step149692 : Forces 14 118 14 [1,7,13,3,0,11,9,5,10,0,12,4,2] [] Required := by
  refine collision 2 4 10 12 16 ?_
  decide +kernel

theorem step149693 : Forces 14 118 14 [1,7,0,3,13,11,9,5,10,0,12,4,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step149694 : Forces 14 118 14 [1,7,0,3,0,11,9,5,10,13,12,4,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step111309 : Forces 14 118 13 [1,7,0,3,0,11,9,5,10,0,12,4,2] [] Required := by
  refine splitGap ?_ step149691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149692⟩, True.intro⟩, step149693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64353 : Forces 14 118 12 [1,7,0,3,0,11,9,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step111305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111306⟩, True.intro⟩, step111307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111308⟩, step111309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64354 : Forces 14 118 12 [1,7,0,3,0,0,9,5,10,11,0,4,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64355 : Forces 14 118 12 [1,7,0,3,0,0,9,5,10,0,11,4,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step33638 : Forces 14 118 11 [1,7,0,3,0,0,9,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step64350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64351⟩, True.intro⟩, step64352⟩, step64353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64354⟩, step64355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33639 : Forces 14 118 11 [1,7,0,3,0,0,9,5,0,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c9a2414834518828c2),(1,p 0x6cd5a8a94940949c89a314824418820c2)] ?_
  decide +kernel

theorem step33640 : Forces 14 118 11 [1,7,0,3,0,0,9,5,0,0,10,4,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step17897 : Forces 14 118 10 [1,7,0,3,0,0,9,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step33634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33635⟩, True.intro⟩, step33636⟩, step33637⟩, True.intro⟩, True.intro⟩, step33638⟩, step33639⟩, step33640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33641 : Forces 14 118 11 [1,7,0,3,0,0,0,5,9,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step33642 : Forces 14 118 11 [1,7,10,3,0,0,0,5,9,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step33643 : Forces 14 118 11 [1,7,0,3,10,0,0,5,9,0,0,4,2] [] Required := by
  refine priced 10004 [(244,p 0x6db354918a4154c9314418834618830c2),(488,p 0x6db354916a4154c8314398834518828c2),(244,p 0x6db2d4914a41344731439882c518828c2),(487,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step64356 : Forces 14 118 12 [1,7,0,3,0,10,0,5,9,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step64357 : Forces 14 118 12 [1,7,11,3,0,10,0,5,9,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step64358 : Forces 14 118 12 [1,7,0,3,11,10,0,5,9,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step64359 : Forces 14 118 12 [1,7,0,3,0,10,11,5,9,0,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48d5205a8e294626494834618830c2),(1,p 0x1b6cd5246a90294722414834518828c2),(3,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step64360 : Forces 14 118 12 [1,7,0,3,0,10,0,5,9,11,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step111310 : Forces 14 118 13 [1,7,0,3,0,10,0,5,9,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111311 : Forces 14 118 13 [1,7,12,3,0,10,0,5,9,0,11,4,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step111312 : Forces 14 118 13 [1,7,0,3,12,10,0,5,9,0,11,4,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111313 : Forces 14 118 13 [1,7,0,3,0,10,12,5,9,0,11,4,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step111314 : Forces 14 118 13 [1,7,0,3,0,10,0,5,9,12,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step64361 : Forces 14 118 12 [1,7,0,3,0,10,0,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step111310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111311⟩, True.intro⟩, step111312⟩, True.intro⟩, step111313⟩, True.intro⟩, True.intro⟩, step111314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33644 : Forces 14 118 11 [1,7,0,3,0,10,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step64356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64357⟩, True.intro⟩, step64358⟩, True.intro⟩, step64359⟩, True.intro⟩, True.intro⟩, step64360⟩, step64361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64362 : Forces 14 118 12 [1,7,0,3,0,0,10,5,9,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step64363 : Forces 14 118 12 [1,7,11,3,0,0,10,5,9,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step64364 : Forces 14 118 12 [1,7,0,3,11,0,10,5,9,0,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step64365 : Forces 14 118 12 [1,7,0,3,0,11,10,5,9,0,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48d5205a8e294626494834618830c2),(1,p 0x1b6cd5246a90294722414834518828c2),(3,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step64366 : Forces 14 118 12 [1,7,0,3,0,0,10,5,9,11,0,4,2] [] Required := by
  refine priced 10001 [(545,p 0x1b356a1ab48b5a09a239482c518828c2),(91,p 0xd9ab50b5a499e39482c518828c2),(455,p 0xd9ab50b5a499e39482c418820c2),(182,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step64367 : Forces 14 118 12 [1,7,0,3,0,0,10,5,9,0,11,4,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step33645 : Forces 14 118 11 [1,7,0,3,0,0,10,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step64362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64363⟩, True.intro⟩, step64364⟩, step64365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64366⟩, step64367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33646 : Forces 14 118 11 [1,7,0,3,0,0,0,5,9,10,0,4,2] [] Required := by
  refine priced 9998 [(795,p 0x6cd5a86ad22d682a9a2394834518828c2),(228,p 0x366ad42d692689a314824418820c2),(113,p 0x1b2d6a2689a294824418820c2),(341,p 0x1e318c)] ?_
  decide +kernel

theorem step33647 : Forces 14 118 11 [1,7,0,3,0,0,0,5,9,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step17898 : Forces 14 118 10 [1,7,0,3,0,0,0,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step33641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33642⟩, True.intro⟩, step33643⟩, step33644⟩, step33645⟩, True.intro⟩, True.intro⟩, step33646⟩, step33647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17899 : Forces 14 118 10 [1,7,0,3,0,0,0,5,0,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2414834518828c2),(1,p 0xd9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step33648 : Forces 14 118 11 [1,7,0,3,0,0,0,5,0,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step33649 : Forces 14 118 11 [1,7,10,3,0,0,0,5,0,0,9,4,2] [] Required := by
  refine collision 2 4 10 12 13 ?_
  decide +kernel

theorem step33650 : Forces 14 118 11 [1,7,0,3,10,0,0,5,0,0,9,4,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step64368 : Forces 14 118 12 [1,7,0,3,0,10,0,5,0,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64369 : Forces 14 118 12 [1,7,11,3,0,10,0,5,0,0,9,4,2] [] Required := by
  refine priced 25 [(1,p 0x1b54a4a0990730f18a40c51852882942),(2,p 0x36a94941320e61e3148),(1,p 0x36a94941120e61a3148),(1,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step64370 : Forces 14 118 12 [1,7,0,3,11,10,0,5,0,0,9,4,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step111315 : Forces 14 118 13 [1,7,0,3,0,10,11,5,0,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step111316 : Forces 14 118 13 [1,7,12,3,0,10,11,5,0,0,9,4,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111317 : Forces 14 118 13 [1,7,0,3,12,10,11,5,0,0,9,4,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167764 : Forces 14 118 15 [1,7,0,3,0,10,11,5,12,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167765 : Forces 14 118 15 [1,7,14,3,0,10,11,5,12,0,9,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step167766 : Forces 14 118 15 [1,7,0,3,14,10,11,5,12,0,9,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step167767 : Forces 14 118 15 [1,7,0,3,0,10,11,5,12,14,9,4,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step149695 : Forces 14 118 14 [1,7,0,3,0,10,11,5,12,0,9,4,2] [] Required := by
  refine splitGap ?_ step167764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167765⟩, True.intro⟩, step167766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111318 : Forces 14 118 13 [1,7,0,3,0,10,11,5,12,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step149695
  decide +kernel

theorem step111319 : Forces 14 118 13 [1,7,0,3,0,10,11,5,0,12,9,4,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step64371 : Forces 14 118 12 [1,7,0,3,0,10,11,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step111315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111316⟩, True.intro⟩, step111317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111318⟩, step111319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111320 : Forces 14 118 13 [1,7,0,3,0,10,0,5,11,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step111321 : Forces 14 118 13 [1,7,12,3,0,10,0,5,11,0,9,4,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step111322 : Forces 14 118 13 [1,7,0,3,12,10,0,5,11,0,9,4,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step167768 : Forces 14 118 15 [1,7,0,3,0,10,12,5,11,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step167769 : Forces 14 118 15 [1,7,14,3,0,10,12,5,11,0,9,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step167770 : Forces 14 118 15 [1,7,0,3,14,10,12,5,11,0,9,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step167771 : Forces 14 118 15 [1,7,0,3,0,10,12,5,11,14,9,4,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step149696 : Forces 14 118 14 [1,7,0,3,0,10,12,5,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step167768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167769⟩, True.intro⟩, step167770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111323 : Forces 14 118 13 [1,7,0,3,0,10,12,5,11,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step149696
  decide +kernel

theorem step111324 : Forces 14 118 13 [1,7,0,3,0,10,0,5,11,12,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step64372 : Forces 14 118 12 [1,7,0,3,0,10,0,5,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step111320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111321⟩, True.intro⟩, step111322⟩, True.intro⟩, step111323⟩, True.intro⟩, True.intro⟩, step111324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64373 : Forces 14 118 12 [1,7,0,3,0,10,0,5,0,11,9,4,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33651 : Forces 14 118 11 [1,7,0,3,0,10,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step64368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64369⟩, True.intro⟩, step64370⟩, True.intro⟩, step64371⟩, True.intro⟩, step64372⟩, step64373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33652 : Forces 14 118 11 [1,7,0,3,0,0,10,5,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step33653 : Forces 14 118 11 [1,7,0,3,0,0,0,5,10,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step33654 : Forces 14 118 11 [1,7,0,3,0,0,0,5,0,10,9,4,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35282a9a2414834518828c2),(167,p 0x1b2d282a8a241482c518828c2),(167,p 0x1529282689e31482c418820c2),(500,p 0x1529282689e314824418820c2),(166,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step17900 : Forces 14 118 10 [1,7,0,3,0,0,0,5,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step33648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33649⟩, True.intro⟩, step33650⟩, step33651⟩, step33652⟩, True.intro⟩, step33653⟩, step33654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8687 : Forces 14 118 9 [1,7,0,3,0,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step17893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17894⟩, True.intro⟩, step17895⟩, step17896⟩, step17897⟩, True.intro⟩, step17898⟩, step17899⟩, step17900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3613 : Forces 14 118 8 [1,7,0,3,0,0,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step8687
  decide +kernel

theorem step3614 : Forces 14 118 8 [1,0,7,3,0,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10001 [(59,p 0x1b6db35282a9a2394818a3162882),(417,p 0x1b6db2d282a9a2394818a3162882),(59,p 0x1b6db2d282689e314818a3162882),(407,p 0x1b6d529282689e314814a3122082),(5,p 0x1b6d529282689a314814a3122082),(54,p 0xdb6a94941344d18a4122082),(162,p 0xdaea94941344d18a4122082),(88,p 0xdaaa92941144d18a4122082),(113,p 0xdaaa92941144d14a4122082),(49,p 0xdaaa92941144b14a4122082),(113,p 0x36aa64a5044f14a50e1882)] ?_
  decide +kernel

theorem step3615 : Forces 14 118 8 [1,0,0,3,7,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(120,p 0x1b6db2d282a99062883106962882),(723,p 0x1b6db2d282a99062873106962882),(121,p 0x1b6d525282689062873106962882),(120,p 0xdaa99294113c631438e1882)] ?_
  decide +kernel

theorem step8688 : Forces 14 118 9 [1,0,0,3,0,7,0,5,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step33655 : Forces 14 118 11 [1,8,0,3,0,7,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step33656 : Forces 14 118 11 [1,8,10,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step33657 : Forces 14 118 11 [1,8,0,3,10,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6cb4a0a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step33658 : Forces 14 118 11 [1,8,0,3,0,7,10,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(237,p 0x6db6cd4a05a4e29262649483c618830c2),(95,p 0x6db5ca4a04a4e25262241482c418820c2),(948,p 0x36daa525025271e314824418820c2),(94,p 0x36aa64a5025271a314824418820c2),(285,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step33659 : Forces 14 118 11 [1,8,0,3,0,7,0,5,10,0,0,4,2] [] Required := by
  refine priced 10002 [(333,p 0x6db35491aa41728e626414834618830c2),(167,p 0x6db35491aa41528e622414834618830c2),(667,p 0x6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step33660 : Forces 14 118 11 [1,8,0,3,0,7,0,5,0,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622414834518828c2),(1,p 0x6cd5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step64374 : Forces 14 118 12 [1,8,0,3,0,7,0,5,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step64375 : Forces 14 118 12 [1,8,11,3,0,7,0,5,0,0,10,4,2] [] Required := by
  refine collision 2 4 10 12 14 ?_
  decide +kernel

theorem step64376 : Forces 14 118 12 [1,8,0,3,11,7,0,5,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step64377 : Forces 14 118 12 [1,8,0,3,0,7,11,5,0,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step64378 : Forces 14 118 12 [1,8,0,3,0,7,0,5,11,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step64379 : Forces 14 118 12 [1,8,0,3,0,7,0,5,0,11,10,4,2] [] Required := by
  refine priced 10000 [(263,p 0xd98941524e622414834518828c2),(263,p 0xd96941524e622414834518828c2),(527,p 0xb94941320e61e314824418820c2),(263,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step33661 : Forces 14 118 11 [1,8,0,3,0,7,0,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step64374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64375⟩, True.intro⟩, step64376⟩, True.intro⟩, step64377⟩, True.intro⟩, step64378⟩, step64379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17901 : Forces 14 118 10 [1,8,0,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step33655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33656⟩, True.intro⟩, step33657⟩, True.intro⟩, step33658⟩, True.intro⟩, step33659⟩, step33660⟩, step33661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8689 : Forces 14 118 9 [1,8,0,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step17901
  decide +kernel

theorem step8690 : Forces 14 118 9 [1,0,8,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(417,p 0xdb6b94941324e61e314818a3122082),(416,p 0xdb6b94941320e61e314818a3122082),(417,p 0xdb6a94941320e61a314818a3122082),(417,p 0x6d754a4a0990730d18a4122082)] ?_
  decide +kernel

theorem step8691 : Forces 14 118 9 [1,0,0,3,8,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xdb6d96941524e61072883906962882),(3,p 0xdb6d96941524e61072873906962882),(1,p 0xdb6a94941324e61072873906962882)] ?_
  decide +kernel

theorem step8692 : Forces 14 118 9 [1,0,0,3,0,7,8,5,0,0,0,4,2] [] Required := by
  refine priced 5003 [(108,p 0xdb6d9a940d49c5a4c4c929089e3882),(43,p 0xdb6a94940949c4a4c3c62904922082),(431,p 0x6db54a4a04a4e3c62904922082),(43,p 0x6d75494a04a4e3c62904922082),(86,p 0x6d54c94a04a4e34529048a1082)] ?_
  decide +kernel

theorem step8693 : Forces 14 118 9 [1,0,0,3,0,7,0,5,8,0,0,4,2] [] Required := by
  refine priced 10000 [(223,p 0xdb66a9235482e51cc4c929079a3082),(149,p 0xdb66a9235482a49cc4c829069a3082),(37,p 0xdb66a9235482a49cc4482906962882),(706,p 0xdb6529229482649cc3462905922082),(632,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step8694 : Forces 14 118 9 [1,0,0,3,0,7,0,5,0,8,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a49cc4472906962882),(1,p 0xd9ab51529282641cc3c62904922082)] ?_
  decide +kernel

theorem step8695 : Forces 14 118 9 [1,0,0,3,0,7,0,5,0,0,8,4,2] [] Required := by
  refine priced 10002 [(503,p 0x6db35282a49cc4482906962882),(101,p 0x6d729282649cc4482906962882),(67,p 0x6d529282641cc3c62904922082),(571,p 0x65525282641cc3462904922082),(67,p 0x55325282239cc2c529048a1082)] ?_
  decide +kernel

theorem step3616 : Forces 14 118 8 [1,0,0,3,0,7,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step8688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8689⟩, step8690⟩, True.intro⟩, step8691⟩, True.intro⟩, step8692⟩, True.intro⟩, step8693⟩, step8694⟩, step8695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3617 : Forces 14 118 8 [1,0,0,3,0,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(488,p 0x1b6db2d281493934482905962882),(488,p 0x1b6d529281293933c62905922082),(244,p 0x1b6d529281293913462905922082),(243,p 0xdaa992940f2c529048a1082)] ?_
  decide +kernel

theorem step3618 : Forces 14 118 8 [1,0,0,3,0,0,0,5,7,0,0,4,2] [] Required := by
  refine priced 9996 [(29,p 0x1b6cd5246a905534c829069a3082),(612,p 0x1b6cd5246a905534482906962882),(146,p 0x1b5ca52452904d33462905922082),(58,p 0x1b5ca52452904d13462905922082),(146,p 0xdae52924d13462904922082),(204,p 0xdaa52924d13452904922082),(146,p 0x62d618c60a1082)] ?_
  decide +kernel

theorem step3619 : Forces 14 118 8 [1,0,0,3,0,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step3620 : Forces 14 118 8 [1,0,0,3,0,0,0,5,0,0,7,4,2] [] Required := by
  refine priced 10004 [(54,p 0xdb66a5055344829069a3082),(484,p 0xdb66a505534482906962882),(215,p 0xdaa4a504d13c62905922082),(430,p 0xcaa4a504d13462904922082),(215,p 0xaa64a5044f2c529048a1082),(107,p 0x18c60a1082)] ?_
  decide +kernel

theorem step1639 : Forces 14 118 7 [1,0,0,3,0,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3613⟩, step3614⟩, True.intro⟩, step3615⟩, step3616⟩, step3617⟩, True.intro⟩, step3618⟩, step3619⟩, step3620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step762 : Forces 14 118 6 [1,0,0,3,0,0,0,5,0,0,0,4,2] [] Required := by
  refine advance 11 13 ?_ step1639
  decide +kernel

theorem step3621 : Forces 14 118 8 [1,0,0,3,0,0,0,0,5,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa4975534472906962882),(2,p 0x36d94a4954d13c62904922082),(2,p 0x3652944d13c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
