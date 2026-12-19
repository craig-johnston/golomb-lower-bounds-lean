import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10204 : Forces 14 118 9 [1,4,0,0,6,0,0,0,0,3,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step10205 : Forces 14 118 9 [1,4,8,0,6,0,0,0,0,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51b5d544831468c41852082902),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step10206 : Forces 14 118 9 [1,4,0,8,6,0,0,0,0,3,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d54c8314398834518828c2),(1,p 0xd9ab515553447314318824418820c2)] ?_
  decide +kernel

theorem step36580 : Forces 14 118 11 [1,4,0,0,6,8,0,0,0,3,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step36581 : Forces 14 118 11 [1,4,10,0,6,8,0,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step36582 : Forces 14 118 11 [1,4,0,10,6,8,0,0,0,3,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x6cd5a8daea92730839439c83c618830c2),(5,p 0x6cd5a8daea92730839439c834518828c2),(1,p 0x6cd5a8daa890730839439c834518828c2)] ?_
  decide +kernel

theorem step69355 : Forces 14 118 12 [1,4,0,0,6,8,10,0,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step115713 : Forces 14 118 13 [1,4,11,0,6,8,10,0,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115714 : Forces 14 118 13 [1,4,11,12,6,8,10,0,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step151537 : Forces 14 118 14 [1,4,11,0,6,8,10,12,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151538 : Forces 14 118 14 [1,4,11,13,6,8,10,12,0,3,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step151539 : Forces 14 118 14 [1,4,11,0,6,8,10,12,13,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151540 : Forces 14 118 14 [1,4,11,0,6,8,10,12,0,3,13,7,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step115715 : Forces 14 118 13 [1,4,11,0,6,8,10,12,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151539⟩, True.intro⟩, step151540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115716 : Forces 14 118 13 [1,4,11,0,6,8,10,0,12,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115717 : Forces 14 118 13 [1,4,11,0,6,8,10,0,0,3,12,7,2] [] Required := by
  refine collision 4 7 9 13 24 ?_
  decide +kernel

theorem step69356 : Forces 14 118 12 [1,4,11,0,6,8,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115715⟩, step115716⟩, True.intro⟩, step115717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69357 : Forces 14 118 12 [1,4,0,11,6,8,10,0,0,3,0,7,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a36c94838a418420a34618830c2),(1,p 0x1b356a36b94838a418420a34518828c2),(3,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a948389418420a34518828c2),(1,p 0x1b356a36a948388418420a2c418820c2),(1,p 0x1b356a2ea948388418420a2c418820c2),(3,p 0xd9ab51554841c420c24418820c2),(1,p 0xd9ab51554841c420c24318818c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step115718 : Forces 14 118 13 [1,4,0,0,6,8,10,11,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step151541 : Forces 14 118 14 [1,4,12,0,6,8,10,11,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151542 : Forces 14 118 14 [1,4,12,13,6,8,10,11,0,3,0,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step151543 : Forces 14 118 14 [1,4,12,0,6,8,10,11,13,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151544 : Forces 14 118 14 [1,4,12,0,6,8,10,11,0,3,13,7,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step115719 : Forces 14 118 13 [1,4,12,0,6,8,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151543⟩, True.intro⟩, step151544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115720 : Forces 14 118 13 [1,4,0,12,6,8,10,11,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step115721 : Forces 14 118 13 [1,4,0,0,6,8,10,11,12,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step115722 : Forces 14 118 13 [1,4,0,0,6,8,10,11,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step69358 : Forces 14 118 12 [1,4,0,0,6,8,10,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115719⟩, step115720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115721⟩, True.intro⟩, step115722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69359 : Forces 14 118 12 [1,4,0,0,6,8,10,0,11,3,0,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69360 : Forces 14 118 12 [1,4,0,0,6,8,10,0,0,3,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step36583 : Forces 14 118 11 [1,4,0,0,6,8,10,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69356⟩, step69357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69358⟩, step69359⟩, True.intro⟩, step69360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69361 : Forces 14 118 12 [1,4,0,0,6,8,0,10,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step115723 : Forces 14 118 13 [1,4,11,0,6,8,0,10,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115724 : Forces 14 118 13 [1,4,11,12,6,8,0,10,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151545 : Forces 14 118 14 [1,4,11,0,6,8,12,10,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151546 : Forces 14 118 14 [1,4,11,13,6,8,12,10,0,3,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step151547 : Forces 14 118 14 [1,4,11,0,6,8,12,10,13,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step151548 : Forces 14 118 14 [1,4,11,0,6,8,12,10,0,3,13,7,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step115725 : Forces 14 118 13 [1,4,11,0,6,8,12,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151547⟩, True.intro⟩, step151548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115726 : Forces 14 118 13 [1,4,11,0,6,8,0,10,12,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115727 : Forces 14 118 13 [1,4,11,0,6,8,0,10,0,3,12,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69362 : Forces 14 118 12 [1,4,11,0,6,8,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115724⟩, True.intro⟩, True.intro⟩, step115725⟩, True.intro⟩, step115726⟩, True.intro⟩, step115727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69363 : Forces 14 118 12 [1,4,0,11,6,8,0,10,0,3,0,7,2] [] Required := by
  refine priced 82 [(1,p 0x366ad46cb4a0a92730839439c834618830c2),(6,p 0x366ad46cb4a0a92730839439c834518828c2),(1,p 0x366ad45ca4a0890730839439c834518828c2)] ?_
  decide +kernel

theorem step115728 : Forces 14 118 13 [1,4,0,0,6,8,11,10,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step151549 : Forces 14 118 14 [1,4,12,0,6,8,11,10,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151550 : Forces 14 118 14 [1,4,12,13,6,8,11,10,0,3,0,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step151551 : Forces 14 118 14 [1,4,12,0,6,8,11,10,13,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151552 : Forces 14 118 14 [1,4,12,0,6,8,11,10,0,3,13,7,2] [] Required := by
  refine collision 4 7 9 13 25 ?_
  decide +kernel

theorem step115729 : Forces 14 118 13 [1,4,12,0,6,8,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151551⟩, True.intro⟩, step151552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115730 : Forces 14 118 13 [1,4,0,12,6,8,11,10,0,3,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49c524c34618830c2),(833,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step115731 : Forces 14 118 13 [1,4,0,0,6,8,11,10,12,3,0,7,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step115732 : Forces 14 118 13 [1,4,0,0,6,8,11,10,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step69364 : Forces 14 118 12 [1,4,0,0,6,8,11,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115729⟩, step115730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115731⟩, True.intro⟩, step115732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69365 : Forces 14 118 12 [1,4,0,0,6,8,0,10,11,3,0,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69366 : Forces 14 118 12 [1,4,0,0,6,8,0,10,0,3,11,7,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step36584 : Forces 14 118 11 [1,4,0,0,6,8,0,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69362⟩, step69363⟩, True.intro⟩, True.intro⟩, step69364⟩, True.intro⟩, step69365⟩, True.intro⟩, step69366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36585 : Forces 14 118 11 [1,4,0,0,6,8,0,0,10,3,0,7,2] [] Required := by
  refine priced 9999 [(129,p 0x6cd5a86ad26d728e612728f34518828c2),(772,p 0x6cd5a86ad25d524e610728f34518828c2),(86,p 0x6cd5a85ad25511ce60e72891c318818c2)] ?_
  decide +kernel

theorem step36586 : Forces 14 118 11 [1,4,0,0,6,8,0,0,0,3,10,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b5d520e610728f34518828c2),(1,p 0x154511ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step19363 : Forces 14 118 10 [1,4,0,0,6,8,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step36580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36581⟩, step36582⟩, True.intro⟩, True.intro⟩, step36583⟩, step36584⟩, step36585⟩, True.intro⟩, step36586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10207 : Forces 14 118 9 [1,4,0,0,6,8,0,0,0,3,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19363
  decide +kernel

theorem step36587 : Forces 14 118 11 [1,4,0,0,6,0,8,0,0,3,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69367 : Forces 14 118 12 [1,4,10,0,6,0,8,0,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69368 : Forces 14 118 12 [1,4,10,11,6,0,8,0,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step115733 : Forces 14 118 13 [1,4,10,0,6,11,8,0,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step115734 : Forces 14 118 13 [1,4,10,12,6,11,8,0,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step151553 : Forces 14 118 14 [1,4,10,0,6,11,8,12,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151554 : Forces 14 118 14 [1,4,10,13,6,11,8,12,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step151555 : Forces 14 118 14 [1,4,10,0,6,11,8,12,13,3,0,7,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step151556 : Forces 14 118 14 [1,4,10,0,6,11,8,12,0,3,13,7,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step115735 : Forces 14 118 13 [1,4,10,0,6,11,8,12,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151555⟩, True.intro⟩, step151556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115736 : Forces 14 118 13 [1,4,10,0,6,11,8,0,12,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115737 : Forces 14 118 13 [1,4,10,0,6,11,8,0,0,3,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69369 : Forces 14 118 12 [1,4,10,0,6,11,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115735⟩, step115736⟩, True.intro⟩, step115737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115738 : Forces 14 118 13 [1,4,10,0,6,0,8,11,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step115739 : Forces 14 118 13 [1,4,10,12,6,0,8,11,0,3,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step151557 : Forces 14 118 14 [1,4,10,0,6,12,8,11,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151558 : Forces 14 118 14 [1,4,10,13,6,12,8,11,0,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step151559 : Forces 14 118 14 [1,4,10,0,6,12,8,11,13,3,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0x1b356a1ab48b5a078c41852082902),(323,p 0x1b356a1ab48b5a068a41852082902),(322,p 0x5ad6)] ?_
  decide +kernel

theorem step151560 : Forces 14 118 14 [1,4,10,0,6,12,8,11,0,3,13,7,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step115740 : Forces 14 118 13 [1,4,10,0,6,12,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151559⟩, True.intro⟩, step151560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115741 : Forces 14 118 13 [1,4,10,0,6,0,8,11,12,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115742 : Forces 14 118 13 [1,4,10,0,6,0,8,11,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step69370 : Forces 14 118 12 [1,4,10,0,6,0,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115739⟩, True.intro⟩, step115740⟩, True.intro⟩, True.intro⟩, step115741⟩, True.intro⟩, step115742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69371 : Forces 14 118 12 [1,4,10,0,6,0,8,0,11,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69372 : Forces 14 118 12 [1,4,10,0,6,0,8,0,0,3,11,7,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36588 : Forces 14 118 11 [1,4,10,0,6,0,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69368⟩, True.intro⟩, step69369⟩, True.intro⟩, step69370⟩, step69371⟩, True.intro⟩, step69372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36589 : Forces 14 118 11 [1,4,0,10,6,0,8,0,0,3,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8daa520e448314398834518828c2)] ?_
  decide +kernel

theorem step69373 : Forces 14 118 12 [1,4,0,0,6,10,8,0,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69374 : Forces 14 118 12 [1,4,11,0,6,10,8,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69375 : Forces 14 118 12 [1,4,0,11,6,10,8,0,0,3,0,7,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a36c94838a418420a34618830c2),(1,p 0x1b356a36b94838a418420a34518828c2),(3,p 0x1b356a36b948389418420a34518828c2),(1,p 0x1b356a36a948389418420a34518828c2),(1,p 0x1b356a36a948388418420a2c418820c2),(1,p 0x1b356a2ea948388418420a2c418820c2),(3,p 0xd9ab51554841c420c24418820c2),(1,p 0xd9ab51554841c420c24318818c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step115743 : Forces 14 118 13 [1,4,0,0,6,10,8,11,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115744 : Forces 14 118 13 [1,4,12,0,6,10,8,11,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step115745 : Forces 14 118 13 [1,4,0,12,6,10,8,11,0,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step115746 : Forces 14 118 13 [1,4,0,0,6,10,8,11,12,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step115747 : Forces 14 118 13 [1,4,0,0,6,10,8,11,0,3,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step69376 : Forces 14 118 12 [1,4,0,0,6,10,8,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115744⟩, step115745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115746⟩, True.intro⟩, step115747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69377 : Forces 14 118 12 [1,4,0,0,6,10,8,0,11,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step69378 : Forces 14 118 12 [1,4,0,0,6,10,8,0,0,3,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step36590 : Forces 14 118 11 [1,4,0,0,6,10,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69374⟩, step69375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69376⟩, step69377⟩, True.intro⟩, step69378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69379 : Forces 14 118 12 [1,4,0,0,6,0,8,10,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step115748 : Forces 14 118 13 [1,4,11,0,6,0,8,10,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step115749 : Forces 14 118 13 [1,4,11,12,6,0,8,10,0,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step115750 : Forces 14 118 13 [1,4,11,0,6,12,8,10,0,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step115751 : Forces 14 118 13 [1,4,11,0,6,0,8,10,12,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115752 : Forces 14 118 13 [1,4,11,0,6,0,8,10,0,3,12,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69380 : Forces 14 118 12 [1,4,11,0,6,0,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115749⟩, True.intro⟩, step115750⟩, True.intro⟩, True.intro⟩, step115751⟩, True.intro⟩, step115752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69381 : Forces 14 118 12 [1,4,0,11,6,0,8,10,0,3,0,7,2] [] Required := by
  refine priced 10000 [(847,p 0x366ad46cb4a0524e4c8314398834518828c2),(170,p 0x1b356a2a525044831439882c518828c2)] ?_
  decide +kernel

theorem step115753 : Forces 14 118 13 [1,4,0,0,6,11,8,10,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115754 : Forces 14 118 13 [1,4,12,0,6,11,8,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step115755 : Forces 14 118 13 [1,4,0,12,6,11,8,10,0,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step115756 : Forces 14 118 13 [1,4,0,0,6,11,8,10,12,3,0,7,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step115757 : Forces 14 118 13 [1,4,0,0,6,11,8,10,0,3,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step69382 : Forces 14 118 12 [1,4,0,0,6,11,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115754⟩, step115755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115756⟩, True.intro⟩, step115757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69383 : Forces 14 118 12 [1,4,0,0,6,0,8,10,11,3,0,7,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69384 : Forces 14 118 12 [1,4,0,0,6,0,8,10,0,3,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step36591 : Forces 14 118 11 [1,4,0,0,6,0,8,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69380⟩, step69381⟩, True.intro⟩, step69382⟩, True.intro⟩, True.intro⟩, step69383⟩, True.intro⟩, step69384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36592 : Forces 14 118 11 [1,4,0,0,6,0,8,0,10,3,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step36593 : Forces 14 118 11 [1,4,0,0,6,0,8,0,0,3,10,7,2] [] Required := by
  refine priced 9999 [(882,p 0x1b5ca41c890628f2c518828c2),(294,p 0x154c841c78c628b24318818c2),(295,p 0x1344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19364 : Forces 14 118 10 [1,4,0,0,6,0,8,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step36587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36588⟩, step36589⟩, True.intro⟩, step36590⟩, True.intro⟩, step36591⟩, step36592⟩, True.intro⟩, step36593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10208 : Forces 14 118 9 [1,4,0,0,6,0,8,0,0,3,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19364
  decide +kernel

theorem step36594 : Forces 14 118 11 [1,4,0,0,6,0,0,8,0,3,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step69385 : Forces 14 118 12 [1,4,10,0,6,0,0,8,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69386 : Forces 14 118 12 [1,4,10,11,6,0,0,8,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step115758 : Forces 14 118 13 [1,4,10,0,6,11,0,8,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step115759 : Forces 14 118 13 [1,4,10,12,6,11,0,8,0,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151561 : Forces 14 118 14 [1,4,10,0,6,11,12,8,0,3,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151562 : Forces 14 118 14 [1,4,10,13,6,11,12,8,0,3,0,7,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step151563 : Forces 14 118 14 [1,4,10,0,6,11,12,8,13,3,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0x1b356a1ab48b5a078c41852082902),(323,p 0x1b356a1ab48b5a068a41852082902),(322,p 0x5ad6)] ?_
  decide +kernel

theorem step151564 : Forces 14 118 14 [1,4,10,0,6,11,12,8,0,3,13,7,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step115760 : Forces 14 118 13 [1,4,10,0,6,11,12,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step151561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151563⟩, True.intro⟩, step151564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115761 : Forces 14 118 13 [1,4,10,0,6,11,0,8,12,3,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step115762 : Forces 14 118 13 [1,4,10,0,6,11,0,8,0,3,12,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step69387 : Forces 14 118 12 [1,4,10,0,6,11,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115759⟩, True.intro⟩, True.intro⟩, step115760⟩, True.intro⟩, step115761⟩, True.intro⟩, step115762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69388 : Forces 14 118 12 [1,4,10,0,6,0,11,8,0,3,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad46cb4a0524e44831468a41852082902),(370,p 0x366ad45ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step69389 : Forces 14 118 12 [1,4,10,0,6,0,0,8,11,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step69390 : Forces 14 118 12 [1,4,10,0,6,0,0,8,0,3,11,7,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36595 : Forces 14 118 11 [1,4,10,0,6,0,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69386⟩, True.intro⟩, step69387⟩, step69388⟩, True.intro⟩, step69389⟩, True.intro⟩, step69390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36596 : Forces 14 118 11 [1,4,0,10,6,0,0,8,0,3,0,7,2] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a8d9a94154c8314418834518828c2),(278,p 0x6cd5a8d9894154c8314418834518828c2),(277,p 0x6cd5a8b94941344831431882c518828c2),(278,p 0x6cd5a8a94941344831431882c418820c2)] ?_
  decide +kernel

theorem step69391 : Forces 14 118 12 [1,4,0,0,6,10,0,8,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step69392 : Forces 14 118 12 [1,4,11,0,6,10,0,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step69393 : Forces 14 118 12 [1,4,0,11,6,10,0,8,0,3,0,7,2] [] Required := by
  refine priced 82 [(1,p 0x366ad46cb4a0a92730839439c834618830c2),(6,p 0x366ad46cb4a0a92730839439c834518828c2),(1,p 0x366ad45ca4a0890730839439c834518828c2)] ?_
  decide +kernel

theorem step115763 : Forces 14 118 13 [1,4,0,0,6,10,11,8,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115764 : Forces 14 118 13 [1,4,12,0,6,10,11,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step115765 : Forces 14 118 13 [1,4,0,12,6,10,11,8,0,3,0,7,2] [] Required := by
  refine priced 100 [(1,p 0x6cd5a8d98940a49c524c34618830c2),(1,p 0x6cd5a8d96940a49c524c34518828c2),(3,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x6cd5a8d94940a49c4a4c34518828c2),(1,p 0x366ad46ca4a0524e2c418820c2),(1,p 0x366ad45ca4a0524e2c418820c2),(3,p 0x1b356a2a525024418820c2),(1,p 0x1b356a2a525024318818c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step115766 : Forces 14 118 13 [1,4,0,0,6,10,11,8,12,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step115767 : Forces 14 118 13 [1,4,0,0,6,10,11,8,0,3,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step69394 : Forces 14 118 12 [1,4,0,0,6,10,11,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115764⟩, step115765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115766⟩, True.intro⟩, step115767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69395 : Forces 14 118 12 [1,4,0,0,6,10,0,8,11,3,0,7,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41528e610728f34518828c2),(2,p 0x366ad4356916b41524e610728f34518828c2),(1,p 0x366ad4356916b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step69396 : Forces 14 118 12 [1,4,0,0,6,10,0,8,0,3,11,7,2] [] Required := by
  refine priced 80 [(4,p 0xd96941524e610728f34518828c2),(1,p 0xd96941520e610728d34518828c2),(2,p 0xb94941120e610728d2c418820c2),(4,p 0xa94941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step36597 : Forces 14 118 11 [1,4,0,0,6,10,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69392⟩, step69393⟩, True.intro⟩, True.intro⟩, step69394⟩, True.intro⟩, step69395⟩, True.intro⟩, step69396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69397 : Forces 14 118 12 [1,4,0,0,6,0,10,8,0,3,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step115768 : Forces 14 118 13 [1,4,11,0,6,0,10,8,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step115769 : Forces 14 118 13 [1,4,11,12,6,0,10,8,0,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step115770 : Forces 14 118 13 [1,4,11,0,6,12,10,8,0,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step115771 : Forces 14 118 13 [1,4,11,0,6,0,10,8,12,3,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step115772 : Forces 14 118 13 [1,4,11,0,6,0,10,8,0,3,12,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step69398 : Forces 14 118 12 [1,4,11,0,6,0,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115769⟩, True.intro⟩, step115770⟩, True.intro⟩, True.intro⟩, step115771⟩, True.intro⟩, step115772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69399 : Forces 14 118 12 [1,4,0,11,6,0,10,8,0,3,0,7,2] [] Required := by
  refine priced 10000 [(847,p 0x366ad46cb4a0524e4c8314398834518828c2),(170,p 0x1b356a2a525044831439882c518828c2)] ?_
  decide +kernel

theorem step115773 : Forces 14 118 13 [1,4,0,0,6,11,10,8,0,3,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step115774 : Forces 14 118 13 [1,4,12,0,6,11,10,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step115775 : Forces 14 118 13 [1,4,0,12,6,11,10,8,0,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step115776 : Forces 14 118 13 [1,4,0,0,6,11,10,8,12,3,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step115777 : Forces 14 118 13 [1,4,0,0,6,11,10,8,0,3,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step69400 : Forces 14 118 12 [1,4,0,0,6,11,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step115773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115774⟩, step115775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115776⟩, True.intro⟩, step115777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69401 : Forces 14 118 12 [1,4,0,0,6,0,10,8,11,3,0,7,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69402 : Forces 14 118 12 [1,4,0,0,6,0,10,8,0,3,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step36598 : Forces 14 118 11 [1,4,0,0,6,0,10,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step69397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69398⟩, step69399⟩, True.intro⟩, step69400⟩, True.intro⟩, True.intro⟩, step69401⟩, True.intro⟩, step69402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36599 : Forces 14 118 11 [1,4,0,0,6,0,0,8,10,3,0,7,2] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad235682ea94628f34518828c2),(682,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step36600 : Forces 14 118 11 [1,4,0,0,6,0,0,8,0,3,10,7,2] [] Required := by
  refine priced 9998 [(206,p 0x1b35282a990629134518828c2),(103,p 0x1b31282a890628f2c518828c2),(619,p 0x17292826890628d2c418820c2),(103,p 0x1529282288c628d24418820c2),(515,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step19365 : Forces 14 118 10 [1,4,0,0,6,0,0,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step36594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36595⟩, step36596⟩, True.intro⟩, step36597⟩, step36598⟩, True.intro⟩, step36599⟩, True.intro⟩, step36600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10209 : Forces 14 118 9 [1,4,0,0,6,0,0,8,0,3,0,7,2] [] Required := by
  refine advance 11 13 ?_ step19365
  decide +kernel

theorem step10210 : Forces 14 118 9 [1,4,0,0,6,0,0,0,8,3,0,7,2] [] Required := by
  refine priced 42 [(1,p 0xd9ab50d5a4baaa90628f34518828c2),(2,p 0xd9ab50d5a4baa990628f34518828c2),(1,p 0xd9ab50d5a4baa990628d2c518828c2),(1,p 0x172d6a2279e318a1c318818c2)] ?_
  decide +kernel

theorem step10211 : Forces 14 118 9 [1,4,0,0,6,0,0,0,0,3,8,7,2] [] Required := by
  refine priced 10001 [(517,p 0x36baa990628f34518828c2),(62,p 0x2eaa6890628f2c518828c2),(27,p 0x2eaa688e628d2c518828c2),(418,p 0x2eaa688e628d24418820c2),(27,p 0x2e9a678e628d24418820c2),(10,p 0x269a278c628d1c318818c2),(99,p 0x269a278c628b1c318818c2),(275,p 0x269a278c62891c318818c2),(10,p 0x269a268c62891c318818c2),(79,p 0x134d134631448e18c4),(10,p 0x4d144631848e18c4),(179,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step4355 : Forces 14 118 8 [1,4,0,0,6,0,0,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step10204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10205⟩, step10206⟩, True.intro⟩, step10207⟩, step10208⟩, step10209⟩, step10210⟩, True.intro⟩, step10211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4356 : Forces 14 118 8 [1,4,0,0,0,6,0,0,0,3,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa49cc44f34518828c2),(2,p 0x6db356a2aaa641cc3cd24418820c2),(2,p 0x1b356b269a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4357 : Forces 14 118 8 [1,4,7,0,0,6,0,0,0,3,0,0,2] [] Required := by
  refine priced 10003 [(51,p 0x36d9ab51b5d528e62278c41862083102),(411,p 0x36d9ab51b5d528e62268c41862083102),(717,p 0x36d9ab51555120e61e58841842082102),(103,p 0xdb65ad45534483986922106),(615,p 0xd96b59544f1ce61a2108),(52,p 0x365ad64d13c7398314a),(256,p 0xc6304210)] ?_
  decide +kernel

theorem step4358 : Forces 14 118 8 [1,4,0,7,0,6,0,0,0,3,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51b5d524e622394834518828c2),(1,p 0x36d9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step4359 : Forces 14 118 8 [1,4,0,0,7,6,0,0,0,3,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51b5d528e610728f34618830c2),(1,p 0x36d9ab51555120e60e728b24318818c2)] ?_
  decide +kernel

theorem step10212 : Forces 14 118 9 [1,4,0,0,0,6,7,0,0,3,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5ca41c4a0c44f34518828c2),(2,p 0x36d9ab51554941c420c3cd24418820c2),(2,p 0x6cd5ac9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10213 : Forces 14 118 9 [1,4,8,0,0,6,7,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step10214 : Forces 14 118 9 [1,4,0,8,0,6,7,0,0,3,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8dae520e250622394834518828c2),(1,p 0x1b6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10215 : Forces 14 118 9 [1,4,0,0,8,6,7,0,0,3,0,0,2] [] Required := by
  refine priced 10007 [(556,p 0x1b6cd5a8db25a0e29061482913c718838c2),(555,p 0x6db356a2a89083891c318818c2)] ?_
  decide +kernel

theorem step10216 : Forces 14 118 9 [1,4,0,0,0,6,7,8,0,3,0,0,2] [] Required := by
  refine priced 9997 [(162,p 0x1b6cd5a8d9a940b49c5a4c55144718838c2),(195,p 0x1b6cd5a8b94940a49c524c44d2c418820c2),(195,p 0xdb66ad454a4a04a4e44d24418820c2),(649,p 0xdb66ad454a4a04a4e3cd24418820c2),(195,p 0xdb66ad454a4a04a4e3cb24318818c2),(65,p 0x1b5cb5a852523c91c318818c2)] ?_
  decide +kernel

theorem step10217 : Forces 14 118 9 [1,4,0,0,0,6,7,0,8,3,0,0,2] [] Required := by
  refine priced 10000 [(843,p 0x1b6cd5a86ad25ca41c4a0c44f34518828c2),(121,p 0x1b6cd5a86ad25ca41c4a0c3cb24418820c2),(120,p 0x1b356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step10218 : Forces 14 118 9 [1,4,0,0,0,6,7,0,0,3,8,0,2] [] Required := by
  refine priced 10000 [(23,p 0x1b358b1ac51b6cd41c6a0c54f34518828c2),(508,p 0x1b358b1ac51b5ca41c4a0c44f34518828c2),(23,p 0x1b358b1ac51b5ca41c4a0c44f24418820c2),(46,p 0x1b358b1ac51754941c420c3cd24418820c2),(555,p 0x1b358b1ac51554941c420c3cd24418820c2),(46,p 0xd9ac58d628aa2420e3cb24318818c2),(254,p 0xd9ac58d628aa2420e3c91c318818c2)] ?_
  decide +kernel

theorem step19366 : Forces 14 118 10 [1,4,0,0,0,6,7,0,0,3,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step19367 : Forces 14 118 10 [1,4,9,0,0,6,7,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step19368 : Forces 14 118 10 [1,4,0,9,0,6,7,0,0,3,0,8,2] [] Required := by
  refine priced 9998 [(270,p 0x6cd5a8daa520e25062239482c518828c2),(271,p 0x6cd5a8baa520e25061e39482c418820c2),(270,p 0x6cd5a8baa520e21061e39482c418820c2),(270,p 0x6cd5a8baa4a0e21061e39482c418820c2),(270,p 0x6cd5a8baa4a0e21061e31482c418820c2)] ?_
  decide +kernel

theorem step19369 : Forces 14 118 10 [1,4,0,0,9,6,7,0,0,3,0,8,2] [] Required := by
  refine priced 10002 [(413,p 0x6cd5a8db65a0e29061482913c718838c2),(83,p 0x6cd5a8dae520e250610828f34518828c2),(83,p 0x6cd5a8baa520e210610828f2c518828c2),(495,p 0x1b316a2a890838b1c318818c2),(248,p 0x192d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step19370 : Forces 14 118 10 [1,4,0,0,0,6,7,9,0,3,0,8,2] [] Required := by
  refine priced 137 [(3,p 0x6cd5a8d9a940c49c5a4c5513c718838c2),(2,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(12,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x64b5a852523c91c318818c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step19371 : Forces 14 118 10 [1,4,0,0,0,6,7,0,9,3,0,8,2] [] Required := by
  refine priced 9999 [(145,p 0x6cd5a86ad264a41c520c4cf34518828c2),(580,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(289,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(145,p 0x529418c6)] ?_
  decide +kernel

theorem step19372 : Forces 14 118 10 [1,4,0,0,0,6,7,0,0,3,9,8,2] [] Required := by
  refine priced 10001 [(308,p 0x1b5c941c420c3cd24418820c2),(77,p 0x1b5c841c420c3cd24418820c2),(307,p 0x1754841c420c3cd24418820c2),(154,p 0x174c841c420c3cd24418820c2),(846,p 0x174c841c420c3cd24318818c2),(77,p 0x174c841c420c34d24318818c2),(154,p 0x154c841c420c34d24318818c2),(154,p 0x2a421034d24318818c2)] ?_
  decide +kernel

theorem step10219 : Forces 14 118 9 [1,4,0,0,0,6,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step19366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19367⟩, step19368⟩, step19369⟩, True.intro⟩, True.intro⟩, step19370⟩, step19371⟩, True.intro⟩, step19372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4360 : Forces 14 118 8 [1,4,0,0,0,6,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step10212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10213⟩, step10214⟩, step10215⟩, True.intro⟩, True.intro⟩, step10216⟩, step10217⟩, True.intro⟩, step10218⟩, step10219⟩, True.intro⟩
  decide +kernel

end Pure14L118
