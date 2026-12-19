import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1923 : Forces 15 137 10 [1,3,0,0,7,0,0,5,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a990628f34518828c2),(2,p 0x75d5d729282688e628d24418820c2),(2,p 0x75755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step1924 : Forces 15 137 10 [1,3,9,0,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(541,p 0x3aebab9694154c831468a41852082902),(540,p 0x3aeb2b94941344831468a41852082902),(270,p 0x3abaaa9294113c63142108),(541,p 0x195d54c94a079a318a)] ?_
  decide +kernel

theorem step1925 : Forces 15 137 10 [1,3,0,9,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(49,p 0x3aebac9694154c9314418834618830c2),(728,p 0x3aebac9694154c8314398834518828c2),(48,p 0x3aeb2b9494154c8314398834518828c2),(97,p 0x3aeb2b9494154c831439882c518828c2),(49,p 0x3aeb2b9494134c831439882c518828c2),(48,p 0x3acaaa9494133c631431882c418820c2),(49,p 0x731825291e318c)] ?_
  decide +kernel

theorem step3749 : Forces 15 137 11 [1,3,0,0,7,9,0,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e610728f34518828c2),(2,p 0x3aeaeb94941320e60e728d24418820c2),(2,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step3750 : Forces 15 137 11 [1,3,10,0,7,9,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(164,p 0x1d75d5cb4a0a92730939478c41862083102),(738,p 0x1d75d5cb4a0a92730839468c41852082902),(82,p 0xeb2baa4a504473982108),(246,p 0xeaeaa64a504473982108),(81,p 0x3abaa992940839c2108),(82,p 0x3abaa992940739c2108),(328,p 0x195d54c94a039ce)] ?_
  decide +kernel

theorem step3751 : Forces 15 137 11 [1,3,0,10,7,9,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10004 [(136,p 0x1d75d64b4a0a94730939449c834618830c2),(91,p 0x1d75d64b4a0a92730839439c834618830c2),(637,p 0x1d75d64b4a0a92730839439c834518828c2),(91,p 0x1d75754a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step3752 : Forces 15 137 11 [1,3,0,0,7,9,10,5,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(322,p 0x1d75d74c4a05a4e292614929134618830c2),(276,p 0x1d75d5cb4a0524e252612929134618830c2),(69,p 0x3acaea92940b1c318818c2),(712,p 0x3acae992940b1c318818c2),(69,p 0x3abaa99294091c318818c2)] ?_
  decide +kernel

theorem step3753 : Forces 15 137 11 [1,3,0,0,7,9,0,5,10,0,0,0,6,2] [] Required := by
  refine priced 10003 [(351,p 0x1d75d394918a41728e612729134618830c2),(351,p 0x1d75d314916a41524e612728f34618830c2),(175,p 0x1d64a52888e73091c318818c2),(176,p 0x759294a1073891c318818c2),(175,p 0x757294a1073891c318818c2)] ?_
  decide +kernel

theorem step8544 : Forces 15 137 12 [1,3,0,0,7,9,0,5,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8545 : Forces 15 137 12 [1,3,11,0,7,9,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 9998 [(400,p 0xeba72d464b4a0a94730939478c41862083102),(533,p 0xeba72d45cb4a0a92730839468a41852082902),(134,p 0x3a5ad64c94a041ce),(133,p 0xe96b5894a439ce)] ?_
  decide +kernel

theorem step8546 : Forces 15 137 12 [1,3,0,11,7,9,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0a92730839439c834518828c2),(434,p 0xe96b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step8547 : Forces 15 137 12 [1,3,0,0,7,9,11,5,0,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step8548 : Forces 15 137 12 [1,3,0,0,7,9,0,5,11,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step8549 : Forces 15 137 12 [1,3,0,0,7,9,0,5,0,10,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step17494 : Forces 15 137 13 [1,3,0,0,7,9,0,5,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17495 : Forces 15 137 13 [1,3,12,0,7,9,0,5,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step17496 : Forces 15 137 13 [1,3,0,12,7,9,0,5,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step17497 : Forces 15 137 13 [1,3,0,0,7,9,12,5,0,10,0,11,6,2] [] Required := by
  refine collision 6 8 11 13 17 ?_
  decide +kernel

theorem step17498 : Forces 15 137 13 [1,3,0,0,7,9,0,5,12,10,0,11,6,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step17499 : Forces 15 137 13 [1,3,0,0,7,9,0,5,0,10,12,11,6,2] [] Required := by
  refine priced 10004 [(870,p 0xc96941524e610728f34518828c2),(434,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8550 : Forces 15 137 12 [1,3,0,0,7,9,0,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step17494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17495⟩, step17496⟩, True.intro⟩, True.intro⟩, step17497⟩, True.intro⟩, step17498⟩, True.intro⟩, step17499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3754 : Forces 15 137 11 [1,3,0,0,7,9,0,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8545⟩, step8546⟩, True.intro⟩, True.intro⟩, step8547⟩, True.intro⟩, step8548⟩, True.intro⟩, step8549⟩, step8550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8551 : Forces 15 137 12 [1,3,0,0,7,9,0,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8552 : Forces 15 137 12 [1,3,11,0,7,9,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 9997 [(345,p 0xe9cc59d5cb4a0a92730939468c41852082902),(689,p 0xe9cc59b5cb4a0992730839468a41852082902),(345,p 0x74c62cbaa4a504473982108)] ?_
  decide +kernel

theorem step8553 : Forces 15 137 12 [1,3,0,11,7,9,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 73 [(1,p 0xe9cc59d64b4a0a92730939441c83c618830c2),(5,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0xe9cc5975cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8554 : Forces 15 137 12 [1,3,0,0,7,9,11,5,0,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step8555 : Forces 15 137 12 [1,3,0,0,7,9,0,5,11,0,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step8556 : Forces 15 137 12 [1,3,0,0,7,9,0,5,0,11,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step8557 : Forces 15 137 12 [1,3,0,0,7,9,0,5,0,0,10,11,6,2] [] Required := by
  refine priced 10004 [(115,p 0x3ae98941728e612729134618830c2),(230,p 0x3ad98941524e612729134618830c2),(460,p 0x3ab96941324e610728d2c518828c2),(115,p 0x32b94941324e610728d24418820c2),(344,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step3755 : Forces 15 137 11 [1,3,0,0,7,9,0,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8552⟩, step8553⟩, True.intro⟩, True.intro⟩, step8554⟩, True.intro⟩, step8555⟩, step8556⟩, True.intro⟩, step8557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3756 : Forces 15 137 11 [1,3,0,0,7,9,0,5,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step1926 : Forces 15 137 10 [1,3,0,0,7,9,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3750⟩, step3751⟩, True.intro⟩, True.intro⟩, step3752⟩, True.intro⟩, step3753⟩, step3754⟩, step3755⟩, step3756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1927 : Forces 15 137 10 [1,3,0,0,7,0,9,5,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(103,p 0x3aebac96940a49c992628f2c518828c2),(359,p 0x3aebab96940a49c992628f2c518828c2),(102,p 0x3aebab94940a49c992628d2c518828c2),(359,p 0x3aebab94940a49c990628d2c518828c2),(103,p 0x3aeb2b94940949c990628d2c518828c2),(51,p 0x3acaea92940949c78c628b1c318818c2),(51,p 0x1d6555494a078c62891c318818c2),(103,p 0x1d5d55494a078c62891c318818c2),(51,p 0x1d5d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step3757 : Forces 15 137 11 [1,3,0,0,7,0,0,5,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step3758 : Forces 15 137 11 [1,3,10,0,7,0,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step3759 : Forces 15 137 11 [1,3,0,10,7,0,0,5,9,0,0,0,6,2] [] Required := by
  refine priced 50 [(4,p 0x1d75d314916a4154c8314398834518828c2),(1,p 0x1d7572d4914a4154c8314398834518828c2)] ?_
  decide +kernel

theorem step3760 : Forces 15 137 11 [1,3,0,0,7,10,0,5,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(379,p 0x1d75d394918a41728e612729134618830c2),(50,p 0x1d75d354918a41524e612729134618830c2),(101,p 0x1d75d314916a41524e612729134618830c2),(51,p 0x1d75d314916a41524e612728f34618830c2),(151,p 0x1d7592d4916a41324e610728d2c518828c2),(228,p 0x759294a1073891c318818c2),(328,p 0x757294a1073891c318818c2)] ?_
  decide +kernel

theorem step3761 : Forces 15 137 11 [1,3,0,0,7,0,10,5,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(659,p 0x1d75d314916a40a51c992628f2c518828c2),(110,p 0x1d7592d4914a40a51c990628d2c518828c2),(110,p 0x1d7592d4914a40a51c890628d2c518828c2),(110,p 0xebac96a48a520890628d2c518828c2),(110,p 0x75954a52478c628b1c318818c2),(110,p 0x75754a52478c62891c318818c2),(110,p 0x1d5ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step3762 : Forces 15 137 11 [1,3,0,0,7,0,0,5,9,10,0,0,6,2] [] Required := by
  refine priced 10002 [(164,p 0x1d74e5a872d235682ea94629134618830c2),(164,p 0x1d74e5a872d231682aa92629134618830c2),(218,p 0x1d74e5a862d22d682a990628d2c518828c2),(274,p 0x1d74c5a85ad22d682a990628d2c518828c2),(491,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step3763 : Forces 15 137 11 [1,3,0,0,7,0,0,5,9,0,10,0,6,2] [] Required := by
  refine priced 84 [(1,p 0x1d398b3a72922d482a992628f34618830c2),(3,p 0x1d398b3a62922d482a992628f34518828c2),(2,p 0x1d398b3a62922d482a992628d2c518828c2),(2,p 0x1d398b325a922d4826990628d2c518828c2),(2,p 0x3a6316294a2268c62891c318818c2)] ?_
  decide +kernel

theorem step8558 : Forces 15 137 12 [1,3,0,0,7,0,0,5,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step8559 : Forces 15 137 12 [1,3,11,0,7,0,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step8560 : Forces 15 137 12 [1,3,0,11,7,0,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step8561 : Forces 15 137 12 [1,3,0,0,7,11,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step8562 : Forces 15 137 12 [1,3,0,0,7,0,11,5,9,0,0,10,6,2] [] Required := by
  refine collision 6 8 11 13 16 ?_
  decide +kernel

theorem step8563 : Forces 15 137 12 [1,3,0,0,7,0,0,5,9,11,0,10,6,2] [] Required := by
  refine priced 10002 [(51,p 0x74e5a872d2396832b94629334618830c2),(103,p 0x74e5a872d239682ea94629334618830c2),(51,p 0x74e5a872d239682ea94629134518828c2),(410,p 0x74e5a862d22d682a990628f34518828c2),(52,p 0x74e5a862d22d682a990628f2c518828c2),(1025,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8564 : Forces 15 137 12 [1,3,0,0,7,0,0,5,9,0,11,10,6,2] [] Required := by
  refine priced 10001 [(179,p 0x3a729239482ea92629334618830c2),(357,p 0x3a62922d482a992628f34518828c2),(178,p 0x3a62922d482a990628d2c518828c2),(893,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step3764 : Forces 15 137 11 [1,3,0,0,7,0,0,5,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8559⟩, step8560⟩, True.intro⟩, step8561⟩, step8562⟩, True.intro⟩, True.intro⟩, step8563⟩, step8564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1928 : Forces 15 137 10 [1,3,0,0,7,0,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3758⟩, step3759⟩, True.intro⟩, step3760⟩, step3761⟩, True.intro⟩, True.intro⟩, step3762⟩, step3763⟩, step3764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3765 : Forces 15 137 11 [1,3,0,0,7,0,0,5,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3766 : Forces 15 137 11 [1,3,10,0,7,0,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c831468c41852082902),(1,p 0x631825291e318c)] ?_
  decide +kernel

theorem step3767 : Forces 15 137 11 [1,3,0,10,7,0,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c9694154c8314398834518828c2),(434,p 0x3a5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step8565 : Forces 15 137 12 [1,3,0,0,7,10,0,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8566 : Forces 15 137 12 [1,3,11,0,7,10,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(400,p 0xeba72d464b4a0a94730939478c41862083102),(533,p 0xeba72d45cb4a0a92730839468a41852082902),(134,p 0x3a5ad64c94a041ce),(133,p 0xe96b5894a439ce)] ?_
  decide +kernel

theorem step8567 : Forces 15 137 12 [1,3,0,11,7,10,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0a92730839439c834518828c2),(434,p 0xe96b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step8568 : Forces 15 137 12 [1,3,0,0,7,10,11,5,0,9,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xeba72d45cb4a0524e252612928f34518828c2),(1,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step8569 : Forces 15 137 12 [1,3,0,0,7,10,0,5,11,9,0,0,6,2] [] Required := by
  refine priced 9996 [(184,p 0xeba72d439691cb41728e614729134618830c2),(184,p 0xeba72d4396918b41528e614729134618830c2),(61,p 0xeba72d4316916b41528e614729134618830c2),(184,p 0xeba72d4316916b41528e612728f34618830c2),(798,p 0x7572d6a10738b1c318818c2)] ?_
  decide +kernel

theorem step8570 : Forces 15 137 12 [1,3,0,0,7,10,0,5,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step8571 : Forces 15 137 12 [1,3,0,0,7,10,0,5,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step3768 : Forces 15 137 11 [1,3,0,0,7,10,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8566⟩, step8567⟩, True.intro⟩, True.intro⟩, step8568⟩, True.intro⟩, step8569⟩, True.intro⟩, step8570⟩, step8571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3769 : Forces 15 137 11 [1,3,0,0,7,0,10,5,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(513,p 0x1d74e5a8b96940a49c992628f2c518828c2),(513,p 0x1d74e5a8b94940a49c990628d2c518828c2),(256,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step3770 : Forces 15 137 11 [1,3,0,0,7,0,0,5,10,9,0,0,6,2] [] Required := by
  refine priced 10002 [(164,p 0x1d74e5a872d235682ea94629134618830c2),(164,p 0x1d74e5a872d231682aa92629134618830c2),(218,p 0x1d74e5a862d22d682a990628d2c518828c2),(274,p 0x1d74c5a85ad22d682a990628d2c518828c2),(491,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step3771 : Forces 15 137 11 [1,3,0,0,7,0,0,5,0,9,10,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5192d282a990628f34518828c2),(434,p 0x1cc61525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8572 : Forces 15 137 12 [1,3,0,0,7,0,0,5,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8573 : Forces 15 137 12 [1,3,11,0,7,0,0,5,0,9,0,10,6,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a8b96941544831468a41852082902),(247,p 0x74c5a8a94941344831468a41852082902),(617,p 0xb5aca9294113c63142108),(494,p 0xb5ac992940f3463142108)] ?_
  decide +kernel

theorem step8574 : Forces 15 137 12 [1,3,0,11,7,0,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step8575 : Forces 15 137 12 [1,3,0,0,7,11,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step8576 : Forces 15 137 12 [1,3,0,0,7,0,11,5,0,9,0,10,6,2] [] Required := by
  refine collision 6 8 11 13 16 ?_
  decide +kernel

theorem step8577 : Forces 15 137 12 [1,3,0,0,7,0,0,5,11,9,0,10,6,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step8578 : Forces 15 137 12 [1,3,0,0,7,0,0,5,0,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3772 : Forces 15 137 11 [1,3,0,0,7,0,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step8572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8573⟩, step8574⟩, True.intro⟩, step8575⟩, step8576⟩, True.intro⟩, step8577⟩, True.intro⟩, step8578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1929 : Forces 15 137 10 [1,3,0,0,7,0,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3766⟩, step3767⟩, True.intro⟩, step3768⟩, step3769⟩, True.intro⟩, step3770⟩, True.intro⟩, step3771⟩, step3772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1930 : Forces 15 137 10 [1,3,0,0,7,0,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x3a73167572d2826992628d2c518828c2)] ?_
  decide +kernel

theorem step3773 : Forces 15 137 11 [1,3,0,0,7,0,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3774 : Forces 15 137 11 [1,3,10,0,7,0,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xeb2a94941344731458a41842082102),(1428,p 0xbaa992940f3463142108)] ?_
  decide +kernel

theorem step3775 : Forces 15 137 11 [1,3,0,10,7,0,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step3776 : Forces 15 137 11 [1,3,0,0,7,10,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step3777 : Forces 15 137 11 [1,3,0,0,7,0,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 6 8 11 13 15 ?_
  decide +kernel

theorem step3778 : Forces 15 137 11 [1,3,0,0,7,0,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step8579 : Forces 15 137 12 [1,3,0,0,7,0,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8580 : Forces 15 137 12 [1,3,11,0,7,0,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8581 : Forces 15 137 12 [1,3,0,11,7,0,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 10001 [(233,p 0x74e5a8d989415549314418834618830c2),(232,p 0x74e5a8c9694154c8314398834518828c2),(465,p 0x74e5a8b9494154c831431882c518828c2),(233,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step17500 : Forces 15 137 13 [1,3,0,0,7,11,0,5,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17501 : Forces 15 137 13 [1,3,12,0,7,11,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17502 : Forces 15 137 13 [1,3,0,12,7,11,0,5,0,10,0,9,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17503 : Forces 15 137 13 [1,3,0,0,7,11,12,5,0,10,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step17504 : Forces 15 137 13 [1,3,0,0,7,11,0,5,12,10,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step17505 : Forces 15 137 13 [1,3,0,0,7,11,0,5,0,10,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8582 : Forces 15 137 12 [1,3,0,0,7,11,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step17500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17501⟩, step17502⟩, True.intro⟩, True.intro⟩, step17503⟩, True.intro⟩, step17504⟩, True.intro⟩, step17505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8583 : Forces 15 137 12 [1,3,0,0,7,0,11,5,0,10,0,9,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8b96940a49c990628f2c518828c2),(477,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step8584 : Forces 15 137 12 [1,3,0,0,7,0,0,5,11,10,0,9,6,2] [] Required := by
  refine priced 9999 [(238,p 0x74e5a872d239682ea94629334618830c2),(79,p 0x74e5a872d239682ea92629134618830c2),(318,p 0x74e5a862d22d682a990628d2c518828c2),(1111,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8585 : Forces 15 137 12 [1,3,0,0,7,0,0,5,0,10,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3779 : Forces 15 137 11 [1,3,0,0,7,0,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step8579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8580⟩, step8581⟩, True.intro⟩, step8582⟩, step8583⟩, True.intro⟩, step8584⟩, True.intro⟩, step8585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3780 : Forces 15 137 11 [1,3,0,0,7,0,0,5,0,0,10,9,6,2] [] Required := by
  refine priced 5001 [(513,p 0x7572d2826990628d2c518828c2),(128,p 0x5d5252826890628d1c318818c2)] ?_
  decide +kernel

theorem step1931 : Forces 15 137 10 [1,3,0,0,7,0,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step3773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3774⟩, step3775⟩, True.intro⟩, step3776⟩, step3777⟩, True.intro⟩, step3778⟩, step3779⟩, step3780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1284 : Forces 15 137 9 [1,3,0,0,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step1923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1924⟩, step1925⟩, True.intro⟩, step1926⟩, step1927⟩, True.intro⟩, step1928⟩, step1929⟩, step1930⟩, step1931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step763 : Forces 15 137 8 [1,3,0,0,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1284
  decide +kernel

theorem step1932 : Forces 15 137 10 [1,3,0,0,0,7,0,5,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3781 : Forces 15 137 11 [1,3,9,0,0,7,0,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3782 : Forces 15 137 11 [1,3,9,10,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(74,p 0x1d75d74e4a0b94731320a40c51862883142),(13,p 0x1d75d64b4a0a94731320a40c51862883142),(123,p 0x1d75d64b4a0a9273111ca40c51852882942),(493,p 0x1d75d5cb4a0a92731118a40c51852882942),(35,p 0x75d75529282649cc4462902946),(71,p 0x75d5d529282649cc4462902946),(36,p 0x3aeaea94941324e6223148),(141,p 0x3aeaea94941320e61a3148),(100,p 0x3adaea94941320e61a2948),(197,p 0x3acaaa94941120e61a2948)] ?_
  decide +kernel

theorem step3783 : Forces 15 137 11 [1,3,9,0,10,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(164,p 0x1d75d5cb4a0a92730939478c41862083102),(738,p 0x1d75d5cb4a0a92730839468c41852082902),(82,p 0xeb2baa4a504473982108),(246,p 0xeaeaa64a504473982108),(81,p 0x3abaa992940839c2108),(82,p 0x3abaa992940739c2108),(328,p 0x195d54c94a039ce)] ?_
  decide +kernel

theorem step3784 : Forces 15 137 11 [1,3,9,0,0,7,10,5,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x195d52529162108)] ?_
  decide +kernel

theorem step3785 : Forces 15 137 11 [1,3,9,0,0,7,0,5,10,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xcae52941ce7162108)] ?_
  decide +kernel

theorem step3786 : Forces 15 137 11 [1,3,9,0,0,7,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x1d74e5a8b96941524e62268c41852082902),(270,p 0x1d64b5a8a94941120e61a58841842082102),(541,p 0x1d5cb5a8a9294111ce61a2108)] ?_
  decide +kernel

theorem step8586 : Forces 15 137 12 [1,3,9,0,0,7,0,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step8587 : Forces 15 137 12 [1,3,9,11,0,7,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 10000 [(370,p 0xe9cc59d5cb4a0a9273111ca40c51862883142),(371,p 0x3a73165d729282641cc3462902946),(1111,p 0x1d318b2ea94941120e61a2948)] ?_
  decide +kernel

theorem step8588 : Forces 15 137 12 [1,3,9,0,11,7,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0xe9cc59b5cb4a0992730839468a41852082902),(556,p 0x63185494a441ce),(555,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step8589 : Forces 15 137 12 [1,3,9,0,0,7,11,5,0,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x18c6152529162108)] ?_
  decide +kernel

theorem step8590 : Forces 15 137 12 [1,3,9,0,0,7,0,5,11,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step8591 : Forces 15 137 12 [1,3,9,0,0,7,0,5,0,11,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e62268a41852082902)] ?_
  decide +kernel

theorem step8592 : Forces 15 137 12 [1,3,9,0,0,7,0,5,0,0,10,11,6,2] [] Required := by
  refine priced 10004 [(423,p 0x3ab96941324e62268c41862083102),(211,p 0x32b94941120e61e68841842082102),(281,p 0x32b94941120e61a58841842082102),(212,p 0x32a92941120e61a58841842082102),(1197,p 0x2e99294111ce61a2108)] ?_
  decide +kernel

theorem step3787 : Forces 15 137 11 [1,3,9,0,0,7,0,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8587⟩, step8588⟩, True.intro⟩, step8589⟩, True.intro⟩, step8590⟩, step8591⟩, True.intro⟩, step8592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3788 : Forces 15 137 11 [1,3,9,0,0,7,0,5,0,0,0,10,6,2] [] Required := by
  refine priced 10003 [(385,p 0xebac96941324e62268c41862083102),(384,p 0xeb2a94941120e61e68841842082102),(385,p 0xeb2a94941120e61a58841842082102),(1154,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step1933 : Forces 15 137 10 [1,3,9,0,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3782⟩, step3783⟩, True.intro⟩, step3784⟩, True.intro⟩, step3785⟩, step3786⟩, step3787⟩, step3788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1934 : Forces 15 137 10 [1,3,0,9,0,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(122,p 0x3aebae98941528e626414834618830c2),(366,p 0x3aebac96941528e622414834618830c2),(284,p 0x3aeb2b94941324e61e314824418820c2),(122,p 0x3aeb2b94941320e61a314824418820c2),(285,p 0x3aeaea94941320e61a314824418820c2),(203,p 0xc6305294)] ?_
  decide +kernel

theorem step3789 : Forces 15 137 11 [1,3,0,0,9,7,0,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e610728f34518828c2),(2,p 0x3aeaeb94941320e60e728d24418820c2),(2,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step3790 : Forces 15 137 11 [1,3,10,0,9,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(164,p 0x1d75d5cb4a0a92730939478c41862083102),(738,p 0x1d75d5cb4a0a92730839468c41852082902),(82,p 0xeb2baa4a504473982108),(246,p 0xeaeaa64a504473982108),(81,p 0x3abaa992940839c2108),(82,p 0x3abaa992940739c2108),(328,p 0x195d54c94a039ce)] ?_
  decide +kernel

theorem step3791 : Forces 15 137 11 [1,3,0,10,9,7,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10004 [(136,p 0x1d75d64b4a0a94730939449c834618830c2),(91,p 0x1d75d64b4a0a92730839439c834618830c2),(637,p 0x1d75d64b4a0a92730839439c834518828c2),(91,p 0x1d75754a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step3792 : Forces 15 137 11 [1,3,0,0,9,7,10,5,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(322,p 0x1d75d74c4a05a4e292614929134618830c2),(276,p 0x1d75d5cb4a0524e252612929134618830c2),(69,p 0x3acaea92940b1c318818c2),(712,p 0x3acae992940b1c318818c2),(69,p 0x3abaa99294091c318818c2)] ?_
  decide +kernel

theorem step3793 : Forces 15 137 11 [1,3,0,0,9,7,0,5,10,0,0,0,6,2] [] Required := by
  refine priced 10003 [(351,p 0x1d75d394918a41728e612729134618830c2),(351,p 0x1d75d314916a41524e612728f34618830c2),(175,p 0x1d64a52888e73091c318818c2),(176,p 0x759294a1073891c318818c2),(175,p 0x757294a1073891c318818c2)] ?_
  decide +kernel

theorem step8593 : Forces 15 137 12 [1,3,0,0,9,7,0,5,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8594 : Forces 15 137 12 [1,3,11,0,9,7,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 10002 [(370,p 0xeba72d464b4a0a94730939478c41862083102),(371,p 0xeba72d45cb4a0a92730839468c41862083102),(740,p 0x7592d6a2a4a504473982108)] ?_
  decide +kernel

theorem step8595 : Forces 15 137 12 [1,3,0,11,9,7,0,5,0,10,0,0,6,2] [] Required := by
  refine priced 10005 [(149,p 0xeba72d46cc4a0b94730a39449c83c618830c2),(299,p 0xeba72d464b4a0a92730839439c834618830c2),(149,p 0xeba72d464b4a0a92730839439c834518828c2),(299,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8596 : Forces 15 137 12 [1,3,0,0,9,7,11,5,0,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step8597 : Forces 15 137 12 [1,3,0,0,9,7,0,5,11,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step8598 : Forces 15 137 12 [1,3,0,0,9,7,0,5,0,10,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step17506 : Forces 15 137 13 [1,3,0,0,9,7,0,5,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17507 : Forces 15 137 13 [1,3,12,0,9,7,0,5,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step17508 : Forces 15 137 13 [1,3,0,12,9,7,0,5,0,10,0,11,6,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17509 : Forces 15 137 13 [1,3,0,0,9,7,12,5,0,10,0,11,6,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step17510 : Forces 15 137 13 [1,3,0,0,9,7,0,5,12,10,0,11,6,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step17511 : Forces 15 137 13 [1,3,0,0,9,7,0,5,0,10,12,11,6,2] [] Required := by
  refine priced 7 [(1,p 0xb96941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step8599 : Forces 15 137 12 [1,3,0,0,9,7,0,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step17506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17507⟩, step17508⟩, True.intro⟩, True.intro⟩, step17509⟩, True.intro⟩, step17510⟩, True.intro⟩, step17511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3794 : Forces 15 137 11 [1,3,0,0,9,7,0,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8594⟩, step8595⟩, True.intro⟩, True.intro⟩, step8596⟩, True.intro⟩, step8597⟩, True.intro⟩, step8598⟩, step8599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8600 : Forces 15 137 12 [1,3,0,0,9,7,0,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8601 : Forces 15 137 12 [1,3,11,0,9,7,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 10004 [(435,p 0xe9cc59d64b4a0a92730939468c41862083102),(435,p 0xe9cc59d5cb4a0a92730939468c41852082902),(434,p 0x74c62cba64a504473982108)] ?_
  decide +kernel

theorem step8602 : Forces 15 137 12 [1,3,0,11,9,7,0,5,0,0,10,0,6,2] [] Required := by
  refine priced 73 [(1,p 0xe9cc59d64b4a0a92730939441c83c618830c2),(5,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0xe9cc5975cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8603 : Forces 15 137 12 [1,3,0,0,9,7,11,5,0,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step8604 : Forces 15 137 12 [1,3,0,0,9,7,0,5,11,0,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step8605 : Forces 15 137 12 [1,3,0,0,9,7,0,5,0,11,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc58e628b96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step8606 : Forces 15 137 12 [1,3,0,0,9,7,0,5,0,0,10,11,6,2] [] Required := by
  refine priced 10004 [(115,p 0x3ae98941728e612729134618830c2),(230,p 0x3ad98941524e612729134618830c2),(460,p 0x3ab96941324e610728d2c518828c2),(115,p 0x32b94941324e610728d24418820c2),(344,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step3795 : Forces 15 137 11 [1,3,0,0,9,7,0,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8601⟩, step8602⟩, True.intro⟩, True.intro⟩, step8603⟩, True.intro⟩, step8604⟩, step8605⟩, True.intro⟩, step8606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3796 : Forces 15 137 11 [1,3,0,0,9,7,0,5,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step1935 : Forces 15 137 10 [1,3,0,0,9,7,0,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3790⟩, step3791⟩, True.intro⟩, True.intro⟩, step3792⟩, True.intro⟩, step3793⟩, step3794⟩, step3795⟩, step3796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1936 : Forces 15 137 10 [1,3,0,0,0,7,9,5,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x3aebab96940a49c4a4c44f2c518828c2),(357,p 0x3aeb2b94940a49c4a4c44d2c418820c2),(358,p 0xeaeaa64a502c91c318818c2)] ?_
  decide +kernel

end Pure15L137
