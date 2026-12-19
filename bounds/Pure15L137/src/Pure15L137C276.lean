import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7402 : Forces 15 137 11 [1,6,9,0,0,8,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7403 : Forces 15 137 11 [1,6,9,10,0,8,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x3acaea94941120e61a3148)] ?_
  decide +kernel

theorem step7404 : Forces 15 137 11 [1,6,9,0,10,8,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x1d75d5cb4a0a92730839468c41852082902),(477,p 0xeaeaa64a504473982108)] ?_
  decide +kernel

theorem step7405 : Forces 15 137 11 [1,6,9,0,0,8,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(492,p 0x1d75d5cb4a0524e29262278c41852082902),(164,p 0x1d7595cb4a0524e25262268a41842082102),(164,p 0x1d7575ca4a0524e25262268a41842082102),(1147,p 0x1d5d74c94a06922106)] ?_
  decide +kernel

theorem step16411 : Forces 15 137 12 [1,6,9,0,0,8,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step16412 : Forces 15 137 12 [1,6,9,11,0,8,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x3adae529229482641cc3462902946),(1,p 0x1d5d7294914a4111ce61a2948)] ?_
  decide +kernel

theorem step16413 : Forces 15 137 12 [1,6,9,0,11,8,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xebae96a48b520a92730939468c41852082902),(476,p 0xebae96a48b520a92730839468c41852082902),(477,p 0x3ab94a50839c2108)] ?_
  decide +kernel

theorem step16414 : Forces 15 137 12 [1,6,9,0,0,8,11,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step16415 : Forces 15 137 12 [1,6,9,0,0,8,0,4,10,11,0,0,3,2] [] Required := by
  refine priced 9998 [(69,p 0xeba72d439691cb41728e62688c41862083102),(764,p 0xeba72d42d6916b41524e62268c41852082902),(209,p 0x3ad96b51320e61a58841842082102),(347,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step16416 : Forces 15 137 12 [1,6,9,0,0,8,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 10001 [(641,p 0xe9cc59d2d4916a41524e62268c41852082902),(385,p 0xe9cc5992d4916a41324e62268a41842082102),(128,p 0xe9cc5972d4914a41320e61a58841842082102),(256,p 0xe630529420e71a2108)] ?_
  decide +kernel

theorem step16417 : Forces 15 137 12 [1,6,9,0,0,8,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7406 : Forces 15 137 11 [1,6,9,0,0,8,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16412⟩, step16413⟩, True.intro⟩, step16414⟩, True.intro⟩, True.intro⟩, step16415⟩, step16416⟩, step16417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7407 : Forces 15 137 11 [1,6,9,0,0,8,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b96941524e62268c41852082902),(834,p 0x7572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step7408 : Forces 15 137 11 [1,6,9,0,0,8,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1d398b3ab96941324e62268c41852082902),(416,p 0x1d398b36b96941324e62268a41842082102),(417,p 0x1d398b32b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step7409 : Forces 15 137 11 [1,6,9,0,0,8,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step3025 : Forces 15 137 10 [1,6,9,0,0,8,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7403⟩, step7404⟩, True.intro⟩, step7405⟩, True.intro⟩, step7406⟩, step7407⟩, step7408⟩, step7409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3026 : Forces 15 137 10 [1,6,0,9,0,8,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(93,p 0x3aebae9c941728e626414834618830c2),(92,p 0x3aebae98941528e626414834618830c2),(93,p 0x3aebac96941528e622414834618830c2),(92,p 0x3aebac96941528e622414834518828c2),(186,p 0x3aebab96941524e622414834518828c2),(648,p 0x3aeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step7410 : Forces 15 137 11 [1,6,0,0,9,8,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e610728f34518828c2),(2,p 0x3aeaeb94941320e60e728d24418820c2),(2,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step7411 : Forces 15 137 11 [1,6,10,0,9,8,0,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step7412 : Forces 15 137 11 [1,6,0,10,9,8,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(200,p 0x1d75d64b4a0a94730939449c834618830c2),(133,p 0x1d75d64b4a0a92730839439c834618830c2),(267,p 0x1d75d64b4a0a92730839439c834518828c2),(200,p 0x1d75d5cb4a0a92730839439c834518828c2),(133,p 0x1d75d5cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step7413 : Forces 15 137 11 [1,6,0,0,9,8,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(79,p 0x1d75d64b4a05a4e292612929134518828c2),(630,p 0x1d75d5cb4a0524e252612929134518828c2),(315,p 0x75d5d5292812938b24318818c2),(551,p 0x3abae99294091c318818c2),(79,p 0x2e5294)] ?_
  decide +kernel

theorem step16418 : Forces 15 137 12 [1,6,0,0,9,8,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step16419 : Forces 15 137 12 [1,6,11,0,9,8,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step16420 : Forces 15 137 12 [1,6,0,11,9,8,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xebae98a48b520a92730939441c834618830c2),(454,p 0xebae98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step16421 : Forces 15 137 12 [1,6,0,0,9,8,11,4,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step16422 : Forces 15 137 12 [1,6,0,0,9,8,0,4,10,11,0,0,3,2] [] Required := by
  refine priced 137 [(2,p 0xeba72d4396918b41528e612729134618830c2),(6,p 0xeba72d4396918b41528e612728f34618830c2),(2,p 0xeba72d42d6916b41528e612728f34618830c2),(5,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step28132 : Forces 15 137 13 [1,6,0,0,9,8,0,4,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step28133 : Forces 15 137 13 [1,6,12,0,9,8,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 10004 [(52,p 0x74e62ce9ca48e520b94730939488c41862083102),(677,p 0x74e62ce96a48b520a92730939468c41852082902),(209,p 0x74e62ce96a48b520992730839468c41852082902),(416,p 0x398c14a50839c2108)] ?_
  decide +kernel

theorem step28134 : Forces 15 137 13 [1,6,0,12,9,8,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 10005 [(297,p 0x74e62ce9ca48d520b94730939449c834618830c2),(50,p 0x74e62ce96a48b520a92730939441c834618830c2),(445,p 0x74e62ce96a48b520992730939439c834618830c2),(50,p 0x74e62ce96a48b520992730939439c834518828c2)] ?_
  decide +kernel

theorem step28135 : Forces 15 137 13 [1,6,0,0,9,8,12,4,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step28136 : Forces 15 137 13 [1,6,0,0,9,8,0,4,10,12,11,0,3,2] [] Required := by
  refine priced 10007 [(100,p 0x74e62c731439891cc41d2ce616729334618830c2),(149,p 0x74e62c731439891cc41728e612728f34618830c2),(597,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step28137 : Forces 15 137 13 [1,6,0,0,9,8,0,4,10,0,11,12,3,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step16423 : Forces 15 137 12 [1,6,0,0,9,8,0,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28133⟩, step28134⟩, True.intro⟩, True.intro⟩, step28135⟩, True.intro⟩, True.intro⟩, step28136⟩, True.intro⟩, step28137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16424 : Forces 15 137 12 [1,6,0,0,9,8,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 7 9 11 13 14 ?_
  decide +kernel

theorem step7414 : Forces 15 137 11 [1,6,0,0,9,8,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16419⟩, step16420⟩, True.intro⟩, True.intro⟩, step16421⟩, True.intro⟩, True.intro⟩, step16422⟩, step16423⟩, step16424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16425 : Forces 15 137 12 [1,6,0,0,9,8,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16426 : Forces 15 137 12 [1,6,11,0,9,8,0,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step16427 : Forces 15 137 12 [1,6,0,11,9,8,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step16428 : Forces 15 137 12 [1,6,0,0,9,8,11,4,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xeba72d45cb4a0524e292612929134518828c2),(334,p 0x75d396a2e5a50292712930f2c518828c2),(333,p 0x75d396a2e5250292712930d2c418820c2),(333,p 0x74b5ac99294091c318818c2)] ?_
  decide +kernel

theorem step16429 : Forces 15 137 12 [1,6,0,0,9,8,0,4,11,10,0,0,3,2] [] Required := by
  refine priced 137 [(2,p 0xeba72d4396918b41528e612729134618830c2),(6,p 0xeba72d4396918b41528e612728f34618830c2),(2,p 0xeba72d42d6916b41528e612728f34618830c2),(5,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step16430 : Forces 15 137 12 [1,6,0,0,9,8,0,4,0,10,11,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96941524e610728f34518828c2),(172,p 0xe9cc58e628b96941524e610728d2c418820c2)] ?_
  decide +kernel

theorem step28138 : Forces 15 137 13 [1,6,0,0,9,8,0,4,0,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28139 : Forces 15 137 13 [1,6,12,0,9,8,0,4,0,10,0,11,3,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0a92730839468c41852082902),(477,p 0x2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step28140 : Forces 15 137 13 [1,6,0,12,9,8,0,4,0,10,0,11,3,2] [] Required := by
  refine priced 10001 [(403,p 0x3a72d46cc4a0a94730939441c834618830c2),(323,p 0x1d396a2e5a5054939841ca34518828c2),(242,p 0x1d316a2a52504c839841ca2c418820c2),(80,p 0x5ad65494a041ce1c318818c2)] ?_
  decide +kernel

theorem step28141 : Forces 15 137 13 [1,6,0,0,9,8,12,4,0,10,0,11,3,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step28142 : Forces 15 137 13 [1,6,0,0,9,8,0,4,12,10,0,11,3,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step28143 : Forces 15 137 13 [1,6,0,0,9,8,0,4,0,10,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16431 : Forces 15 137 12 [1,6,0,0,9,8,0,4,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step28138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28139⟩, step28140⟩, True.intro⟩, True.intro⟩, step28141⟩, True.intro⟩, step28142⟩, True.intro⟩, step28143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7415 : Forces 15 137 11 [1,6,0,0,9,8,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16426⟩, step16427⟩, True.intro⟩, True.intro⟩, step16428⟩, True.intro⟩, step16429⟩, True.intro⟩, step16430⟩, step16431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7416 : Forces 15 137 11 [1,6,0,0,9,8,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x1d398b3ab96941524e612728d34518828c2),(2,p 0x1d398b3ab96941324e610728d2c518828c2),(1,p 0x1d398b36b96941324e610728d2c418820c2),(1,p 0x1d398b32b94941324e610728d2c418820c2)] ?_
  decide +kernel

theorem step16432 : Forces 15 137 12 [1,6,0,0,9,8,0,4,0,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16433 : Forces 15 137 12 [1,6,11,0,9,8,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step16434 : Forces 15 137 12 [1,6,0,11,9,8,0,4,0,0,0,10,3,2] [] Required := by
  refine priced 12 [(1,p 0x75d6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step16435 : Forces 15 137 12 [1,6,0,0,9,8,11,4,0,0,0,10,3,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step16436 : Forces 15 137 12 [1,6,0,0,9,8,0,4,11,0,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step28144 : Forces 15 137 13 [1,6,0,0,9,8,0,4,0,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28145 : Forces 15 137 13 [1,6,12,0,9,8,0,4,0,11,0,10,3,2] [] Required := by
  refine priced 10001 [(455,p 0x3a72d45ca4a0992730839468c41852082902),(454,p 0x3a72d454a4a0990730839468a41842082102),(455,p 0x2d6b264a504473982108),(1818,p 0xb5ac992940739c2108)] ?_
  decide +kernel

theorem step28146 : Forces 15 137 13 [1,6,0,12,9,8,0,4,0,11,0,10,3,2] [] Required := by
  refine priced 10001 [(403,p 0x3a72d46cc4a0a94730939441c834618830c2),(323,p 0x1d396a2e5a5054939841ca34518828c2),(242,p 0x1d316a2a52504c839841ca2c418820c2),(80,p 0x5ad65494a041ce1c318818c2)] ?_
  decide +kernel

theorem step28147 : Forces 15 137 13 [1,6,0,0,9,8,12,4,0,11,0,10,3,2] [] Required := by
  refine priced 10001 [(690,p 0x1d396a2e5250292712930f2c518828c2),(689,p 0xe96b515292812938d24318818c2),(345,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28148 : Forces 15 137 13 [1,6,0,0,9,8,0,4,12,11,0,10,3,2] [] Required := by
  refine priced 10007 [(270,p 0x3a72d439691cb41728e61472933c618830c2),(271,p 0x3a72d439691cb41528e612728f34618830c2),(1081,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step28149 : Forces 15 137 13 [1,6,0,0,9,8,0,4,0,11,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16437 : Forces 15 137 12 [1,6,0,0,9,8,0,4,0,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step28144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28145⟩, step28146⟩, True.intro⟩, True.intro⟩, step28147⟩, True.intro⟩, step28148⟩, True.intro⟩, step28149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16438 : Forces 15 137 12 [1,6,0,0,9,8,0,4,0,0,11,10,3,2] [] Required := by
  refine priced 9997 [(370,p 0x3ae9a941524e612729134618830c2),(1111,p 0x175494a0890730d24318818c2),(371,p 0x155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step7417 : Forces 15 137 11 [1,6,0,0,9,8,0,4,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16433⟩, step16434⟩, True.intro⟩, True.intro⟩, step16435⟩, True.intro⟩, step16436⟩, step16437⟩, step16438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3027 : Forces 15 137 10 [1,6,0,0,9,8,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7411⟩, step7412⟩, True.intro⟩, True.intro⟩, step7413⟩, True.intro⟩, step7414⟩, step7415⟩, step7416⟩, step7417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3028 : Forces 15 137 10 [1,6,0,0,0,8,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3aebab96940a49c524c44f2c518828c2),(238,p 0x3aebab96940a49c4a4c44f2c518828c2),(238,p 0x3aeaea94940949c4a4c44d24418820c2),(238,p 0x1d75754a4a04a4e3cb24418820c2),(239,p 0xeaeba64a503491c318818c2)] ?_
  decide +kernel

theorem step7418 : Forces 15 137 11 [1,6,0,0,0,8,0,4,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step16439 : Forces 15 137 12 [1,6,10,0,0,8,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step16440 : Forces 15 137 12 [1,6,10,11,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x3adae529229482641cc3462902946),(1,p 0x1d5d7294914a4111ce61a2948)] ?_
  decide +kernel

theorem step28150 : Forces 15 137 13 [1,6,10,0,11,8,0,4,9,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520a92730839478c41852082902),(2,p 0xebab96a48a520990730739468841842082102),(2,p 0x3abaa52924473982108)] ?_
  decide +kernel

theorem step28151 : Forces 15 137 13 [1,6,10,12,11,8,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xebae98a48b520a92730839439c8),(2,p 0x75d5cb52452904c839839ca),(2,p 0x1d5d529492239cc)] ?_
  decide +kernel

theorem step28152 : Forces 15 137 13 [1,6,10,0,11,8,12,4,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step28153 : Forces 15 137 13 [1,6,10,0,11,8,0,4,9,12,0,0,3,2] [] Required := by
  refine priced 10000 [(364,p 0x75d396a1cb48c5a0a94730939478c41862083102),(363,p 0x75d396a18b48b5a0a94730939478c41862083102),(364,p 0xeae5ad44473982108),(182,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step28154 : Forces 15 137 13 [1,6,10,0,11,8,0,4,9,0,12,0,3,2] [] Required := by
  refine priced 10003 [(117,p 0x74e62ce9ca48e520b94730939488c41862083102),(468,p 0x74e62ce96a48b520a92730839468c41852082902),(468,p 0x74e62cb96a48b520992730839468a41842082102),(409,p 0x398c14a50739c2108)] ?_
  decide +kernel

theorem step28155 : Forces 15 137 13 [1,6,10,0,11,8,0,4,9,0,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16441 : Forces 15 137 12 [1,6,10,0,11,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step28150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28151⟩, True.intro⟩, True.intro⟩, step28152⟩, True.intro⟩, True.intro⟩, step28153⟩, step28154⟩, step28155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16442 : Forces 15 137 12 [1,6,10,0,0,8,11,4,9,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3aeae5a9229481e68841842082102)] ?_
  decide +kernel

theorem step16443 : Forces 15 137 12 [1,6,10,0,0,8,0,4,9,11,0,0,3,2] [] Required := by
  refine priced 10002 [(178,p 0xeba72d439691cb41728e62688c41862083102),(591,p 0xeba72d42d6916b41524e62268c41852082902),(237,p 0x3ac96b51320e61a58841842082102),(59,p 0x3a5ad64473986922106),(237,p 0xe96b5911ce61a2108),(59,p 0x3a5ad620e71a2108)] ?_
  decide +kernel

theorem step16444 : Forces 15 137 12 [1,6,10,0,0,8,0,4,9,0,11,0,3,2] [] Required := by
  refine priced 9999 [(230,p 0xe9cc59d39491ca41728e62688c41862083102),(919,p 0xe9cc5972d4916a41324e61e68a41842082102),(345,p 0xe63052941ce71a2108)] ?_
  decide +kernel

theorem step16445 : Forces 15 137 12 [1,6,10,0,0,8,0,4,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7419 : Forces 15 137 11 [1,6,10,0,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16440⟩, step16441⟩, True.intro⟩, step16442⟩, True.intro⟩, True.intro⟩, step16443⟩, step16444⟩, step16445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7420 : Forces 15 137 11 [1,6,0,10,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d75d39491aa41528e626414834618830c2),(209,p 0x1d75d394916a41528e626414834618830c2),(416,p 0x1d7572d4914a41320e61e314824418820c2),(417,p 0x1d6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step16446 : Forces 15 137 12 [1,6,0,0,10,8,0,4,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step16447 : Forces 15 137 12 [1,6,11,0,10,8,0,4,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step16448 : Forces 15 137 12 [1,6,0,11,10,8,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 9998 [(278,p 0xebae9ca48e520a92730939441c834618830c2),(555,p 0xebae96a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step16449 : Forces 15 137 12 [1,6,0,0,10,8,11,4,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step16450 : Forces 15 137 12 [1,6,0,0,10,8,0,4,9,11,0,0,3,2] [] Required := by
  refine priced 137 [(2,p 0xeba72d4396918b41528e612729134618830c2),(6,p 0xeba72d4396918b41528e612728f34618830c2),(2,p 0xeba72d42d6916b41528e612728f34618830c2),(5,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step16451 : Forces 15 137 12 [1,6,0,0,10,8,0,4,9,0,11,0,3,2] [] Required := by
  refine priced 10001 [(106,p 0xe9cc59d39491ca41528e612729134618830c2),(320,p 0xe9cc59d2d4916a41324e610728d34518828c2),(744,p 0xe9cc5992d4916a41324e610728d2c418820c2),(107,p 0x7318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step16452 : Forces 15 137 12 [1,6,0,0,10,8,0,4,9,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce71218c6)] ?_
  decide +kernel

theorem step7421 : Forces 15 137 11 [1,6,0,0,10,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16447⟩, step16448⟩, True.intro⟩, True.intro⟩, step16449⟩, True.intro⟩, True.intro⟩, step16450⟩, step16451⟩, step16452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7422 : Forces 15 137 11 [1,6,0,0,0,8,10,4,9,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x75d5cb52452903cd24418820c2)] ?_
  decide +kernel

theorem step7423 : Forces 15 137 11 [1,6,0,0,0,8,0,4,9,10,0,0,3,2] [] Required := by
  refine priced 10001 [(86,p 0x1d74e5a872d239682e59cc5513c618830c2),(288,p 0x1d74e5a872d239682e51cc4d134618830c2),(172,p 0x1d74e5a872d235682a51cc4d134618830c2),(316,p 0x7572d6a2641cc34b24418820c2),(345,p 0x74b5ac41ce34924318818c2)] ?_
  decide +kernel

theorem step7424 : Forces 15 137 11 [1,6,0,0,0,8,0,4,9,0,10,0,3,2] [] Required := by
  refine priced 9998 [(256,p 0x1d398b3a729239482e51cc4d134618830c2),(257,p 0x1d398b2e5a922d482649cc3cd2c418820c2),(769,p 0x1d398b2e5a9229482641cc3cd24418820c2),(513,p 0x529418c6)] ?_
  decide +kernel

theorem step7425 : Forces 15 137 11 [1,6,0,0,0,8,0,4,9,0,0,10,3,2] [] Required := by
  refine collision 7 9 11 13 13 ?_
  decide +kernel

theorem step3029 : Forces 15 137 10 [1,6,0,0,0,8,0,4,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7419⟩, step7420⟩, step7421⟩, True.intro⟩, step7422⟩, True.intro⟩, True.intro⟩, step7423⟩, step7424⟩, step7425⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
