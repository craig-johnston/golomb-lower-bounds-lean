import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7426 : Forces 15 137 11 [1,6,0,0,0,8,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7427 : Forces 15 137 11 [1,6,10,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x1d74e5a8b96941524e62268c41852082902),(144,p 0x1d74b5a8a94941320e61a58841842082102),(145,p 0x7572d6a2a52504483986922106),(290,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step16453 : Forces 15 137 12 [1,6,0,10,0,8,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step16454 : Forces 15 137 12 [1,6,11,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step16455 : Forces 15 137 12 [1,6,0,10,11,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step16456 : Forces 15 137 12 [1,6,0,10,0,8,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(538,p 0xeba72d45cb4a0524e292622394834518828c2),(107,p 0xeba72d45cb4a0524e29262239482c418820c2),(323,p 0xeba62d454a4a04a4e25261e314824418820c2),(322,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step16457 : Forces 15 137 12 [1,6,0,10,0,8,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 42 [(2,p 0xeba72d4396918b41528e626414834618830c2),(1,p 0x75d2d6a16b49324e61a314824418820c2),(2,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step16458 : Forces 15 137 12 [1,6,0,10,0,8,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0xe9cc58e628b96941528e622394834618830c2),(278,p 0xe9cc58e628b96941528e622394834518828c2),(555,p 0xe9cc58e628b96941324e61e31482c418820c2)] ?_
  decide +kernel

theorem step28156 : Forces 15 137 13 [1,6,0,10,0,8,0,4,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28157 : Forces 15 137 13 [1,6,12,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10000 [(833,p 0x74c5a8a94941120e61a3148),(1667,p 0x64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step28158 : Forces 15 137 13 [1,6,0,10,12,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10001 [(403,p 0x3a72d46cc4a0a94730939441c834618830c2),(323,p 0x1d396a2e5a5054939841ca34518828c2),(242,p 0x1d316a2a52504c839841ca2c418820c2),(80,p 0x5ad65494a041ce1c318818c2)] ?_
  decide +kernel

theorem step28159 : Forces 15 137 13 [1,6,0,10,0,8,12,4,0,9,0,11,3,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step28160 : Forces 15 137 13 [1,6,0,10,0,8,0,4,12,9,0,11,3,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step28161 : Forces 15 137 13 [1,6,0,10,0,8,0,4,0,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step16459 : Forces 15 137 12 [1,6,0,10,0,8,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step28156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28157⟩, True.intro⟩, step28158⟩, True.intro⟩, step28159⟩, True.intro⟩, step28160⟩, True.intro⟩, step28161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7428 : Forces 15 137 11 [1,6,0,10,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16454⟩, True.intro⟩, step16455⟩, True.intro⟩, step16456⟩, True.intro⟩, step16457⟩, True.intro⟩, step16458⟩, step16459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16460 : Forces 15 137 12 [1,6,0,0,10,8,0,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16461 : Forces 15 137 12 [1,6,11,0,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step16462 : Forces 15 137 12 [1,6,0,11,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step16463 : Forces 15 137 12 [1,6,0,0,10,8,11,4,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xeba72d45cb4a0524e292612929134518828c2),(334,p 0x75d396a2e5a50292712930f2c518828c2),(333,p 0x75d396a2e5250292712930d2c418820c2),(333,p 0x74b5ac99294091c318818c2)] ?_
  decide +kernel

theorem step16464 : Forces 15 137 12 [1,6,0,0,10,8,0,4,11,9,0,0,3,2] [] Required := by
  refine priced 137 [(2,p 0xeba72d4396918b41528e612729134618830c2),(6,p 0xeba72d4396918b41528e612728f34618830c2),(2,p 0xeba72d42d6916b41528e612728f34618830c2),(5,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step16465 : Forces 15 137 12 [1,6,0,0,10,8,0,4,0,9,11,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96941524e610728f34518828c2),(172,p 0xe9cc58e628b96941524e610728d2c418820c2)] ?_
  decide +kernel

theorem step28162 : Forces 15 137 13 [1,6,0,0,10,8,0,4,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28163 : Forces 15 137 13 [1,6,12,0,10,8,0,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step28164 : Forces 15 137 13 [1,6,0,12,10,8,0,4,0,9,0,11,3,2] [] Required := by
  refine priced 10001 [(403,p 0x3a72d46cc4a0a94730939441c834618830c2),(323,p 0x1d396a2e5a5054939841ca34518828c2),(242,p 0x1d316a2a52504c839841ca2c418820c2),(80,p 0x5ad65494a041ce1c318818c2)] ?_
  decide +kernel

theorem step28165 : Forces 15 137 13 [1,6,0,0,10,8,12,4,0,9,0,11,3,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step28166 : Forces 15 137 13 [1,6,0,0,10,8,0,4,12,9,0,11,3,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step28167 : Forces 15 137 13 [1,6,0,0,10,8,0,4,0,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16466 : Forces 15 137 12 [1,6,0,0,10,8,0,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step28162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28163⟩, step28164⟩, True.intro⟩, True.intro⟩, step28165⟩, True.intro⟩, step28166⟩, True.intro⟩, step28167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7429 : Forces 15 137 11 [1,6,0,0,10,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16461⟩, step16462⟩, True.intro⟩, True.intro⟩, step16463⟩, True.intro⟩, step16464⟩, True.intro⟩, step16465⟩, step16466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7430 : Forces 15 137 11 [1,6,0,0,0,8,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(638,p 0x1d74e5a8b96940a49c524c44f34518828c2),(213,p 0x1d74e5a8b96940a49c4a4c44d2c418820c2),(213,p 0xeba5ad454a4a04a4e3cb24418820c2),(213,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step7431 : Forces 15 137 11 [1,6,0,0,0,8,0,4,10,9,0,0,3,2] [] Required := by
  refine priced 10001 [(86,p 0x1d74e5a872d239682e59cc5513c618830c2),(288,p 0x1d74e5a872d239682e51cc4d134618830c2),(172,p 0x1d74e5a872d235682a51cc4d134618830c2),(316,p 0x7572d6a2641cc34b24418820c2),(345,p 0x74b5ac41ce34924318818c2)] ?_
  decide +kernel

theorem step7432 : Forces 15 137 11 [1,6,0,0,0,8,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step16467 : Forces 15 137 12 [1,6,0,0,0,8,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16468 : Forces 15 137 12 [1,6,11,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9998 [(588,p 0x74e5a8b96941524e62268c41852082902),(588,p 0x74b5a8a94941120e61a58841842082102),(1177,p 0x2d6b264a5020e71a2108)] ?_
  decide +kernel

theorem step28168 : Forces 15 137 13 [1,6,0,11,0,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28169 : Forces 15 137 13 [1,6,12,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x74c5a8a94941120e61a3148),(1667,p 0x64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step28170 : Forces 15 137 13 [1,6,0,11,12,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step28171 : Forces 15 137 13 [1,6,0,11,0,8,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 9998 [(227,p 0x3a72d45cb4a0524e292622414834518828c2),(909,p 0x3a72d454a4a0524e25262231482c418820c2),(455,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28172 : Forces 15 137 13 [1,6,0,11,0,8,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 10001 [(513,p 0x3a72d439691cb41528e626414834618830c2),(256,p 0xe96b51320e61a314824418820c2),(513,p 0x5ad6447398314a24318818c2),(256,p 0x10738529418c6)] ?_
  decide +kernel

theorem step28173 : Forces 15 137 13 [1,6,0,11,0,8,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step16469 : Forces 15 137 12 [1,6,0,11,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step28168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28169⟩, True.intro⟩, step28170⟩, True.intro⟩, step28171⟩, True.intro⟩, step28172⟩, True.intro⟩, step28173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28174 : Forces 15 137 13 [1,6,0,0,11,8,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28175 : Forces 15 137 13 [1,6,12,0,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step28176 : Forces 15 137 13 [1,6,0,12,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step28177 : Forces 15 137 13 [1,6,0,0,11,8,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(690,p 0x1d396a2e5250292712930f2c518828c2),(689,p 0xe96b515292812938d24318818c2),(345,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28178 : Forces 15 137 13 [1,6,0,0,11,8,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 10007 [(270,p 0x3a72d439691cb41728e61472933c618830c2),(271,p 0x3a72d439691cb41528e612728f34618830c2),(1081,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step28179 : Forces 15 137 13 [1,6,0,0,11,8,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16470 : Forces 15 137 12 [1,6,0,0,11,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step28174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28175⟩, step28176⟩, True.intro⟩, True.intro⟩, step28177⟩, True.intro⟩, step28178⟩, True.intro⟩, step28179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16471 : Forces 15 137 12 [1,6,0,0,0,8,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step16472 : Forces 15 137 12 [1,6,0,0,0,8,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step16473 : Forces 15 137 12 [1,6,0,0,0,8,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7433 : Forces 15 137 11 [1,6,0,0,0,8,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step16467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16468⟩, step16469⟩, step16470⟩, True.intro⟩, step16471⟩, True.intro⟩, step16472⟩, True.intro⟩, step16473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3030 : Forces 15 137 10 [1,6,0,0,0,8,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7427⟩, step7428⟩, step7429⟩, True.intro⟩, step7430⟩, True.intro⟩, step7431⟩, True.intro⟩, step7432⟩, step7433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3031 : Forces 15 137 10 [1,6,0,0,0,8,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x3a73167572d282649cc44d34518828c2),(625,p 0x3a73166d72d282649cc44d2c418820c2),(208,p 0x3a73165d72d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step7434 : Forces 15 137 11 [1,6,0,0,0,8,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7435 : Forces 15 137 11 [1,6,10,0,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(484,p 0xebab96941324e62268c41852082902),(322,p 0xeb6b94941320e61e68a41842082102),(323,p 0xeaea94941120e61a68841842082102),(968,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7436 : Forces 15 137 11 [1,6,0,10,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(290,p 0xebae98941528e626414834618830c2),(72,p 0xebab96941528e622414834518828c2),(145,p 0xebab96941524e622414834518828c2),(145,p 0xeb2a94941320e61e314824418820c2),(580,p 0xeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step16474 : Forces 15 137 12 [1,6,0,0,10,8,0,4,0,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16475 : Forces 15 137 12 [1,6,11,0,10,8,0,4,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step16476 : Forces 15 137 12 [1,6,0,11,10,8,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 12 [(1,p 0x75d6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step16477 : Forces 15 137 12 [1,6,0,0,10,8,11,4,0,0,0,9,3,2] [] Required := by
  refine priced 16 [(1,p 0x3aeaa5250252712930d2c418820c2),(1,p 0x1d5d5292812938d24318818c2),(1,p 0xbaa992940b1c318818c2),(1,p 0x1755325281618c6),(1,p 0x5d525291218c6)] ?_
  decide +kernel

theorem step16478 : Forces 15 137 12 [1,6,0,0,10,8,0,4,11,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce71218c6)] ?_
  decide +kernel

theorem step34980 : Forces 15 137 14 [1,6,0,0,10,8,0,4,0,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step34981 : Forces 15 137 14 [1,6,13,0,10,8,0,4,0,11,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x3a72d45cb4a0a92730839468c41852082902),(1,p 0xb5ac992940839c2108)] ?_
  decide +kernel

theorem step34982 : Forces 15 137 14 [1,6,0,13,10,8,0,4,0,11,0,9,3,2] [] Required := by
  refine priced 99 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(1,p 0x3a72d464b4a0a94730939441c834618830c2),(6,p 0x3a72d45cb4a0a92730839439c834518828c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step34983 : Forces 15 137 14 [1,6,0,0,10,8,13,4,0,11,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0x1d396a2e5250292712930f2c518828c2),(527,p 0x1d396a2e5250292712930d2c418820c2),(526,p 0xb5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step34984 : Forces 15 137 14 [1,6,0,0,10,8,0,4,13,11,0,9,3,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b10738b1c318818c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step34985 : Forces 15 137 14 [1,6,0,0,10,8,0,4,0,11,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28180 : Forces 15 137 13 [1,6,0,0,10,8,0,4,0,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step34980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34981⟩, step34982⟩, True.intro⟩, True.intro⟩, step34983⟩, True.intro⟩, step34984⟩, True.intro⟩, step34985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16479 : Forces 15 137 12 [1,6,0,0,10,8,0,4,0,11,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28180
  decide +kernel

theorem step16480 : Forces 15 137 12 [1,6,0,0,10,8,0,4,0,0,11,9,3,2] [] Required := by
  refine priced 9997 [(370,p 0x3ae9a941524e612729134618830c2),(1111,p 0x175494a0890730d24318818c2),(371,p 0x155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step7437 : Forces 15 137 11 [1,6,0,0,10,8,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step16474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16475⟩, step16476⟩, True.intro⟩, True.intro⟩, step16477⟩, True.intro⟩, step16478⟩, step16479⟩, step16480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7438 : Forces 15 137 11 [1,6,0,0,0,8,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 6 8 11 14 14 ?_
  decide +kernel

theorem step7439 : Forces 15 137 11 [1,6,0,0,0,8,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 7 9 11 14 14 ?_
  decide +kernel

theorem step16481 : Forces 15 137 12 [1,6,0,0,0,8,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16482 : Forces 15 137 12 [1,6,11,0,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 9998 [(588,p 0x74e5a8b96941524e62268c41852082902),(588,p 0x74b5a8a94941120e61a58841842082102),(1177,p 0x2d6b264a5020e71a2108)] ?_
  decide +kernel

theorem step34986 : Forces 15 137 14 [1,6,0,11,0,8,0,4,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34987 : Forces 15 137 14 [1,6,13,11,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x74b5a8a94941120e61e3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step40238 : Forces 15 137 16 [1,6,0,11,13,8,0,4,0,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step40239 : Forces 15 137 16 [1,6,15,11,13,8,0,4,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step40240 : Forces 15 137 16 [1,6,0,11,13,8,15,4,0,10,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step41986 : Forces 15 137 17 [1,6,0,11,13,8,0,4,15,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step42440 : Forces 15 137 18 [1,6,16,11,13,8,0,4,15,10,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c8),(2,p 0x74b5a85ad24c839839ca),(2,p 0x2d6b2239cc)] ?_
  decide +kernel

theorem step42441 : Forces 15 137 18 [1,6,16,11,13,8,17,4,15,10,0,9,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step42442 : Forces 15 137 18 [1,6,16,11,13,8,0,4,15,10,17,9,3,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step41987 : Forces 15 137 17 [1,6,16,11,13,8,0,4,15,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step42440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41988 : Forces 15 137 17 [1,6,0,11,13,8,16,4,15,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step41989 : Forces 15 137 17 [1,6,0,11,13,8,0,4,15,10,16,9,3,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step40241 : Forces 15 137 16 [1,6,0,11,13,8,0,4,15,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step41986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40242 : Forces 15 137 16 [1,6,0,11,13,8,0,4,0,10,15,9,3,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step38306 : Forces 15 137 15 [1,6,0,11,13,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step40238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40240⟩, True.intro⟩, step40241⟩, True.intro⟩, step40242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34988 : Forces 15 137 14 [1,6,0,11,13,8,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 11 14 ?_ step38306
  decide +kernel

theorem step34989 : Forces 15 137 14 [1,6,0,11,0,8,13,4,0,10,0,9,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c418820c2),(666,p 0x1d316a2a525025271e314824418820c2),(1334,p 0x12948529418c6)] ?_
  decide +kernel

theorem step34990 : Forces 15 137 14 [1,6,0,11,0,8,0,4,13,10,0,9,3,2] [] Required := by
  refine priced 9997 [(444,p 0x3a72d439691ab41528e626414834618830c2),(667,p 0xe96b51320e61a314824418820c2),(445,p 0x10738529418c6),(222,p 0x529418c6)] ?_
  decide +kernel

theorem step34991 : Forces 15 137 14 [1,6,0,11,0,8,0,4,0,10,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28181 : Forces 15 137 13 [1,6,0,11,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step34986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34987⟩, True.intro⟩, step34988⟩, True.intro⟩, step34989⟩, True.intro⟩, step34990⟩, True.intro⟩, step34991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16483 : Forces 15 137 12 [1,6,0,11,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28181
  decide +kernel

theorem step34992 : Forces 15 137 14 [1,6,0,0,11,8,0,4,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step34993 : Forces 15 137 14 [1,6,13,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step40243 : Forces 15 137 16 [1,6,0,13,11,8,0,4,0,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step41990 : Forces 15 137 17 [1,6,15,13,11,8,0,4,0,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step41991 : Forces 15 137 17 [1,6,15,13,11,8,16,4,0,10,0,9,3,2] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step42443 : Forces 15 137 18 [1,6,15,13,11,8,0,4,16,10,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c8),(2,p 0x74b5a85ad24c839839ca),(2,p 0x2d6b2239cc)] ?_
  decide +kernel

theorem step42444 : Forces 15 137 18 [1,6,15,13,11,8,17,4,16,10,0,9,3,2] [] Required := by
  refine collision 2 6 6 10 47 ?_
  decide +kernel

theorem step42445 : Forces 15 137 18 [1,6,15,13,11,8,0,4,16,10,17,9,3,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step41992 : Forces 15 137 17 [1,6,15,13,11,8,0,4,16,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step42443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41993 : Forces 15 137 17 [1,6,15,13,11,8,0,4,0,10,16,9,3,2] [] Required := by
  refine collision 2 4 10 13 28 ?_
  decide +kernel

theorem step40244 : Forces 15 137 16 [1,6,15,13,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step41990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41991⟩, True.intro⟩, step41992⟩, True.intro⟩, step41993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40245 : Forces 15 137 16 [1,6,0,13,11,8,15,4,0,10,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step40246 : Forces 15 137 16 [1,6,0,13,11,8,0,4,15,10,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step40247 : Forces 15 137 16 [1,6,0,13,11,8,0,4,0,10,15,9,3,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step38307 : Forces 15 137 15 [1,6,0,13,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step40243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40245⟩, True.intro⟩, step40246⟩, True.intro⟩, step40247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34994 : Forces 15 137 14 [1,6,0,13,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 11 14 ?_ step38307
  decide +kernel

theorem step34995 : Forces 15 137 14 [1,6,0,0,11,8,13,4,0,10,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0x1d396a2e5250292712930f2c518828c2),(527,p 0x1d396a2e5250292712930d2c418820c2),(526,p 0xb5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step34996 : Forces 15 137 14 [1,6,0,0,11,8,0,4,13,10,0,9,3,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b10738b1c318818c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step34997 : Forces 15 137 14 [1,6,0,0,11,8,0,4,0,10,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28182 : Forces 15 137 13 [1,6,0,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step34992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34993⟩, step34994⟩, True.intro⟩, True.intro⟩, step34995⟩, True.intro⟩, step34996⟩, True.intro⟩, step34997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16484 : Forces 15 137 12 [1,6,0,0,11,8,0,4,0,10,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28182
  decide +kernel

theorem step16485 : Forces 15 137 12 [1,6,0,0,0,8,11,4,0,10,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b94940a49c4a4c44d24418820c2),(1,p 0x5ad64c94a059218c6),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step16486 : Forces 15 137 12 [1,6,0,0,0,8,0,4,11,10,0,9,3,2] [] Required := by
  refine priced 10000 [(450,p 0x74e5a872d239682a51cc4d134618830c2),(181,p 0x3a72d42d692649cc3cd24418820c2),(540,p 0x2d6b2239cc3491c318818c2),(631,p 0x2d6b1e39cc3491c318818c2),(1441,p 0x2108)] ?_
  decide +kernel

theorem step16487 : Forces 15 137 12 [1,6,0,0,0,8,0,4,0,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7440 : Forces 15 137 11 [1,6,0,0,0,8,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step16481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16482⟩, step16483⟩, step16484⟩, True.intro⟩, step16485⟩, True.intro⟩, step16486⟩, True.intro⟩, step16487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7441 : Forces 15 137 11 [1,6,0,0,0,8,0,4,0,0,10,9,3,2] [] Required := by
  refine priced 9996 [(120,p 0x75d39282a49cc4d134618830c2),(723,p 0x6d729282641cc3cd24418820c2),(603,p 0x5d525282241cc34d24318818c2),(602,p 0x5d325282239cc34b1c318818c2),(362,p 0x132528162108)] ?_
  decide +kernel

theorem step3032 : Forces 15 137 10 [1,6,0,0,0,8,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7435⟩, step7436⟩, step7437⟩, True.intro⟩, step7438⟩, True.intro⟩, step7439⟩, step7440⟩, step7441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1662 : Forces 15 137 9 [1,6,0,0,0,0,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x75d7572d2814939344f2c518828c2),(357,p 0x75d657292814939344d2c418820c2),(358,p 0x3abaa992940f2c91c318818c2)] ?_
  decide +kernel

end Pure15L137
