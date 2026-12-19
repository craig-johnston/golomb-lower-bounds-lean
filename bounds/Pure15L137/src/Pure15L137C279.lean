import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7474 : Forces 15 137 11 [1,6,0,0,0,9,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7475 : Forces 15 137 11 [1,6,10,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x1d74e5a8b96941524e62268c41852082902),(144,p 0x1d74b5a8a94941320e61a58841842082102),(145,p 0x7572d6a2a52504483986922106),(290,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step16537 : Forces 15 137 12 [1,6,0,10,0,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step16538 : Forces 15 137 12 [1,6,11,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step16539 : Forces 15 137 12 [1,6,0,10,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step16540 : Forces 15 137 12 [1,6,0,10,0,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(538,p 0xeba72d45cb4a0524e292622394834518828c2),(107,p 0xeba72d45cb4a0524e29262239482c418820c2),(323,p 0xeba62d454a4a04a4e25261e314824418820c2),(322,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step16541 : Forces 15 137 12 [1,6,0,10,0,9,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 42 [(2,p 0xeba72d4396918b41528e626414834618830c2),(1,p 0x75d2d6a16b49324e61a314824418820c2),(2,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step16542 : Forces 15 137 12 [1,6,0,10,0,9,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0xe9cc58e628b96941528e622394834618830c2),(278,p 0xe9cc58e628b96941528e622394834518828c2),(555,p 0xe9cc58e628b96941324e61e31482c418820c2)] ?_
  decide +kernel

theorem step28207 : Forces 15 137 13 [1,6,0,10,0,9,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28208 : Forces 15 137 13 [1,6,12,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10000 [(833,p 0x74c5a8a94941120e61a3148),(1667,p 0x64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step28209 : Forces 15 137 13 [1,6,0,10,12,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d45cb4a0a92730839439c834518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step28210 : Forces 15 137 13 [1,6,0,10,0,9,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step28211 : Forces 15 137 13 [1,6,0,10,0,9,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step28212 : Forces 15 137 13 [1,6,0,10,0,9,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step16543 : Forces 15 137 12 [1,6,0,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step28207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28208⟩, True.intro⟩, step28209⟩, True.intro⟩, step28210⟩, True.intro⟩, step28211⟩, True.intro⟩, step28212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7476 : Forces 15 137 11 [1,6,0,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16538⟩, True.intro⟩, step16539⟩, True.intro⟩, step16540⟩, True.intro⟩, step16541⟩, True.intro⟩, step16542⟩, step16543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16544 : Forces 15 137 12 [1,6,0,0,10,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16545 : Forces 15 137 12 [1,6,11,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0xeba72d45cb4a0a92730839468c41852082902),(477,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step16546 : Forces 15 137 12 [1,6,0,11,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step16547 : Forces 15 137 12 [1,6,0,0,10,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xeba72d45cb4a0524e292612929134518828c2),(334,p 0x75d396a2e5a50292712930f2c518828c2),(333,p 0x75d396a2e5250292712930d2c418820c2),(333,p 0x74b5ac99294091c318818c2)] ?_
  decide +kernel

theorem step16548 : Forces 15 137 12 [1,6,0,0,10,9,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step16549 : Forces 15 137 12 [1,6,0,0,10,9,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step28213 : Forces 15 137 13 [1,6,0,0,10,9,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28214 : Forces 15 137 13 [1,6,12,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step28215 : Forces 15 137 13 [1,6,0,12,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d45cb4a0a92730839439c834518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step28216 : Forces 15 137 13 [1,6,0,0,10,9,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step28217 : Forces 15 137 13 [1,6,0,0,10,9,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step28218 : Forces 15 137 13 [1,6,0,0,10,9,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16550 : Forces 15 137 12 [1,6,0,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step28213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28214⟩, step28215⟩, True.intro⟩, True.intro⟩, step28216⟩, True.intro⟩, step28217⟩, True.intro⟩, step28218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7477 : Forces 15 137 11 [1,6,0,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16545⟩, step16546⟩, True.intro⟩, True.intro⟩, step16547⟩, True.intro⟩, step16548⟩, True.intro⟩, step16549⟩, step16550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7478 : Forces 15 137 11 [1,6,0,0,0,9,10,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(638,p 0x1d74e5a8b96940a49c524c44f34518828c2),(213,p 0x1d74e5a8b96940a49c4a4c44d2c418820c2),(213,p 0xeba5ad454a4a04a4e3cb24418820c2),(213,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step7479 : Forces 15 137 11 [1,6,0,0,0,9,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 10001 [(86,p 0x1d74e5a872d239682e59cc5513c618830c2),(288,p 0x1d74e5a872d239682e51cc4d134618830c2),(172,p 0x1d74e5a872d235682a51cc4d134618830c2),(316,p 0x7572d6a2641cc34b24418820c2),(345,p 0x74b5ac41ce34924318818c2)] ?_
  decide +kernel

theorem step7480 : Forces 15 137 11 [1,6,0,0,0,9,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step16551 : Forces 15 137 12 [1,6,0,0,0,9,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16552 : Forces 15 137 12 [1,6,11,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9998 [(588,p 0x74e5a8b96941524e62268c41852082902),(588,p 0x74b5a8a94941120e61a58841842082102),(1177,p 0x2d6b264a5020e71a2108)] ?_
  decide +kernel

theorem step28219 : Forces 15 137 13 [1,6,0,11,0,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28220 : Forces 15 137 13 [1,6,12,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x74c5a8a94941120e61a3148),(1667,p 0x64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step28221 : Forces 15 137 13 [1,6,0,11,12,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step28222 : Forces 15 137 13 [1,6,0,11,0,9,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 9998 [(227,p 0x3a72d45cb4a0524e292622414834518828c2),(909,p 0x3a72d454a4a0524e25262231482c418820c2),(455,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28223 : Forces 15 137 13 [1,6,0,11,0,9,0,4,12,8,0,10,3,2] [] Required := by
  refine priced 10001 [(484,p 0x3a72d439691cb41728e626414834618830c2),(322,p 0xd96b51320e61a294824418820c2),(484,p 0x5ad620e71a294824318818c2),(323,p 0x10738529418c6)] ?_
  decide +kernel

theorem step28224 : Forces 15 137 13 [1,6,0,11,0,9,0,4,0,8,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step16553 : Forces 15 137 12 [1,6,0,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step28219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28220⟩, True.intro⟩, step28221⟩, True.intro⟩, step28222⟩, True.intro⟩, step28223⟩, True.intro⟩, step28224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28225 : Forces 15 137 13 [1,6,0,0,11,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28226 : Forces 15 137 13 [1,6,12,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0a92730839468c41852082902),(477,p 0x2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step28227 : Forces 15 137 13 [1,6,0,12,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step28228 : Forces 15 137 13 [1,6,0,0,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 9998 [(259,p 0x3a72d45cb4a0524e292612929134518828c2),(172,p 0x1d396a2e5a50292712930d2c518828c2),(431,p 0x1d396a2e5250292712930d2c518828c2),(172,p 0x1d396a2e5250292712930d2c418820c2),(259,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28229 : Forces 15 137 13 [1,6,0,0,11,9,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step28230 : Forces 15 137 13 [1,6,0,0,11,9,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step16554 : Forces 15 137 12 [1,6,0,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step28225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28226⟩, step28227⟩, True.intro⟩, True.intro⟩, step28228⟩, True.intro⟩, step28229⟩, True.intro⟩, step28230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16555 : Forces 15 137 12 [1,6,0,0,0,9,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step16556 : Forces 15 137 12 [1,6,0,0,0,9,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step16557 : Forces 15 137 12 [1,6,0,0,0,9,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7481 : Forces 15 137 11 [1,6,0,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step16551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16552⟩, step16553⟩, step16554⟩, True.intro⟩, step16555⟩, True.intro⟩, step16556⟩, True.intro⟩, step16557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3046 : Forces 15 137 10 [1,6,0,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7475⟩, step7476⟩, step7477⟩, True.intro⟩, step7478⟩, True.intro⟩, step7479⟩, True.intro⟩, step7480⟩, step7481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3047 : Forces 15 137 10 [1,6,0,0,0,0,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3ae9cb5172d2814939544f2c518828c2),(476,p 0x3ae9cb5172d2814939344f2c518828c2),(238,p 0x74b5aca92940f2c91c318818c2),(239,p 0x1d2d6b12948f2c91c318818c2)] ?_
  decide +kernel

theorem step3048 : Forces 15 137 10 [1,6,0,0,0,0,0,4,9,8,0,0,3,2] [] Required := by
  refine priced 10000 [(42,p 0x3ae9cb50e5a472d05d54d134618830c2),(464,p 0x3ae9cb50e5a462d05d54d134618830c2),(85,p 0x3ae9cb50c5a45ad055344d2c518828c2),(337,p 0xeb25ad44cf34b24418820c2),(85,p 0x3a5ad644f34b1c318818c2),(84,p 0x3a5ad644f3491c318818c2),(84,p 0x3a5ad644d2c91c318818c2),(127,p 0x3a5ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step3049 : Forces 15 137 10 [1,6,0,0,0,0,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a5055344d2c518828c2)] ?_
  decide +kernel

theorem step7482 : Forces 15 137 11 [1,6,0,0,0,0,0,4,0,8,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step7483 : Forces 15 137 11 [1,6,10,0,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xe9ab51529282689e68a41842082102),(1667,p 0x16b5932528226962108),(555,p 0x5ad64c94a06962108)] ?_
  decide +kernel

theorem step16558 : Forces 15 137 12 [1,6,0,10,0,0,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step16559 : Forces 15 137 12 [1,6,11,10,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 11 [(2,p 0xe96b51529282289a2948),(1,p 0x5ad65494a089e314a)] ?_
  decide +kernel

theorem step16560 : Forces 15 137 12 [1,6,0,10,11,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 9998 [(476,p 0x74e5a8c9694154c8314398834518828c2),(476,p 0x74e5a8b9694154c8314398834518828c2),(477,p 0x264a503c631818c6)] ?_
  decide +kernel

theorem step34998 : Forces 15 137 14 [1,6,0,10,0,11,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34999 : Forces 15 137 14 [1,6,13,10,0,11,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x74b5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step40248 : Forces 15 137 16 [1,6,0,10,13,11,0,4,0,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step40249 : Forces 15 137 16 [1,6,15,10,13,11,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xe98b51529282641cc),(1666,p 0x94a439ce)] ?_
  decide +kernel

theorem step40250 : Forces 15 137 16 [1,6,0,10,13,11,15,4,0,8,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step40251 : Forces 15 137 16 [1,6,0,10,13,11,0,4,15,8,0,9,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step40252 : Forces 15 137 16 [1,6,0,10,13,11,0,4,0,8,15,9,3,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step38308 : Forces 15 137 15 [1,6,0,10,13,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step40248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40250⟩, True.intro⟩, step40251⟩, True.intro⟩, step40252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35000 : Forces 15 137 14 [1,6,0,10,13,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 11 14 ?_ step38308
  decide +kernel

theorem step35001 : Forces 15 137 14 [1,6,0,10,0,11,13,4,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c418820c2),(666,p 0x1d316a2a525025271e314824418820c2),(1334,p 0x12948529418c6)] ?_
  decide +kernel

theorem step35002 : Forces 15 137 14 [1,6,0,10,0,11,0,4,13,8,0,9,3,2] [] Required := by
  refine priced 9997 [(444,p 0x3a72d439691ab41528e626414834618830c2),(667,p 0xe96b51320e61a314824418820c2),(445,p 0x10738529418c6),(222,p 0x529418c6)] ?_
  decide +kernel

theorem step35003 : Forces 15 137 14 [1,6,0,10,0,11,0,4,0,8,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28231 : Forces 15 137 13 [1,6,0,10,0,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step34998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34999⟩, True.intro⟩, step35000⟩, True.intro⟩, step35001⟩, True.intro⟩, step35002⟩, True.intro⟩, step35003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16561 : Forces 15 137 12 [1,6,0,10,0,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28231
  decide +kernel

theorem step16562 : Forces 15 137 12 [1,6,0,10,0,0,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8b96940a49c9a231482c518828c2),(527,p 0x74e5a8b94940a49c9a231482c418820c2),(1052,p 0x4a5234529418c6),(527,p 0x34529418c6)] ?_
  decide +kernel

theorem step16563 : Forces 15 137 12 [1,6,0,10,0,0,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x74e5a872d239682eaa6414834518828c2),(357,p 0x74e5a85ad22d682a99e31482c518828c2),(178,p 0x74e5a85ad22d682a99e314824418820c2),(1607,p 0x16b59134529418c6),(2322,p 0x34529418c6)] ?_
  decide +kernel

theorem step16564 : Forces 15 137 12 [1,6,0,10,0,0,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step7484 : Forces 15 137 11 [1,6,0,10,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step16558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16559⟩, True.intro⟩, step16560⟩, step16561⟩, step16562⟩, True.intro⟩, step16563⟩, True.intro⟩, step16564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16565 : Forces 15 137 12 [1,6,0,0,10,0,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step16566 : Forces 15 137 12 [1,6,11,0,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(893,p 0x74e5a8b94941544831468a41852082902),(178,p 0x74b5a8a9294113c63142908),(179,p 0xb5aca9294113c63142908),(357,p 0xb5aca9294113463142908),(536,p 0xb5aca9294113463142108)] ?_
  decide +kernel

theorem step16567 : Forces 15 137 12 [1,6,0,11,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 9998 [(476,p 0x74e5a8c9694154c8314398834518828c2),(476,p 0x74e5a8b9694154c8314398834518828c2),(477,p 0x264a503c631818c6)] ?_
  decide +kernel

theorem step35004 : Forces 15 137 14 [1,6,0,0,10,11,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step35005 : Forces 15 137 14 [1,6,13,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x3a72d45cb4a0a92730839468c41852082902),(1,p 0xb5ac992940839c2108)] ?_
  decide +kernel

theorem step35006 : Forces 15 137 14 [1,6,0,13,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(152,p 0x3a72d474e4a0a94730939441c834618830c2),(757,p 0x3a72d45cb4a0a92730839439c834518828c2),(455,p 0x12948739c18c6),(151,p 0x94a418c6)] ?_
  decide +kernel

theorem step35007 : Forces 15 137 14 [1,6,0,0,10,11,13,4,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0x1d396a2e5250292712930f2c518828c2),(527,p 0x1d396a2e5250292712930d2c418820c2),(526,p 0xb5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step35008 : Forces 15 137 14 [1,6,0,0,10,11,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step35009 : Forces 15 137 14 [1,6,0,0,10,11,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step28232 : Forces 15 137 13 [1,6,0,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step35004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35005⟩, step35006⟩, True.intro⟩, True.intro⟩, step35007⟩, True.intro⟩, step35008⟩, True.intro⟩, step35009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16568 : Forces 15 137 12 [1,6,0,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28232
  decide +kernel

theorem step16569 : Forces 15 137 12 [1,6,0,0,10,0,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac4a5218c61218c6)] ?_
  decide +kernel

theorem step16570 : Forces 15 137 12 [1,6,0,0,10,0,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 10004 [(68,p 0x74e5a872d239682ea94629134618830c2),(67,p 0x74e5a86ad22d682a990628f34518828c2),(608,p 0x74e5a862d22d682a990628f34518828c2),(68,p 0x74e5a862d22d682a990628d2c518828c2),(405,p 0x2d6b2278c628b1c318818c2),(203,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step16571 : Forces 15 137 12 [1,6,0,0,10,0,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step7485 : Forces 15 137 11 [1,6,0,0,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step16565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16566⟩, step16567⟩, True.intro⟩, step16568⟩, step16569⟩, True.intro⟩, step16570⟩, True.intro⟩, step16571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16572 : Forces 15 137 12 [1,6,0,0,0,10,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16573 : Forces 15 137 12 [1,6,11,0,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 9998 [(588,p 0x74e5a8b96941524e62268c41852082902),(588,p 0x74b5a8a94941120e61a58841842082102),(1177,p 0x2d6b264a5020e71a2108)] ?_
  decide +kernel

theorem step35010 : Forces 15 137 14 [1,6,0,11,0,10,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35011 : Forces 15 137 14 [1,6,13,11,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x74b5a8a94941320e61a3148)] ?_
  decide +kernel

theorem step40253 : Forces 15 137 16 [1,6,0,11,13,10,0,4,0,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step41994 : Forces 15 137 17 [1,6,15,11,13,10,0,4,0,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step41995 : Forces 15 137 17 [1,6,15,11,13,10,16,4,0,8,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step41996 : Forces 15 137 17 [1,6,15,11,13,10,0,4,16,8,0,9,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step41997 : Forces 15 137 17 [1,6,15,11,13,10,0,4,0,8,16,9,3,2] [] Required := by
  refine collision 0 4 9 12 33 ?_
  decide +kernel

theorem step40254 : Forces 15 137 16 [1,6,15,11,13,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step41994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41995⟩, True.intro⟩, step41996⟩, True.intro⟩, step41997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41998 : Forces 15 137 17 [1,6,0,11,13,10,15,4,0,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step41999 : Forces 15 137 17 [1,6,16,11,13,10,15,4,0,8,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 23 ?_
  decide +kernel

theorem step42000 : Forces 15 137 17 [1,6,0,11,13,10,15,4,16,8,0,9,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step42001 : Forces 15 137 17 [1,6,0,11,13,10,15,4,0,8,16,9,3,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step40255 : Forces 15 137 16 [1,6,0,11,13,10,15,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step41998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42000⟩, True.intro⟩, step42001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40256 : Forces 15 137 16 [1,6,0,11,13,10,0,4,15,8,0,9,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step40257 : Forces 15 137 16 [1,6,0,11,13,10,0,4,0,8,15,9,3,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step38309 : Forces 15 137 15 [1,6,0,11,13,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step40253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40255⟩, True.intro⟩, step40256⟩, True.intro⟩, step40257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35012 : Forces 15 137 14 [1,6,0,11,13,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 11 14 ?_ step38309
  decide +kernel

theorem step35013 : Forces 15 137 14 [1,6,0,11,0,10,13,4,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c418820c2),(666,p 0x1d316a2a525025271e314824418820c2),(1334,p 0x12948529418c6)] ?_
  decide +kernel

theorem step35014 : Forces 15 137 14 [1,6,0,11,0,10,0,4,13,8,0,9,3,2] [] Required := by
  refine priced 10005 [(208,p 0x3a72d439691cb41728e626414834618830c2),(209,p 0x3a72d439691cb41528e626414834618830c2),(625,p 0xe96b51320e61a314824418820c2),(1250,p 0xe738529418c6)] ?_
  decide +kernel

theorem step35015 : Forces 15 137 14 [1,6,0,11,0,10,0,4,0,8,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28233 : Forces 15 137 13 [1,6,0,11,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step35010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35011⟩, True.intro⟩, step35012⟩, True.intro⟩, step35013⟩, True.intro⟩, step35014⟩, True.intro⟩, step35015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16574 : Forces 15 137 12 [1,6,0,11,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28233
  decide +kernel

theorem step35016 : Forces 15 137 14 [1,6,0,0,11,10,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step35017 : Forces 15 137 14 [1,6,13,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x3a72d45cb4a0a92730839468c41852082902),(1,p 0xb5ac992940839c2108)] ?_
  decide +kernel

theorem step40258 : Forces 15 137 16 [1,6,0,13,11,10,0,4,0,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step40259 : Forces 15 137 16 [1,6,15,13,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step42002 : Forces 15 137 17 [1,6,0,13,11,10,15,4,0,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step42003 : Forces 15 137 17 [1,6,16,13,11,10,15,4,0,8,0,9,3,2] [] Required := by
  refine collision 2 4 5 8 29 ?_
  decide +kernel

theorem step42004 : Forces 15 137 17 [1,6,0,13,11,10,15,4,16,8,0,9,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step42005 : Forces 15 137 17 [1,6,0,13,11,10,15,4,0,8,16,9,3,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step40260 : Forces 15 137 16 [1,6,0,13,11,10,15,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step42002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42004⟩, True.intro⟩, step42005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40261 : Forces 15 137 16 [1,6,0,13,11,10,0,4,15,8,0,9,3,2] [] Required := by
  refine priced 10005 [(667,p 0x1d396a1cb48d5a0a94730939441c834618830c2),(1333,p 0x739c18c6)] ?_
  decide +kernel

theorem step40262 : Forces 15 137 16 [1,6,0,13,11,10,0,4,0,8,15,9,3,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step38310 : Forces 15 137 15 [1,6,0,13,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step40258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40260⟩, True.intro⟩, step40261⟩, True.intro⟩, step40262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35018 : Forces 15 137 14 [1,6,0,13,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 11 14 ?_ step38310
  decide +kernel

theorem step35019 : Forces 15 137 14 [1,6,0,0,11,10,13,4,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0x1d396a2e5250292712930f2c518828c2),(527,p 0x1d396a2e5250292712930d2c418820c2),(526,p 0xb5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step35020 : Forces 15 137 14 [1,6,0,0,11,10,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step35021 : Forces 15 137 14 [1,6,0,0,11,10,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step28234 : Forces 15 137 13 [1,6,0,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step35016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35017⟩, step35018⟩, True.intro⟩, True.intro⟩, step35019⟩, True.intro⟩, step35020⟩, True.intro⟩, step35021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16575 : Forces 15 137 12 [1,6,0,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28234
  decide +kernel

theorem step16576 : Forces 15 137 12 [1,6,0,0,0,10,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b94940a49c4a4c44d24418820c2),(1,p 0x5ad64c94a059218c6),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step16577 : Forces 15 137 12 [1,6,0,0,0,10,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 10000 [(450,p 0x74e5a872d239682a51cc4d134618830c2),(181,p 0x3a72d42d692649cc3cd24418820c2),(540,p 0x2d6b2239cc3491c318818c2),(631,p 0x2d6b1e39cc3491c318818c2),(1441,p 0x2108)] ?_
  decide +kernel

theorem step16578 : Forces 15 137 12 [1,6,0,0,0,10,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7486 : Forces 15 137 11 [1,6,0,0,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step16572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16573⟩, step16574⟩, step16575⟩, True.intro⟩, step16576⟩, True.intro⟩, step16577⟩, True.intro⟩, step16578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7487 : Forces 15 137 11 [1,6,0,0,0,0,10,4,0,8,0,9,3,2] [] Required := by
  refine collision 6 8 11 14 14 ?_
  decide +kernel

theorem step7488 : Forces 15 137 11 [1,6,0,0,0,0,0,4,10,8,0,9,3,2] [] Required := by
  refine collision 7 9 11 14 14 ?_
  decide +kernel

theorem step7489 : Forces 15 137 11 [1,6,0,0,0,0,0,4,0,8,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x325a5055344f34518828c2),(2,p 0x2e52504d13cd24418820c2),(2,p 0x2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step3050 : Forces 15 137 10 [1,6,0,0,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step7482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7483⟩, step7484⟩, step7485⟩, step7486⟩, step7487⟩, True.intro⟩, step7488⟩, True.intro⟩, step7489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1665 : Forces 15 137 9 [1,6,0,0,0,0,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 10003 [(12,p 0x74e62ceba72505d755134518828c2),(25,p 0x74e62ceb25a5055344f34518828c2),(86,p 0x74e62ceae5a5055344d2c518828c2),(589,p 0x74e62ceae5a504d344d2c518828c2),(86,p 0x74e62ceae5a504d344d2c418820c2),(331,p 0x74e62cbae5a504d344d2c418820c2),(73,p 0x74e62cbae52504d13cd24418820c2),(50,p 0x74e62cbaa52504d13cb24318818c2)] ?_
  decide +kernel

end Pure15L137
