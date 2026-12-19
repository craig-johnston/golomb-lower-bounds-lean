import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3468 : Forces 15 137 11 [1,3,0,0,0,5,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8117 : Forces 15 137 12 [1,3,10,0,0,5,0,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step8118 : Forces 15 137 12 [1,3,10,11,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(336,p 0xeba72d45cb4a0a94731120a40c51862883142),(84,p 0x1d64b5a8a94941320e61a2948),(504,p 0x1d64b5a8a94941120e61a2948),(673,p 0x1d64b5a8a9494111ce61a2948),(420,p 0x1d64b5a8a9294111ce61a2948),(84,p 0x1d5cb5a8a9294111ce61a2948)] ?_
  decide +kernel

theorem step8119 : Forces 15 137 12 [1,3,10,0,11,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d464b4a0a92730839478c41862083102),(370,p 0x1d2d6b2a4a504473982108),(1482,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step8120 : Forces 15 137 12 [1,3,10,0,0,5,11,9,0,7,0,0,6,2] [] Required := by
  refine priced 10006 [(583,p 0xeba72d464b4a0524e29262278c41862083102),(388,p 0x3ac96b51525281a48841842082102),(777,p 0x3ab96b51525281a2108),(97,p 0xeae5ad42529162108)] ?_
  decide +kernel

theorem step8121 : Forces 15 137 12 [1,3,10,0,0,5,0,9,11,7,0,0,6,2] [] Required := by
  refine priced 10002 [(531,p 0xeba72d4396918b41528e62678c41862083102),(49,p 0xeba72d4316916b41528e62678c41862083102),(434,p 0x7592d6a16b49320e61a58841842082102),(290,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step8122 : Forces 15 137 12 [1,3,10,0,0,5,0,9,0,7,11,0,6,2] [] Required := by
  refine priced 10001 [(500,p 0xe9cc58e628c96941528e62278c41862083102),(333,p 0xe9cc58e628b96941524e62268a41842082102),(167,p 0xe9cc58e628b94941320e61e68841842082102),(167,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step8123 : Forces 15 137 12 [1,3,10,0,0,5,0,9,0,7,0,11,6,2] [] Required := by
  refine priced 9999 [(588,p 0x74e5a8c96941528e62278c41862083102),(1177,p 0x192d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step3469 : Forces 15 137 11 [1,3,10,0,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8118⟩, step8119⟩, True.intro⟩, step8120⟩, True.intro⟩, step8121⟩, True.intro⟩, step8122⟩, step8123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3470 : Forces 15 137 11 [1,3,0,10,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(185,p 0x1d74e5a8c96941528e622394834618830c2),(556,p 0x1d74e5a8c96941528e622394834518828c2),(185,p 0x1d74c5a8b94941320e61e314824418820c2),(185,p 0x1d64b5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step3471 : Forces 15 137 11 [1,3,0,0,10,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(91,p 0x1d74e5a8e98941528e612729134618830c2),(500,p 0x1d74e5a8c96941528e612728f34618830c2),(45,p 0x1d74e5a8c96941524e610728f34618830c2),(182,p 0x1d74e5a8b94941320e610728d2c418820c2),(364,p 0xeb25ad45494a088e73091c318818c2)] ?_
  decide +kernel

theorem step3472 : Forces 15 137 11 [1,3,0,0,0,5,10,9,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(581,p 0x1d74e5a8b96940a49c524c44f34518828c2),(117,p 0x1d74e5a8b94940a49c524c44f2c418820c2),(116,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(233,p 0xeba62d454a4a04a4e3cd24418820c2),(116,p 0x7572d6a2a4a5034924318818c2),(232,p 0x7572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step3473 : Forces 15 137 11 [1,3,0,0,0,5,0,9,10,7,0,0,6,2] [] Required := by
  refine priced 10006 [(93,p 0x1d74e5a872d231682e51cc4d134618830c2),(463,p 0x1d74e5a872d231682a51cc4cf34618830c2),(185,p 0xeba5ad42d692a49cc3cd24418820c2),(278,p 0x7592d6a2241cc34b24418820c2),(185,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step3474 : Forces 15 137 11 [1,3,0,0,0,5,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1d398b1cc5192d282a51cc44f34618830c2),(151,p 0x1d398b1cc5172d282a49cc44d2c418820c2),(303,p 0x1d398b1cc5172d282649cc44d2c418820c2),(152,p 0x1d398b1cc5172d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step8124 : Forces 15 137 12 [1,3,0,0,0,5,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step17149 : Forces 15 137 13 [1,3,11,0,0,5,0,9,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step17150 : Forces 15 137 13 [1,3,11,12,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step17151 : Forces 15 137 13 [1,3,11,0,12,5,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 9999 [(645,p 0x3a72d464b4a0a92730839468c41862083102),(323,p 0x2d6b2a4a503c73982108),(1613,p 0xb5ac4a523c73982108),(322,p 0x2d6b12948739c2108),(645,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step17152 : Forces 15 137 13 [1,3,11,0,0,5,12,9,0,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step17153 : Forces 15 137 13 [1,3,11,0,0,5,0,9,12,7,0,10,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1d316a16b49120e61a58841842082102),(715,p 0xc96b5111ce61a58841842082102),(1071,p 0x16b5911ce61a2108),(1786,p 0x5ad61ce71a2108)] ?_
  decide +kernel

theorem step17154 : Forces 15 137 13 [1,3,11,0,0,5,0,9,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step8125 : Forces 15 137 12 [1,3,11,0,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step17149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17150⟩, step17151⟩, True.intro⟩, step17152⟩, True.intro⟩, step17153⟩, True.intro⟩, step17154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17155 : Forces 15 137 13 [1,3,0,11,0,5,0,9,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17156 : Forces 15 137 13 [1,3,12,11,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17157 : Forces 15 137 13 [1,3,0,11,12,5,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step28600 : Forces 15 137 14 [1,3,0,11,0,5,12,9,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28601 : Forces 15 137 14 [1,3,13,11,0,5,12,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28602 : Forces 15 137 14 [1,3,0,11,13,5,12,9,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step35183 : Forces 15 137 15 [1,3,0,11,0,5,12,9,13,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35184 : Forces 15 137 15 [1,3,14,11,0,5,12,9,13,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35185 : Forces 15 137 15 [1,3,0,11,14,5,12,9,13,7,0,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step35186 : Forces 15 137 15 [1,3,0,11,0,5,12,9,13,7,14,10,6,2] [] Required := by
  refine collision 5 9 9 14 39 ?_
  decide +kernel

theorem step28603 : Forces 15 137 14 [1,3,0,11,0,5,12,9,13,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step35183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35184⟩, True.intro⟩, step35185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28604 : Forces 15 137 14 [1,3,0,11,0,5,12,9,0,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step17158 : Forces 15 137 13 [1,3,0,11,0,5,12,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step28600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28601⟩, True.intro⟩, step28602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28603⟩, True.intro⟩, step28604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28605 : Forces 15 137 14 [1,3,0,11,0,5,0,9,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28606 : Forces 15 137 14 [1,3,13,11,0,5,0,9,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28607 : Forces 15 137 14 [1,3,0,11,13,5,0,9,12,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step28608 : Forces 15 137 14 [1,3,0,11,0,5,13,9,12,7,0,10,6,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step28609 : Forces 15 137 14 [1,3,0,11,0,5,0,9,12,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step17159 : Forces 15 137 13 [1,3,0,11,0,5,0,9,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step28605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28606⟩, True.intro⟩, step28607⟩, True.intro⟩, step28608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17160 : Forces 15 137 13 [1,3,0,11,0,5,0,9,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8126 : Forces 15 137 12 [1,3,0,11,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step17155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17156⟩, True.intro⟩, step17157⟩, True.intro⟩, step17158⟩, True.intro⟩, step17159⟩, True.intro⟩, step17160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8127 : Forces 15 137 12 [1,3,0,0,11,5,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step8128 : Forces 15 137 12 [1,3,0,0,0,5,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step8129 : Forces 15 137 12 [1,3,0,0,0,5,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step8130 : Forces 15 137 12 [1,3,0,0,0,5,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step3475 : Forces 15 137 11 [1,3,0,0,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step8124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8125⟩, step8126⟩, step8127⟩, True.intro⟩, step8128⟩, True.intro⟩, step8129⟩, True.intro⟩, step8130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1838 : Forces 15 137 10 [1,3,0,0,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3469⟩, step3470⟩, step3471⟩, True.intro⟩, step3472⟩, True.intro⟩, step3473⟩, True.intro⟩, step3474⟩, step3475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1839 : Forces 15 137 10 [1,3,0,0,0,5,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 10003 [(630,p 0x3ae9cb50e5a4baa51cc44f34618830c2),(185,p 0x3ae98b50b5a4aaa51cc3cd24418820c2),(37,p 0x3ac96b50b5a4aaa49cc3cd24418820c2),(37,p 0x1d5cb5a8aa641cc34b24418820c2),(296,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1840 : Forces 15 137 10 [1,3,0,0,0,5,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 10002 [(67,p 0x3a7316398a3abae59cc44f34618830c2),(100,p 0x3a7316398a32bae51cc44f34618830c2),(566,p 0x3a7316398a32baa49cc44f34518828c2),(134,p 0x3a7316398a2ebaa49cc44d2c418820c2),(133,p 0x3a7316398a2eaa641cc3cb24418820c2),(133,p 0x63184d13c7398294a1c318818c2)] ?_
  decide +kernel

theorem step3476 : Forces 15 137 11 [1,3,0,0,0,5,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3477 : Forces 15 137 11 [1,3,10,0,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51955528e62278c41862083102),(1011,p 0xc96b5154d11ce61a58841842082102),(562,p 0xc96b5154d11ce61a2108),(112,p 0xc96b5154cf1ce61a2108),(674,p 0xc96b51544f1ce61a2108),(562,p 0x16b59544f1ce61a2108),(112,p 0x5ad65511ce71a2108)] ?_
  decide +kernel

theorem step8131 : Forces 15 137 12 [1,3,0,10,0,5,0,0,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step8132 : Forces 15 137 12 [1,3,11,10,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8133 : Forces 15 137 12 [1,3,0,10,11,5,0,0,0,7,0,9,6,2] [] Required := by
  refine priced 10004 [(248,p 0x74e5a8caea94730939441c834618830c2),(49,p 0x74e5a8caea92730839439c834618830c2),(347,p 0x74e5a8caea92730839439c834518828c2),(247,p 0x74e5a8caaa92730839439c834518828c2),(50,p 0x74e5a8baa990730739439c834518828c2)] ?_
  decide +kernel

theorem step17161 : Forces 15 137 13 [1,3,0,10,0,5,11,0,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17162 : Forces 15 137 13 [1,3,12,10,0,5,11,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17163 : Forces 15 137 13 [1,3,0,10,12,5,11,0,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step28610 : Forces 15 137 14 [1,3,0,10,0,5,11,12,0,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28611 : Forces 15 137 14 [1,3,13,10,0,5,11,12,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28612 : Forces 15 137 14 [1,3,0,10,13,5,11,12,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step35187 : Forces 15 137 15 [1,3,0,10,0,5,11,12,13,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35188 : Forces 15 137 15 [1,3,14,10,0,5,11,12,13,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35189 : Forces 15 137 15 [1,3,0,10,14,5,11,12,13,7,0,9,6,2] [] Required := by
  refine priced 10000 [(390,p 0xe9cb50e5a45ad034618830c2),(129,p 0xe9cb50e5a45ad034518828c2),(130,p 0x74e5a862d234518828c2),(390,p 0x3a5ad42c418820c2)] ?_
  decide +kernel

theorem step35190 : Forces 15 137 15 [1,3,0,10,0,5,11,12,13,7,14,9,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step28613 : Forces 15 137 14 [1,3,0,10,0,5,11,12,13,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step35187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35188⟩, True.intro⟩, step35189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28614 : Forces 15 137 14 [1,3,0,10,0,5,11,12,0,7,13,9,6,2] [] Required := by
  refine collision 5 8 10 13 28 ?_
  decide +kernel

theorem step17164 : Forces 15 137 13 [1,3,0,10,0,5,11,12,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28611⟩, True.intro⟩, step28612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28613⟩, True.intro⟩, step28614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28615 : Forces 15 137 14 [1,3,0,10,0,5,11,0,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28616 : Forces 15 137 14 [1,3,13,10,0,5,11,0,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28617 : Forces 15 137 14 [1,3,0,10,13,5,11,0,12,7,0,9,6,2] [] Required := by
  refine priced 10000 [(286,p 0x1d396a1cb497290714830941442083c718838c2),(571,p 0xe9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step35191 : Forces 15 137 15 [1,3,0,10,0,5,11,13,12,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35192 : Forces 15 137 15 [1,3,14,10,0,5,11,13,12,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35193 : Forces 15 137 15 [1,3,0,10,14,5,11,13,12,7,0,9,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step35194 : Forces 15 137 15 [1,3,0,10,0,5,11,13,12,7,14,9,6,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step28618 : Forces 15 137 14 [1,3,0,10,0,5,11,13,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step35191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35192⟩, True.intro⟩, step35193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28619 : Forces 15 137 14 [1,3,0,10,0,5,11,0,12,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17165 : Forces 15 137 13 [1,3,0,10,0,5,11,0,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28616⟩, True.intro⟩, step28617⟩, True.intro⟩, True.intro⟩, step28618⟩, True.intro⟩, True.intro⟩, step28619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17166 : Forces 15 137 13 [1,3,0,10,0,5,11,0,0,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step8134 : Forces 15 137 12 [1,3,0,10,0,5,11,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17162⟩, True.intro⟩, step17163⟩, True.intro⟩, True.intro⟩, step17164⟩, step17165⟩, True.intro⟩, step17166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17167 : Forces 15 137 13 [1,3,0,10,0,5,0,11,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17168 : Forces 15 137 13 [1,3,12,10,0,5,0,11,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17169 : Forces 15 137 13 [1,3,0,10,12,5,0,11,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step17170 : Forces 15 137 13 [1,3,0,10,0,5,12,11,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step28620 : Forces 15 137 14 [1,3,0,10,0,5,0,11,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28621 : Forces 15 137 14 [1,3,13,10,0,5,0,11,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28622 : Forces 15 137 14 [1,3,0,10,13,5,0,11,12,7,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step35195 : Forces 15 137 15 [1,3,0,10,0,5,13,11,12,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35196 : Forces 15 137 15 [1,3,14,10,0,5,13,11,12,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35197 : Forces 15 137 15 [1,3,0,10,14,5,13,11,12,7,0,9,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step35198 : Forces 15 137 15 [1,3,0,10,0,5,13,11,12,7,14,9,6,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step28623 : Forces 15 137 14 [1,3,0,10,0,5,13,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step35195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35196⟩, True.intro⟩, step35197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28624 : Forces 15 137 14 [1,3,0,10,0,5,0,11,12,7,13,9,6,2] [] Required := by
  refine collision 7 10 10 14 30 ?_
  decide +kernel

theorem step17171 : Forces 15 137 13 [1,3,0,10,0,5,0,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28621⟩, True.intro⟩, step28622⟩, True.intro⟩, step28623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17172 : Forces 15 137 13 [1,3,0,10,0,5,0,11,0,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8135 : Forces 15 137 12 [1,3,0,10,0,5,0,11,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17168⟩, True.intro⟩, step17169⟩, True.intro⟩, step17170⟩, True.intro⟩, step17171⟩, True.intro⟩, step17172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8136 : Forces 15 137 12 [1,3,0,10,0,5,0,0,11,7,0,9,6,2] [] Required := by
  refine priced 9997 [(714,p 0x74e5a872d25d528e622394834618830c2),(238,p 0x325ad455120e61a294824418820c2),(953,p 0x2239ce)] ?_
  decide +kernel

theorem step8137 : Forces 15 137 12 [1,3,0,10,0,5,0,0,0,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step3478 : Forces 15 137 11 [1,3,0,10,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step8131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8132⟩, True.intro⟩, step8133⟩, True.intro⟩, step8134⟩, step8135⟩, step8136⟩, True.intro⟩, step8137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3479 : Forces 15 137 11 [1,3,0,0,10,5,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step3480 : Forces 15 137 11 [1,3,0,0,0,5,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step8138 : Forces 15 137 12 [1,3,0,0,0,5,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8139 : Forces 15 137 12 [1,3,11,0,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step17173 : Forces 15 137 13 [1,3,0,11,0,5,0,10,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17174 : Forces 15 137 13 [1,3,12,11,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17175 : Forces 15 137 13 [1,3,0,11,12,5,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step17176 : Forces 15 137 13 [1,3,0,11,0,5,12,10,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step28625 : Forces 15 137 14 [1,3,0,11,0,5,0,10,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28626 : Forces 15 137 14 [1,3,13,11,0,5,0,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28627 : Forces 15 137 14 [1,3,0,11,13,5,0,10,12,7,0,9,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step35199 : Forces 15 137 15 [1,3,0,11,0,5,13,10,12,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35200 : Forces 15 137 15 [1,3,14,11,0,5,13,10,12,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35201 : Forces 15 137 15 [1,3,0,11,14,5,13,10,12,7,0,9,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step35202 : Forces 15 137 15 [1,3,0,11,0,5,13,10,12,7,14,9,6,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step28628 : Forces 15 137 14 [1,3,0,11,0,5,13,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step35199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35200⟩, True.intro⟩, step35201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28629 : Forces 15 137 14 [1,3,0,11,0,5,0,10,12,7,13,9,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step17177 : Forces 15 137 13 [1,3,0,11,0,5,0,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28626⟩, True.intro⟩, step28627⟩, True.intro⟩, step28628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17178 : Forces 15 137 13 [1,3,0,11,0,5,0,10,0,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8140 : Forces 15 137 12 [1,3,0,11,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17174⟩, True.intro⟩, step17175⟩, True.intro⟩, step17176⟩, True.intro⟩, step17177⟩, True.intro⟩, step17178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8141 : Forces 15 137 12 [1,3,0,0,11,5,0,10,0,7,0,9,6,2] [] Required := by
  refine priced 10001 [(222,p 0x74e5a8e98941528e612729134618830c2),(278,p 0x74e5a8e96941528e612729134618830c2),(111,p 0x74e5a8c96941528e610728f34618830c2),(167,p 0x74e5a8b94941320e610728d24418820c2),(555,p 0x16b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step17179 : Forces 15 137 13 [1,3,0,0,0,5,11,10,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step17180 : Forces 15 137 13 [1,3,12,0,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step28630 : Forces 15 137 14 [1,3,0,12,0,5,11,10,0,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28631 : Forces 15 137 14 [1,3,13,12,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28632 : Forces 15 137 14 [1,3,0,12,13,5,11,10,0,7,0,9,6,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step28633 : Forces 15 137 14 [1,3,0,12,0,5,11,10,13,7,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d42d692239482c418820c2),(1,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step28634 : Forces 15 137 14 [1,3,0,12,0,5,11,10,0,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step17181 : Forces 15 137 13 [1,3,0,12,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28631⟩, True.intro⟩, step28632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28633⟩, True.intro⟩, step28634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17182 : Forces 15 137 13 [1,3,0,0,12,5,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step17183 : Forces 15 137 13 [1,3,0,0,0,5,11,10,12,7,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cb50c5a45ad044f34518828c2),(222,p 0x74e5a85ad244d24418820c2),(667,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step17184 : Forces 15 137 13 [1,3,0,0,0,5,11,10,0,7,12,9,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step8142 : Forces 15 137 12 [1,3,0,0,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17180⟩, step17181⟩, step17182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17183⟩, True.intro⟩, step17184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17185 : Forces 15 137 13 [1,3,0,0,0,5,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step17186 : Forces 15 137 13 [1,3,12,0,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step28635 : Forces 15 137 14 [1,3,0,12,0,5,0,10,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step28636 : Forces 15 137 14 [1,3,13,12,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28637 : Forces 15 137 14 [1,3,0,12,13,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step28638 : Forces 15 137 14 [1,3,0,12,0,5,13,10,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step28639 : Forces 15 137 14 [1,3,0,12,0,5,0,10,11,7,13,9,6,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step17187 : Forces 15 137 13 [1,3,0,12,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28636⟩, True.intro⟩, step28637⟩, True.intro⟩, step28638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17188 : Forces 15 137 13 [1,3,0,0,12,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step17189 : Forces 15 137 13 [1,3,0,0,0,5,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step17190 : Forces 15 137 13 [1,3,0,0,0,5,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step8143 : Forces 15 137 12 [1,3,0,0,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step17185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17186⟩, step17187⟩, step17188⟩, True.intro⟩, step17189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8144 : Forces 15 137 12 [1,3,0,0,0,5,0,10,0,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3481 : Forces 15 137 11 [1,3,0,0,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step8138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8139⟩, step8140⟩, step8141⟩, True.intro⟩, step8142⟩, True.intro⟩, step8143⟩, True.intro⟩, step8144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3482 : Forces 15 137 11 [1,3,0,0,0,5,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step3483 : Forces 15 137 11 [1,3,0,0,0,5,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step1841 : Forces 15 137 10 [1,3,0,0,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step3476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3477⟩, step3478⟩, step3479⟩, True.intro⟩, step3480⟩, step3481⟩, step3482⟩, True.intro⟩, step3483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
