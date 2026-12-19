import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step318 : Forces 15 137 7 [1,0,0,0,0,4,0,0,0,0,0,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x1d75d65754939889e6962882),(2,p 0x1d7575d54c839879a4922082),(2,p 0x1d5d555344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1148 : Forces 15 137 9 [1,6,0,0,0,4,0,0,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0xebaeb2baa49cc44f34518828c2),(2,p 0xebabaeaa641cc3cd24418820c2),(2,p 0xeaeaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1710 : Forces 15 137 10 [1,6,8,0,0,4,0,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x75d7595d524e62278c41852082902),(2,p 0x75d5d755320e61e68841842082102),(2,p 0x7575554d11ce61a2108)] ?_
  decide +kernel

theorem step1711 : Forces 15 137 10 [1,6,8,9,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x3aebacaea9273111ca40c51852882942),(2,p 0x75d5d755320e61e3148),(2,p 0x1d5d5553447398314a)] ?_
  decide +kernel

theorem step1712 : Forces 15 137 10 [1,6,8,0,9,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 9997 [(694,p 0x3aebadaea92730939478c41862083102),(139,p 0x3aeaeaa689073073942908),(139,p 0x3acaeaa689073073942908),(139,p 0x3acaeaa688e73073942908),(139,p 0x1d5d55534473982108)] ?_
  decide +kernel

theorem step1713 : Forces 15 137 10 [1,6,8,0,0,4,9,0,0,0,0,0,2,3] [] Required := by
  refine priced 9997 [(278,p 0x3aebaeae520e29062678e41862083102),(139,p 0x3aebabae520e29062278c41852082902),(498,p 0x3aeaebaa4a0e21061e68841842082102),(39,p 0x3aeaeba6420e21061e68841842082102),(80,p 0x3aeaeba6420e21061e58841842082102),(40,p 0x3adaeaa6420e21061e58841842082102),(377,p 0xeb2baa99083884187922106)] ?_
  decide +kernel

theorem step3204 : Forces 15 137 11 [1,6,8,0,0,4,0,9,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3205 : Forces 15 137 11 [1,6,8,10,0,4,0,9,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1d75d64b4a0a9273111ca40c51852882942),(2,p 0x3aeaeb94941320e61e3148),(2,p 0xeaeaaa4a50447398314a)] ?_
  decide +kernel

theorem step3206 : Forces 15 137 11 [1,6,8,0,10,4,0,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step3207 : Forces 15 137 11 [1,6,8,0,0,4,10,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step3208 : Forces 15 137 11 [1,6,8,0,0,4,0,9,10,0,0,0,2,3] [] Required := by
  refine priced 9997 [(444,p 0x1d75d394916a41528e62678c41862083102),(223,p 0x1d7572d4914a41324e61e68a41842082102),(222,p 0x1d7572d4914a41320e61e68841842082102),(222,p 0x1d7572d4914a41320e61e58841842082102),(222,p 0xeaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step3209 : Forces 15 137 11 [1,6,8,0,0,4,0,9,0,10,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b96941524e62268c41852082902),(834,p 0x7572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step3210 : Forces 15 137 11 [1,6,8,0,0,4,0,9,0,0,10,0,2,3] [] Required := by
  refine priced 34 [(1,p 0x1d398b3ad96941528e62678c41862083102),(1,p 0x1d398b3ab96941324e62268c41842082102),(1,p 0x1d398b36b94941324e62268a41842082102),(1,p 0x1d398b2eb94941320e61e68841842082102)] ?_
  decide +kernel

theorem step3211 : Forces 15 137 11 [1,6,8,0,0,4,0,9,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step1714 : Forces 15 137 10 [1,6,8,0,0,4,0,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step3204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3205⟩, step3206⟩, True.intro⟩, step3207⟩, True.intro⟩, step3208⟩, step3209⟩, step3210⟩, step3211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1715 : Forces 15 137 10 [1,6,8,0,0,4,0,0,9,0,0,0,2,3] [] Required := by
  refine priced 9996 [(444,p 0x3aeba72925d528e62678c41862083102),(667,p 0x3aeae5a9255320e61e68841842082102),(222,p 0x3abaa52924d11ce61a2108)] ?_
  decide +kernel

theorem step1716 : Forces 15 137 10 [1,6,8,0,0,4,0,0,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(174,p 0x3ae9cb51d5d728e62278c41862083102),(261,p 0x3ae9cb5195d528e62278c41862083102),(261,p 0x3ae9cb5175d524e62268c41852082902),(347,p 0xeb25ad45534483986922106),(261,p 0xeae5ad45534473986922106),(261,p 0xeae5ad45513c73986922106)] ?_
  decide +kernel

theorem step1717 : Forces 15 137 10 [1,6,8,0,0,4,0,0,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(253,p 0x3a731675d5d528e62678c41862083102),(127,p 0x3a73167595d528e62278c41862083102),(126,p 0x3a731675755324e62268a41842082102),(380,p 0x3a73166d755324e62268a41842082102),(253,p 0x3a73165d755320e61e68841842082102)] ?_
  decide +kernel

theorem step1718 : Forces 15 137 10 [1,6,8,0,0,4,0,0,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 11 14 14 ?_
  decide +kernel

theorem step1149 : Forces 15 137 9 [1,6,8,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step1710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step1711⟩, step1712⟩, True.intro⟩, step1713⟩, step1714⟩, step1715⟩, step1716⟩, step1717⟩, step1718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1150 : Forces 15 137 9 [1,6,0,8,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 9997 [(238,p 0x75d75d5d528e622414834618830c2),(238,p 0x75d7595d528e622414834618830c2),(238,p 0x75d65755320e61e314824418820c2),(238,p 0x75d5d755320e61e314824418820c2),(238,p 0x75d5d555320e61a314824418820c2),(239,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step1151 : Forces 15 137 9 [1,6,0,0,8,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(109,p 0x75d75d5d528e612729134618830c2),(315,p 0x75d75d5d528e612728f34618830c2),(109,p 0x75d7595d528e612728f34618830c2),(170,p 0x75d7575d524e612728f34618830c2),(267,p 0x75d5d54d120e60e728b1c318818c2),(36,p 0x3abaa9a278e73091c318818c2),(182,p 0xeaeaa688e73891c318818c2),(36,p 0x32baa9a239ce1c318818c2),(303,p 0x4210)] ?_
  decide +kernel

theorem step1152 : Forces 15 137 9 [1,6,0,0,0,4,8,0,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(291,p 0x75d75d5ca41c520c4cf3c618830c2),(53,p 0x75d75754a41c520c44f34418820c2),(212,p 0x75d75754a41c4a0c44f34418820c2),(53,p 0x75d75754a41c4a0c44d2c418820c2),(53,p 0x75d65754941c4a0c3cd24418820c2),(331,p 0x75d5d754941c420c3cd24418820c2),(53,p 0x75d5d74c941c420c3cd24418820c2),(133,p 0x7595d54c841c420c3c924318818c2),(13,p 0x7575d54c841c420c34924318818c2),(119,p 0x7575d544841c420c34924318818c2),(14,p 0x3abaaaa2420e3491c318818c2)] ?_
  decide +kernel

theorem step1719 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3212 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3213 : Forces 15 137 11 [1,6,9,10,0,4,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 10005 [(93,p 0x1d75d74e4a0b94731320a40c51862883142),(92,p 0x1d75d74c4a0a94731320a40c51862883142),(93,p 0x1d75d64b4a0a94731120a40c51862883142),(92,p 0x1d75d64b4a0a94731120a40c51852882942),(186,p 0x1d75d5cb4a0a92731120a40c51852882942),(648,p 0x3aeaea94941320e61a3148)] ?_
  decide +kernel

theorem step3214 : Forces 15 137 11 [1,6,9,0,10,4,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(257,p 0x1d75d74b4a0a94730939478c41862083102),(314,p 0x1d75d64b4a0a94730939478c41862083102),(58,p 0x1d75d5cb4a0992730839468c41852082902),(171,p 0x1d75d5ca4a0992730839468a41842082102),(57,p 0x75d5d525282241cc1ce51a2106),(114,p 0x75d5d525282241cc1ce5162106),(229,p 0xeaeaa64a503c73982108)] ?_
  decide +kernel

theorem step3215 : Forces 15 137 11 [1,6,9,0,0,4,10,8,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x1d75d5cb4a0524e29262278c41852082902),(555,p 0xebabae525025271e68841842082102),(556,p 0x7575d325281a2108)] ?_
  decide +kernel

theorem step3216 : Forces 15 137 11 [1,6,9,0,0,4,0,8,10,0,0,0,2,3] [] Required := by
  refine priced 9997 [(444,p 0x1d75d394916a41528e62678c41862083102),(223,p 0x1d7572d4914a41324e61e68a41842082102),(222,p 0x1d7572d4914a41320e61e68841842082102),(222,p 0x1d7572d4914a41320e61e58841842082102),(222,p 0xeaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step3217 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,10,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b96941524e62268c41852082902),(834,p 0x7572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step3218 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,0,10,0,2,3] [] Required := by
  refine priced 34 [(1,p 0x1d398b3ad96941528e62678c41862083102),(1,p 0x1d398b3ab96941324e62268c41842082102),(1,p 0x1d398b36b94941324e62268a41842082102),(1,p 0x1d398b2eb94941320e61e68841842082102)] ?_
  decide +kernel

theorem step3219 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step1720 : Forces 15 137 10 [1,6,9,0,0,4,0,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step3212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3213⟩, step3214⟩, True.intro⟩, step3215⟩, True.intro⟩, step3216⟩, step3217⟩, step3218⟩, step3219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1721 : Forces 15 137 10 [1,6,0,9,0,4,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x3aebae96941528e622414834618830c2),(416,p 0x3aeaeb94941320e61e314824418820c2),(417,p 0x3aeaea94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step1722 : Forces 15 137 10 [1,6,0,0,9,4,0,8,0,0,0,0,2,3] [] Required := by
  refine priced 9997 [(694,p 0x3aebad96941524e612728f34618830c2),(139,p 0x3aeaea92941120e60e728b1c318818c2),(139,p 0x3acaea92941120e60e728b1c318818c2),(139,p 0x3acaea9294111ce60e728b1c318818c2),(139,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step1723 : Forces 15 137 10 [1,6,0,0,0,4,9,8,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x3aebab96940a49c4a4c44f2c518828c2),(357,p 0x3aeb2b94940a49c4a4c44d2c418820c2),(358,p 0xeaeaa64a502c91c318818c2)] ?_
  decide +kernel

theorem step1724 : Forces 15 137 10 [1,6,0,0,0,4,0,8,9,0,0,0,2,3] [] Required := by
  refine priced 9996 [(444,p 0x3aeba72922d482a51cc4cf34618830c2),(667,p 0x3aeae5a9229482641cc3cd24418820c2),(222,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step3220 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3221 : Forces 15 137 11 [1,6,10,0,0,4,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1d74e5a8d96941528e62278c41862083102),(666,p 0x7592d6a2a4a504483986922106)] ?_
  decide +kernel

theorem step3222 : Forces 15 137 11 [1,6,0,10,0,4,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 42 [(1,p 0x1d74e5a8e96941528e622414834618830c2),(1,p 0x1d74e5a8d96941528e622414834618830c2),(1,p 0x1d74c5a8b94941324e61e314824418820c2),(1,p 0x1d74b5a8a94941320e61e314824418820c2),(1,p 0x1d74b5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step3223 : Forces 15 137 11 [1,6,0,0,10,4,0,8,0,9,0,0,2,3] [] Required := by
  refine priced 80 [(2,p 0x1d74e5a8e96941528e612729134618830c2),(2,p 0x1d74e5a8e96941528e610728f34618830c2),(1,p 0x1d74e5a8c96941524e610728f34518828c2),(1,p 0x1d74e5a8b94941524e610728f34518828c2),(4,p 0x3ab96b50a4a488e73091c318818c2),(1,p 0x6318)] ?_
  decide +kernel

theorem step3224 : Forces 15 137 11 [1,6,0,0,0,4,10,8,0,9,0,0,2,3] [] Required := by
  refine priced 9998 [(513,p 0x1d74e5a8c96940a49c524c44f34518828c2),(256,p 0x1d74e5a8c94940a49c524c44f34518828c2),(128,p 0x1d74e5a8b94940a49c4a4c3cd2c418820c2),(257,p 0x1d5cb5a8525234924318818c2),(128,p 0x74b5ac52523491c318818c2)] ?_
  decide +kernel

theorem step3225 : Forces 15 137 11 [1,6,0,0,0,4,0,8,10,9,0,0,2,3] [] Required := by
  refine priced 10001 [(326,p 0x1d74e5a872d231682a51cc4cf34618830c2),(109,p 0x1d74e5a86ad22d682a51cc4cf34618830c2),(108,p 0xeba5ad42d692649cc3cd34418820c2),(544,p 0xeba5ad42d692649cc3cd24418820c2),(217,p 0x74b5ac39ce3491c318818c2)] ?_
  decide +kernel

theorem step3226 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,9,10,0,2,3] [] Required := by
  refine priced 10001 [(417,p 0x1d398b1cc5172d282649cc44d34518828c2),(625,p 0x1d398b1ac5172d282649cc44d2c418820c2),(208,p 0xe9cc5972d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step3227 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,9,0,10,2,3] [] Required := by
  refine priced 9996 [(370,p 0xe9cb51d31282a51cc4d134618830c2),(371,p 0xe98b51529282641cc3cd24418820c2),(370,p 0xe98b51529282241cc3cd24418820c2),(370,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step1725 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step3220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3221⟩, step3222⟩, step3223⟩, True.intro⟩, step3224⟩, True.intro⟩, step3225⟩, True.intro⟩, step3226⟩, step3227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1726 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,0,9,0,2,3] [] Required := by
  refine priced 10003 [(313,p 0x3a73167572d282649cc44d34618830c2),(625,p 0x3a73166d72d282649cc44d2c418820c2),(312,p 0x3a73166572d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step1727 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,0,0,9,2,3] [] Required := by
  refine priced 9999 [(333,p 0x1d75d31282a51cc4d134618830c2),(834,p 0x1d65529282641cc3cd24418820c2),(166,p 0x1755525282239cc3491c318818c2),(167,p 0x5d54c94a039ce3491c318818c2),(167,p 0xa528294a)] ?_
  decide +kernel

theorem step1153 : Forces 15 137 9 [1,6,0,0,0,4,0,8,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step1719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1720⟩, step1721⟩, step1722⟩, True.intro⟩, step1723⟩, True.intro⟩, step1724⟩, step1725⟩, step1726⟩, step1727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1154 : Forces 15 137 9 [1,6,0,0,0,4,0,0,8,0,0,0,2,3] [] Required := by
  refine priced 9997 [(444,p 0x75d74e524baa51cc4cf34618830c2),(223,p 0x75d5cb524aa649cc3cd24418820c2),(444,p 0x75d5cb524aa641cc3cd24418820c2),(222,p 0x75754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step1155 : Forces 15 137 9 [1,6,0,0,0,4,0,0,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(466,p 0x75d396a36baa51cc44f34618830c2),(52,p 0x75d396a32baa51cc44f34618830c2),(363,p 0x75d396a2eaaa49cc44d2c418820c2),(52,p 0x75d2d6a2aaa241cc34d24418820c2),(51,p 0x7572d6a2a9a241cc34924318818c2),(104,p 0x1d2d6b2a9a239cc34924318818c2),(52,p 0x1d2d6b2a9a239cc3491c318818c2),(52,p 0x1d2d6b2a8a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1156 : Forces 15 137 9 [1,6,0,0,0,4,0,0,0,0,8,0,2,3] [] Required := by
  refine priced 10003 [(254,p 0x74e62cebabaa51cc4cf3c618830c2),(67,p 0x74e62ceb2baa49cc44f34518828c2),(85,p 0x74e62ceaeba649cc44d34518828c2),(68,p 0x74e62ceaeba649cc44d2c418820c2),(355,p 0x74e62cdaeba649cc44d2c418820c2),(68,p 0x74e62cdaeaa649cc3cd2c418820c2),(220,p 0x74e62cbae9a641cc3cd24418820c2),(34,p 0x74e62cbae9a241cc3cb24318818c2),(287,p 0x18c6)] ?_
  decide +kernel

theorem step1157 : Forces 15 137 9 [1,6,0,0,0,4,0,0,0,0,0,8,2,3] [] Required := by
  refine priced 10003 [(286,p 0x3aebacaa51cc4d134618830c2),(285,p 0x3aeaeaa649cc3cd24418820c2),(572,p 0x3abaaaa241cc3cd24418820c2),(286,p 0x2eaaa99e39cc3491c318818c2),(285,p 0x5d54d13c739869218c6),(286,p 0x55344739c59218c6)] ?_
  decide +kernel

theorem step627 : Forces 15 137 8 [1,6,0,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step1148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1149⟩, step1150⟩, step1151⟩, True.intro⟩, step1152⟩, step1153⟩, step1154⟩, step1155⟩, step1156⟩, step1157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319 : Forces 15 137 7 [1,6,0,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step627
  decide +kernel

theorem step320 : Forces 15 137 7 [1,0,6,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(267,p 0xebaebabaa51cc4cf18831a3082),(70,p 0xebaebabaa51cc44f18831a3082),(35,p 0xebaeb2baa49cc44f18831a3082),(139,p 0xebaeaebaa49cc44f18831a3082),(35,p 0xebaeaeba649cc44d1883162882),(279,p 0xebacaeaa649cc3cd1483122082),(11,p 0xebabaa9a241cc3cb1083122082),(488,p 0xeb2baa9a241cc34910830e1882),(23,p 0x3abaa9a278e730d10840e1882),(413,p 0xa1082)] ?_
  decide +kernel

theorem step321 : Forces 15 137 7 [1,0,0,6,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(51,p 0xebaebabaa51cc44829079a3082),(282,p 0xebaebabaa51cc44829069a3082),(51,p 0xebaeb2aaa51cc44829069a3082),(90,p 0xebaeaeaaa51cc4472906922082),(57,p 0xebaeaeaaa49cc3c72906922082),(531,p 0xebabaeaa641cc3c62904922082),(163,p 0xeb6baaaa241cc3462904922082),(57,p 0x731855321080a1082),(499,p 0xa1082)] ?_
  decide +kernel

theorem step322 : Forces 15 137 7 [1,0,0,0,6,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(75,p 0xebaebabaa51cc24e52279a3082),(18,p 0xebaeb2baa51cc24e52269a3082),(75,p 0xebaeb2baa49cc24e51e69a3082),(38,p 0xebaeb2baa49cc24e51e6962882),(542,p 0xebaeb2baa49cc20e51e6962882),(74,p 0xebaeb2ba649cc20e51e6962882),(38,p 0xebabae9a649cc20e51a48e1882),(37,p 0xeb2aaa9a241cc1ce51238e1882),(262,p 0x7575554d11ce61238e1882),(37,p 0x1d5d54d344739838e1882),(150,p 0x365ad64c842038a1082),(56,p 0xc96b5894a438a1082),(570,p 0xa1082)] ?_
  decide +kernel

theorem step323 : Forces 15 137 7 [1,0,0,0,0,4,6,0,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(323,p 0xebaebab94838a41899e79a3082),(322,p 0xebaeaea94838941889a5922082),(323,p 0xebabaea92838841879a4922082),(161,p 0xeb6baa990838841879a4922082),(161,p 0xeaebaa990838841879248e1882)] ?_
  decide +kernel

theorem step324 : Forces 15 137 7 [1,0,0,0,0,4,0,6,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(115,p 0xebaeba6a5054a3989a269a3082),(115,p 0xebaeb6625054a3989a269a3082),(345,p 0xebaeae5a5054939889a6962882),(115,p 0xebaeae5a5054939889a6922082),(344,p 0xebabaa52504c839879a4922082),(115,p 0xeb2baa525044839869248e1882),(115,p 0xeaeaa64a5044739869238e1882),(633,p 0xa1082)] ?_
  decide +kernel

theorem step325 : Forces 15 137 7 [1,0,0,0,0,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(8,p 0xebae9ca4995cb398b9e79e3882),(25,p 0xebae9ca49954a39899e79a3082),(178,p 0xebae9ca49954a39899e69a3082),(33,p 0xebae9ca49754a39899e69a3082),(179,p 0xebae9ca49754939899e69a3082),(24,p 0xebae9ca49554939879e69a3082),(82,p 0xebab96a49554939879a5922082),(475,p 0xebab96a4954c839879a4922082),(82,p 0xeb6b96a4954c839879a4922082),(223,p 0xeaea94a49344739869238e1882),(393,p 0xa1082)] ?_
  decide +kernel

theorem step326 : Forces 15 137 7 [1,0,0,0,0,4,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(254,p 0xeba72d475754a39889e69a3082),(336,p 0xeba72d465754a39889e69a3082),(213,p 0xeba72d45d554a39889a5922082),(49,p 0xeba72d455544839879a4922082),(197,p 0xeb25ad455344839869248e1882),(99,p 0x3a5ad655344739869238e1882),(49,p 0x1cc6111ce71238a1082),(623,p 0xa1082)] ?_
  decide +kernel

theorem step327 : Forces 15 137 7 [1,0,0,0,0,4,0,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(182,p 0xe9cc59d7575ca39899e69a3082),(91,p 0xe9cc59d6575c939899e69a3082),(91,p 0xe9cc59d65754939889e6962882),(363,p 0xe9cc59d5d74c939889a5962882),(91,p 0xe9cc5975d54c839879a4922082),(273,p 0xe9cc5975d34c83987964922082),(91,p 0xe9cc5975d34c839879648e1882),(545,p 0xa1082)] ?_
  decide +kernel

theorem step328 : Forces 15 137 7 [1,0,0,0,0,4,0,0,0,0,0,6,2,3] [] Required := by
  refine priced 10003 [(104,p 0x75d75b54a3989a26962882),(450,p 0x75d65754939889e6962882),(52,p 0x75d5d554939879a5922082),(34,p 0x75d5554c839879a4922082),(52,p 0x75b5554c839879a4922082),(588,p 0x75555344739869648e1882),(35,p 0x5d555344739869238e1882),(225,p 0x154d13c739859238a1082),(899,p 0x55344739c59238a1082)] ?_
  decide +kernel

theorem step200 : Forces 15 137 6 [1,0,0,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319⟩, step320⟩, step321⟩, step322⟩, True.intro⟩, step323⟩, step324⟩, step325⟩, step326⟩, step327⟩, step328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95 : Forces 15 137 5 [1,0,0,0,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine advance 12 14 ?_ step200
  decide +kernel

theorem step329 : Forces 15 137 7 [1,0,0,0,0,0,4,0,0,0,0,0,2,3] [6] Required := by
  refine priced 58 [(4,p 0x1d75d65729072689e6962882),(2,p 0x1d7575d525072279a4922082),(2,p 0x1d5d555321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1158 : Forces 15 137 9 [1,6,0,0,0,0,4,0,0,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0xebaeb2b94839344f34518828c2),(2,p 0xebabaea9283913cd24418820c2),(2,p 0xeaeaaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step1728 : Forces 15 137 10 [1,6,8,0,0,0,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c9a278c41852082902),(2,p 0x75d5d754941c89e68841842082102),(2,p 0x7575554c841c79a2108)] ?_
  decide +kernel

theorem step1729 : Forces 15 137 10 [1,6,8,9,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4d11ca40c51852882942),(2,p 0x75d5d754941c89e3148),(2,p 0x1d5d555321071e314a)] ?_
  decide +kernel

theorem step1730 : Forces 15 137 10 [1,6,8,0,9,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(133,p 0x3aebaeae5a0e54931478e41852082902),(667,p 0x3aebabaa520e4c831478a41852082902),(133,p 0x3aebabaa520e4c831468a41852082902),(134,p 0xebabaa99283911cc5162106),(133,p 0x3abaeaa6420e3c73142108)] ?_
  decide +kernel

theorem step1731 : Forces 15 137 10 [1,6,8,0,0,9,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(185,p 0x3aebaeae5a0e2d062a88e41872083902),(185,p 0x3aebaeae5a0e29062678e41872083902),(556,p 0x3aeaeba64a0e21061e58841842082102),(185,p 0x7575d544841c6922106),(185,p 0x1d5d75512107162108),(556,p 0x1b5d54d12107162108)] ?_
  decide +kernel

theorem step1732 : Forces 15 137 10 [1,6,8,0,0,0,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x3aebab96940a49c9a278a41852082902),(357,p 0x3aeb2b94940a49c9a268a41842082102),(358,p 0x1d5d54c94a07962108)] ?_
  decide +kernel

theorem step1733 : Forces 15 137 10 [1,6,8,0,0,0,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 9996 [(370,p 0x3aeba72925cb41caa678e41862083102),(741,p 0x3aeae5a9254941c89e58a41842082102),(370,p 0x3abaa529244841c7962108)] ?_
  decide +kernel

theorem step1734 : Forces 15 137 10 [1,6,8,0,0,0,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 10004 [(42,p 0x3ae9cb51d5cb41caa688e41872083902),(125,p 0x3ae9cb51d5cb41caa688e41862083102),(83,p 0x3ae9cb51d5cb41caa278c41852082902),(500,p 0x3ae9cb51754a41c9a278a41852082902),(167,p 0x3ae96b51754a41c89e58a41842082102),(500,p 0x3ab96b51544841c7962108)] ?_
  decide +kernel

theorem step1735 : Forces 15 137 10 [1,6,8,0,0,0,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(172,p 0x3a731675d5cb41caa678e41862083102),(173,p 0x3a73167595ca41c9a278c41852082902),(345,p 0x3a73167575ca41c9a278a41852082902),(344,p 0x3a73165d74c941c89e58841842082102),(173,p 0xe9cc5975d32507227962106)] ?_
  decide +kernel

theorem step1736 : Forces 15 137 10 [1,6,8,0,0,0,4,0,0,0,0,9,2,3] [] Required := by
  refine collision 1 3 11 14 14 ?_
  decide +kernel

theorem step1159 : Forces 15 137 9 [1,6,8,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step1728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step1729⟩, step1730⟩, step1731⟩, True.intro⟩, step1732⟩, step1733⟩, step1734⟩, step1735⟩, step1736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1160 : Forces 15 137 9 [1,6,0,8,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x75d75754a41c99e39482c518828c2),(1,p 0x75d65754a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step1161 : Forces 15 137 9 [1,6,0,0,8,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(29,p 0x75d75d5cb41ca92628f3c718838c2),(258,p 0x75d7595ca41c992628f2c518828c2),(114,p 0x75d75954a41c990628f2c518828c2),(516,p 0x75d75754a41c990628f2c518828c2),(29,p 0x75b5d54c941c78e628b24318818c2),(143,p 0x7595d54c941c78e628b24318818c2),(143,p 0x7595d54c841c78e62891c318818c2),(459,p 0x94a418c6)] ?_
  decide +kernel

theorem step1162 : Forces 15 137 9 [1,6,0,0,0,8,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(71,p 0x75d75d5cb41c5a0c5513c718838c2),(7,p 0x75d75d5cb41c520c4d13c718838c2),(161,p 0x75d75d5cb41c520c4cf3c718838c2),(7,p 0x75d75d5ca41c520c4cf3c718838c2),(414,p 0x75d75754a41c4a0c44f2c418820c2),(233,p 0x75d5d754941c420c3cd24418820c2),(181,p 0x75d5d74c941c420c3cb24418820c2),(91,p 0x3abaaaa2420e34924318818c2),(97,p 0x3abaaaa2420e3491c318818c2),(91,p 0x3abaaaa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step1163 : Forces 15 137 9 [1,6,0,0,0,0,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(294,p 0x75d7572d2816939544f2c518828c2),(294,p 0x75d757292814939344f2c518828c2),(147,p 0x75d657292814939344d2c518828c2),(245,p 0x75d655292814939144b24418820c2),(49,p 0x75d5d5292812939144b24418820c2),(246,p 0x75d5d529281293913cb24418820c2),(49,p 0x7595d525281293913cb1c318818c2)] ?_
  decide +kernel

theorem step1737 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step1738 : Forces 15 137 10 [1,6,9,0,0,0,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 9996 [(370,p 0x3aeba72925cb41caa678e41862083102),(741,p 0x3aeae5a9254941c89e58a41842082102),(370,p 0x3abaa529244841c7962108)] ?_
  decide +kernel

theorem step1739 : Forces 15 137 10 [1,6,0,9,0,0,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(313,p 0x3aeba5a9254a41c99e39482c518828c2),(312,p 0x3aeb65a9254a41c99e39482c518828c2),(313,p 0x3aeb65a9254a41c99e39482c418820c2),(312,p 0x3aeb25a9254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step1740 : Forces 15 137 10 [1,6,0,0,9,0,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 9999 [(208,p 0x3aeba72925cb41ca92628f3c518828c2),(35,p 0x3aeba5a9254a41c992628f2c518828c2),(590,p 0x3aeba5a9254a41c990628f2c518828c2),(35,p 0x3aeb65a9254a41c990628f2c518828c2),(278,p 0x3adae52924c941c78e628b24318818c2),(69,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step1741 : Forces 15 137 10 [1,6,0,0,0,9,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 10003 [(215,p 0x3aeba72925cb41c520c4d13c718838c2),(157,p 0x3aeba72925ca41c520c4cf34518828c2),(333,p 0x3aeb65a9254a41c4a0c3cf2c418820c2),(332,p 0x3aeae5a924c941c420c3cb24418820c2),(196,p 0x1d5d5294926420e3491c318818c2),(98,p 0x1d5d5294922420e3491c318818c2)] ?_
  decide +kernel

theorem step1742 : Forces 15 137 10 [1,6,0,0,0,0,4,9,8,0,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x3aeba5a922d4814a39344f2c518828c2),(357,p 0x3aeb25a92294814a39344d2c418820c2),(358,p 0x3ab94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step1743 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,9,0,0,2,3] [] Required := by
  refine priced 10002 [(143,p 0x3ae9cb50e5a4b9683954d13c618830c2),(286,p 0x3ae9cb50d5a4b9683954cf34518828c2),(428,p 0x3ae9cb50b5a4a9483933cf2c518828c2),(429,p 0x74b5ac890838f2c91c318818c2)] ?_
  decide +kernel

theorem step1744 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 10001 [(172,p 0x3a731674e524b9683954cf3c618830c2),(173,p 0x3a731674c524b94839344f34518828c2),(345,p 0x3a731674b524b94839344f2c518828c2),(344,p 0x3a73165cb52499283913cb24418820c2),(173,p 0x3a73165cb52499283913cb24318818c2)] ?_
  decide +kernel

theorem step1745 : Forces 15 137 10 [1,6,0,0,0,0,4,0,8,0,0,9,2,3] [] Required := by
  refine priced 10001 [(62,p 0x1d74e524a94839344f2c518828c2),(185,p 0x1d74c524a94839344f2c518828c2),(494,p 0x1d74b524a94839344f2c518828c2),(185,p 0x1d74b524a94839344f2c418820c2),(93,p 0x1d5ca52499283913cb24418820c2),(92,p 0x1d5ca52499283913cb24318818c2),(370,p 0x1754a524890838f2c91c318818c2)] ?_
  decide +kernel

theorem step1164 : Forces 15 137 9 [1,6,0,0,0,0,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step1737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1738⟩, step1739⟩, step1740⟩, step1741⟩, True.intro⟩, step1742⟩, True.intro⟩, step1743⟩, step1744⟩, step1745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1165 : Forces 15 137 9 [1,6,0,0,0,0,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 10004 [(435,p 0x75d396a32b94839544f34518828c2),(435,p 0x75d396a32b94839344f34518828c2),(434,p 0x1d2d6b2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step1166 : Forces 15 137 9 [1,6,0,0,0,0,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 10005 [(38,p 0x74e62cebab9683975513c718838c2),(639,p 0x74e62ceb2b94839344f34518828c2),(75,p 0x74e62cbaea92839144b24418820c2),(225,p 0x74e62cbaea9283913cb24418820c2),(76,p 0x74e62cbae99283913cb24418820c2),(75,p 0x74e62cbae99283913cb24318818c2),(75,p 0x74e62cbaa99283913cb24318818c2),(75,p 0x4a523c529418c6),(38,p 0x94a418c6)] ?_
  decide +kernel

theorem step1167 : Forces 15 137 9 [1,6,0,0,0,0,4,0,0,0,0,8,2,3] [] Required := by
  refine priced 10000 [(811,p 0x3aeb2a94839344f2c518828c2),(180,p 0x3acaaa9283933cd24418820c2),(90,p 0x3abaa99283913cb24418820c2),(270,p 0x2eaaa990838f3491c318818c2),(90,p 0x2eaaa890838f2c91c318818c2),(271,p 0x4a52)] ?_
  decide +kernel

theorem step628 : Forces 15 137 8 [1,6,0,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step1158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1159⟩, step1160⟩, step1161⟩, step1162⟩, True.intro⟩, step1163⟩, step1164⟩, step1165⟩, step1166⟩, step1167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330 : Forces 15 137 7 [1,6,0,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step628
  decide +kernel

theorem step331 : Forces 15 137 7 [1,0,6,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(230,p 0xebaebab9683954cf1c831a3082),(345,p 0xebaeaea94839344f1483162882),(459,p 0xebabaea9283913cb1483122082),(115,p 0xeb2baa992838f3cb10830e1882),(230,p 0x3abaeaa2420e3cb10840e1882),(115,p 0xdaeaa6890838f14a50e1882),(173,p 0xa1082)] ?_
  decide +kernel

theorem step332 : Forces 15 137 7 [1,0,0,6,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(242,p 0xebaeb2b9483954472906962882),(61,p 0xebaeb2b9483934472906962882),(242,p 0xebaeb2a9483933c72905962882),(81,p 0xebacaea9483933c72905962882),(243,p 0xebacaea9483933c72905922082),(141,p 0xebacaea9283913c72905922082),(41,p 0xebacaaa9283913c72905922082),(141,p 0xebabaaa9283913c62904922082),(40,p 0xeaeaaaa92838f2c52904922082),(677,p 0xa1082)] ?_
  decide +kernel

theorem step333 : Forces 15 137 7 [1,0,0,0,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(85,p 0xebaebab96839324c51e6962882),(86,p 0xebaeb2b94839324c51e6962882),(342,p 0xebaeb2a94839324c51e6962882),(171,p 0xebaeb2a94839324c51e5962882),(256,p 0xebaeaea94839320c51a5962882),(86,p 0xeb6baa992838f1cc51648e1882),(85,p 0xeaeaaa990838f18c51238e1882),(86,p 0x94a438a1082),(341,p 0x38a1082),(471,p 0xa1082)] ?_
  decide +kernel

theorem step334 : Forces 15 137 7 [1,0,0,0,0,6,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(323,p 0xebaebab94838a41899e79a3082),(322,p 0xebaeaea94838941889a5922082),(323,p 0xebabaea92838841879a4922082),(161,p 0xeb6baa990838841879a4922082),(161,p 0xeaebaa990838841879248e1882)] ?_
  decide +kernel

theorem step335 : Forces 15 137 7 [1,0,0,0,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(759,p 0xebaeb25a5029272689e6962882),(254,p 0xebabaa52502927268964922082),(126,p 0xeb2aaa4a5025272259638e1882),(127,p 0x1d5d525291e59238e1882),(696,p 0xa1082)] ?_
  decide +kernel

theorem step336 : Forces 15 137 7 [1,0,0,0,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 10003 [(494,p 0xebae9ca49729072a99e7962882),(123,p 0xebac96a49529072679e5962882),(247,p 0xebab96a4952507227965922082),(124,p 0xebab96a4932507227964922082),(247,p 0xeb2a94a49325071e69648e1882),(925,p 0xa1082)] ?_
  decide +kernel

theorem step337 : Forces 15 137 7 [1,0,0,0,0,0,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(41,p 0xeba72d475931072aaa279e3882),(165,p 0xeba72d465729072a89e6962882),(494,p 0xeba72d465729072689e6962882),(61,p 0xeba72d465529072689e5962882),(41,p 0xeba72d45d529072689e5922082),(62,p 0xeba72d45d529072679e5922082),(144,p 0xeae5ad455321071e69248e1882),(21,p 0xeae5ad455321071e59248e1882),(62,p 0x3a5ad655321071e59238e1882),(164,p 0x3a5ad655121071e59238e1882),(62,p 0x6b1855121071e59238e1882),(658,p 0xa1082)] ?_
  decide +kernel

theorem step338 : Forces 15 137 7 [1,0,0,0,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(182,p 0xe9cc59d7572d072a99e69a3082),(91,p 0xe9cc59d6572d072699e69a3082),(91,p 0xe9cc59d65729072689e6962882),(363,p 0xe9cc59d5d725072689a5962882),(91,p 0xe9cc5975d525072279a4922082),(273,p 0xe9cc5975d32507227964922082),(91,p 0xe9cc5975d325072279648e1882),(91,p 0x18c60a1082),(454,p 0xa1082)] ?_
  decide +kernel

theorem step339 : Forces 15 137 7 [1,0,0,0,0,0,4,0,0,0,0,6,2,3] [] Required := by
  refine priced 10003 [(104,p 0x75d75b29072a9a26962882),(450,p 0x75d65729072689e6962882),(52,p 0x75d5d529072679a5922082),(34,p 0x75d55525072279a4922082),(52,p 0x75b55525072279a4922082),(588,p 0x75555321071e69648e1882),(35,p 0x5d555321071e69238e1882),(225,p 0x55321081e59238a1082),(899,p 0x55321081a59238a1082)] ?_
  decide +kernel

theorem step201 : Forces 15 137 6 [1,0,0,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step330⟩, step331⟩, step332⟩, step333⟩, step334⟩, True.intro⟩, step335⟩, step336⟩, step337⟩, step338⟩, step339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96 : Forces 15 137 5 [1,0,0,0,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 12 14 ?_ step201
  decide +kernel

end Pure15L137
