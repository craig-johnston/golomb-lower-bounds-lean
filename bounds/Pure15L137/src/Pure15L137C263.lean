import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7050 : Forces 15 137 11 [1,6,0,0,0,4,9,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step15926 : Forces 15 137 12 [1,6,10,0,0,4,9,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step15927 : Forces 15 137 12 [1,6,10,11,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d46d729071483111ca40e51862883142),(476,p 0x1d74b5a8baa4a0e21061e3148),(477,p 0x7592d6a2a9908388418314a)] ?_
  decide +kernel

theorem step15928 : Forces 15 137 12 [1,6,10,0,11,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step15929 : Forces 15 137 12 [1,6,10,0,0,4,9,11,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xeba72d45cb4a0524e29262278c41852082902),(1,p 0xeba72d45ca4a04a4e25262268a41842082102),(2,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step15930 : Forces 15 137 12 [1,6,10,0,0,4,9,0,11,8,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xeba72d439692e5a0e29062678e41862083102),(416,p 0xeba5ad42d692a4a0e25061e68841842082102),(834,p 0xeae5ad444841c6922106)] ?_
  decide +kernel

theorem step15931 : Forces 15 137 12 [1,6,10,0,0,4,9,0,0,8,11,0,3,2] [] Required := by
  refine priced 9999 [(83,p 0xe9cc58e628eae5a0e2d062688e41862083102),(250,p 0xe9cc58e628eae5a0e29062278e41862083102),(167,p 0xe9cc58e628bae520e29062278c41852082902),(417,p 0xe9cc58e628baa4a0e25062268a41842082102),(83,p 0xe9cc58e628baa4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step15932 : Forces 15 137 12 [1,6,10,0,0,4,9,0,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7051 : Forces 15 137 11 [1,6,10,0,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15927⟩, step15928⟩, True.intro⟩, True.intro⟩, step15929⟩, step15930⟩, True.intro⟩, step15931⟩, step15932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15933 : Forces 15 137 12 [1,6,0,10,0,4,9,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step15934 : Forces 15 137 12 [1,6,11,10,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d46d729071483111ca40e51862883142),(476,p 0x1d74b5a8baa4a0e21061e3148),(477,p 0x7592d6a2a9908388418314a)] ?_
  decide +kernel

theorem step15935 : Forces 15 137 12 [1,6,0,10,11,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(84,p 0xeba72d47572907148309414420834618830c2),(436,p 0x75d396a3ab94838a418420a34618830c2),(84,p 0x75d396a32b94838a418420a34618830c2),(150,p 0x75d396a2ea94838a418420a2c418820c2),(48,p 0x3ac96b51554841c420c24418820c2),(239,p 0x3ac96b51544841c420c24318818c2),(105,p 0xe96b59544841c420c24318818c2),(36,p 0x1cc60842018c6),(379,p 0x4210)] ?_
  decide +kernel

theorem step15936 : Forces 15 137 12 [1,6,0,10,0,4,9,11,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(538,p 0xeba72d45cb4a0524e292622394834518828c2),(107,p 0xeba72d45cb4a0524e29262239482c418820c2),(323,p 0xeba62d454a4a04a4e25261e314824418820c2),(322,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step27749 : Forces 15 137 13 [1,6,0,10,0,4,9,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step27750 : Forces 15 137 13 [1,6,12,10,0,4,9,0,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step27751 : Forces 15 137 13 [1,6,0,10,12,4,9,0,11,8,0,0,3,2] [] Required := by
  refine priced 10001 [(84,p 0x75d396a1cb4972907148309414420834618830c2),(436,p 0x3ae9cb50e5a4b94838a418420a34618830c2),(84,p 0x3ae9cb50c5a4b94838a418420a34618830c2),(150,p 0x3ae9cb50b5a4a94838a418420a2c418820c2),(48,p 0xeb25ad454841c420c24418820c2),(239,p 0xeb25ad444841c420c24318818c2),(105,p 0x3a5ad644841c420c24318818c2),(36,p 0x1cc60842018c6),(379,p 0x4210)] ?_
  decide +kernel

theorem step27752 : Forces 15 137 13 [1,6,0,10,0,4,9,12,11,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step27753 : Forces 15 137 13 [1,6,0,10,0,4,9,0,11,8,12,0,3,2] [] Required := by
  refine priced 9998 [(107,p 0x74e62c73143989325a0e2d062641483c618830c2),(214,p 0x74e62c731439892e520e29062239483c618830c2),(107,p 0x74e62c731439892e520e290622394834618830c2),(53,p 0x74e62c731435892e520e29062239482c418820c2),(695,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step27754 : Forces 15 137 13 [1,6,0,10,0,4,9,0,11,8,0,12,3,2] [] Required := by
  refine priced 101 [(5,p 0x3a72d439692e520e29062239483c618830c2),(3,p 0x3a72d42d692a520e29062239482c418820c2),(1,p 0x3a72d42d692a520e25061e39482c418820c2),(8,p 0x842018c6)] ?_
  decide +kernel

theorem step15937 : Forces 15 137 12 [1,6,0,10,0,4,9,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step27749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27750⟩, True.intro⟩, step27751⟩, True.intro⟩, True.intro⟩, step27752⟩, True.intro⟩, True.intro⟩, step27753⟩, step27754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15938 : Forces 15 137 12 [1,6,0,10,0,4,9,0,0,8,11,0,3,2] [] Required := by
  refine priced 125 [(10,p 0xe9cc58e628cae520e290622394834518828c2),(1,p 0xe9cc58e628baa4a0e25061e314824418820c2),(1,p 0xe9cc58e628ba6420e21061e314824418820c2),(1,p 0xe9cc58c628ba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step15939 : Forces 15 137 12 [1,6,0,10,0,4,9,0,0,8,0,11,3,2] [] Required := by
  refine priced 40 [(1,p 0x74e5a8eae520e29062241483c618830c2),(1,p 0x74e5a8baa520e290622394834518828c2),(1,p 0x74e5a8baa520e25061e39482c418820c2),(1,p 0x74e5a8baa4a0e25061e39482c418820c2),(3,p 0x4c842018c6)] ?_
  decide +kernel

theorem step7052 : Forces 15 137 11 [1,6,0,10,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15934⟩, True.intro⟩, step15935⟩, True.intro⟩, True.intro⟩, step15936⟩, step15937⟩, True.intro⟩, step15938⟩, step15939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7053 : Forces 15 137 11 [1,6,0,0,10,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x1d74e5a8eae520e290612828f3c618830c2),(172,p 0xeb25ad44d121071083091c318818c2)] ?_
  decide +kernel

theorem step7054 : Forces 15 137 11 [1,6,0,0,0,4,9,10,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(57,p 0x1d74e5a8e96940b49c5a4c4d144718838c2),(142,p 0x1d74e5a8b96940a49c524c44f34518828c2),(369,p 0x1d74e5a8b94940a49c524c44f34518828c2),(142,p 0x1d74e5a8b94940a49c524c44d24418820c2),(114,p 0x1d74e5a8b94940949c4a4c44d24418820c2),(142,p 0x1d74d5a8b94940949c4a4c44d24418820c2),(57,p 0xeba5ad45ca4a04a4e3cd24418820c2),(312,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step7055 : Forces 15 137 11 [1,6,0,0,0,4,9,0,10,8,0,0,3,2] [] Required := by
  refine priced 41 [(2,p 0x1d74e5a872d25ca41c520c4cf3c618830c2),(2,p 0x1d74c5a85ad254a41c4a0c3cd24418820c2),(1,p 0x74b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step7056 : Forces 15 137 11 [1,6,0,0,0,4,9,0,0,8,10,0,3,2] [] Required := by
  refine priced 9999 [(167,p 0x1d398b1cc51d5cb41c5a0c4d13c718838c2),(166,p 0x1d398b1cc51d5cb41c5a0c4d13c618830c2),(334,p 0x1d398b1cc51754941c4a0c44f2c418820c2),(333,p 0x1d398b1cc51754941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step7057 : Forces 15 137 11 [1,6,0,0,0,4,9,0,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 11 13 13 ?_
  decide +kernel

theorem step2900 : Forces 15 137 10 [1,6,0,0,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7051⟩, step7052⟩, step7053⟩, True.intro⟩, True.intro⟩, step7054⟩, step7055⟩, True.intro⟩, step7056⟩, step7057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7058 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15940 : Forces 15 137 12 [1,6,10,0,0,4,0,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step15941 : Forces 15 137 12 [1,6,10,11,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step15942 : Forces 15 137 12 [1,6,10,0,11,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(241,p 0xeba72d474b4a0a94730939478c41862083102),(482,p 0xeba72d46cb4a0a94730839478c41862083102),(120,p 0x7572d6a2a4a504473982108),(362,p 0x1d5cb5a84a524473982108),(120,p 0x74b5ac4a524473982108)] ?_
  decide +kernel

theorem step15943 : Forces 15 137 12 [1,6,10,0,0,4,11,9,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xeba72d45cb4a0524e29262278c41852082902),(1,p 0xeba72d45ca4a04a4e25262268a41842082102),(2,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step15944 : Forces 15 137 12 [1,6,10,0,0,4,0,9,11,8,0,0,3,2] [] Required := by
  refine priced 9997 [(247,p 0xeba72d4396916b41728e62678c41862083102),(370,p 0xeba72d4396916b41528e62278c41862083102),(124,p 0x3ab96b51120e61a48841842082102),(740,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step15945 : Forces 15 137 12 [1,6,10,0,0,4,0,9,0,8,11,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step15946 : Forces 15 137 12 [1,6,10,0,0,4,0,9,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7059 : Forces 15 137 11 [1,6,10,0,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15941⟩, step15942⟩, True.intro⟩, step15943⟩, True.intro⟩, step15944⟩, True.intro⟩, step15945⟩, step15946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15947 : Forces 15 137 12 [1,6,0,10,0,4,0,9,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15948 : Forces 15 137 12 [1,6,11,10,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step15949 : Forces 15 137 12 [1,6,0,10,11,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step15950 : Forces 15 137 12 [1,6,0,10,0,4,11,9,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(538,p 0xeba72d45cb4a0524e292622394834518828c2),(107,p 0xeba72d45cb4a0524e29262239482c418820c2),(323,p 0xeba62d454a4a04a4e25261e314824418820c2),(322,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step27755 : Forces 15 137 13 [1,6,0,10,0,4,0,9,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step27756 : Forces 15 137 13 [1,6,12,10,0,4,0,9,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step27757 : Forces 15 137 13 [1,6,0,10,12,4,0,9,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x75d396a18b48b5a0a94730839439c834618830c2),(454,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step27758 : Forces 15 137 13 [1,6,0,10,0,4,12,9,11,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step27759 : Forces 15 137 13 [1,6,0,10,0,4,0,9,11,8,12,0,3,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step34885 : Forces 15 137 14 [1,6,0,10,0,4,0,9,11,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step34886 : Forces 15 137 14 [1,6,13,10,0,4,0,9,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step34887 : Forces 15 137 14 [1,6,0,10,13,4,0,9,11,8,0,12,3,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step34888 : Forces 15 137 14 [1,6,0,10,0,4,13,9,11,8,0,12,3,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step34889 : Forces 15 137 14 [1,6,0,10,0,4,0,9,11,8,13,12,3,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step27760 : Forces 15 137 13 [1,6,0,10,0,4,0,9,11,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step34885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34886⟩, True.intro⟩, step34887⟩, True.intro⟩, step34888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15951 : Forces 15 137 12 [1,6,0,10,0,4,0,9,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step27755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27756⟩, True.intro⟩, step27757⟩, True.intro⟩, step27758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27759⟩, step27760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15952 : Forces 15 137 12 [1,6,0,10,0,4,0,9,0,8,11,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0xe9cc58e628b96941528e622394834618830c2),(278,p 0xe9cc58e628b96941528e622394834518828c2),(555,p 0xe9cc58e628b96941324e61e31482c418820c2)] ?_
  decide +kernel

theorem step27761 : Forces 15 137 13 [1,6,0,10,0,4,0,9,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27762 : Forces 15 137 13 [1,6,12,10,0,4,0,9,0,8,0,11,3,2] [] Required := by
  refine priced 11 [(2,p 0x74b5a8a94941120e61a3148),(1,p 0x2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step27763 : Forces 15 137 13 [1,6,0,10,12,4,0,9,0,8,0,11,3,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step27764 : Forces 15 137 13 [1,6,0,10,0,4,12,9,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step34890 : Forces 15 137 14 [1,6,0,10,0,4,0,9,12,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step34891 : Forces 15 137 14 [1,6,13,10,0,4,0,9,12,8,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step34892 : Forces 15 137 14 [1,6,0,10,13,4,0,9,12,8,0,11,3,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step34893 : Forces 15 137 14 [1,6,0,10,0,4,13,9,12,8,0,11,3,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(167,p 0x3a62d42d691e314824418820c2),(833,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step34894 : Forces 15 137 14 [1,6,0,10,0,4,0,9,12,8,13,11,3,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step27765 : Forces 15 137 13 [1,6,0,10,0,4,0,9,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step34890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34891⟩, True.intro⟩, step34892⟩, True.intro⟩, step34893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27766 : Forces 15 137 13 [1,6,0,10,0,4,0,9,0,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15953 : Forces 15 137 12 [1,6,0,10,0,4,0,9,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step27761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27762⟩, True.intro⟩, step27763⟩, True.intro⟩, step27764⟩, True.intro⟩, step27765⟩, True.intro⟩, step27766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7060 : Forces 15 137 11 [1,6,0,10,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15948⟩, True.intro⟩, step15949⟩, True.intro⟩, step15950⟩, True.intro⟩, step15951⟩, True.intro⟩, step15952⟩, step15953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7061 : Forces 15 137 11 [1,6,0,0,10,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x1d74e5a8d96941528e612728f34618830c2),(1,p 0x1d74e5a8b94941324e610728d2c418820c2),(1,p 0xe96b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step7062 : Forces 15 137 11 [1,6,0,0,0,4,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(57,p 0x1d74e5a8e96940b49c5a4c4d144718838c2),(142,p 0x1d74e5a8b96940a49c524c44f34518828c2),(369,p 0x1d74e5a8b94940a49c524c44f34518828c2),(142,p 0x1d74e5a8b94940a49c524c44d24418820c2),(114,p 0x1d74e5a8b94940949c4a4c44d24418820c2),(142,p 0x1d74d5a8b94940949c4a4c44d24418820c2),(57,p 0xeba5ad45ca4a04a4e3cd24418820c2),(312,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step15954 : Forces 15 137 12 [1,6,0,0,0,4,0,9,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step15955 : Forces 15 137 12 [1,6,11,0,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step27767 : Forces 15 137 13 [1,6,0,11,0,4,0,9,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step27768 : Forces 15 137 13 [1,6,12,11,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step27769 : Forces 15 137 13 [1,6,0,11,12,4,0,9,10,8,0,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step27770 : Forces 15 137 13 [1,6,0,11,0,4,12,9,10,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step27771 : Forces 15 137 13 [1,6,0,11,0,4,0,9,10,8,12,0,3,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step34895 : Forces 15 137 14 [1,6,0,11,0,4,0,9,10,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step34896 : Forces 15 137 14 [1,6,13,11,0,4,0,9,10,8,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step34897 : Forces 15 137 14 [1,6,0,11,13,4,0,9,10,8,0,12,3,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step34898 : Forces 15 137 14 [1,6,0,11,0,4,13,9,10,8,0,12,3,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step34899 : Forces 15 137 14 [1,6,0,11,0,4,0,9,10,8,13,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step27772 : Forces 15 137 13 [1,6,0,11,0,4,0,9,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step34895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34896⟩, True.intro⟩, step34897⟩, True.intro⟩, step34898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15956 : Forces 15 137 12 [1,6,0,11,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step27767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27768⟩, True.intro⟩, step27769⟩, True.intro⟩, step27770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27771⟩, step27772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15957 : Forces 15 137 12 [1,6,0,0,11,4,0,9,10,8,0,0,3,2] [] Required := by
  refine priced 137 [(2,p 0xeba72d4396918b41528e612729134618830c2),(6,p 0xeba72d4396918b41528e612728f34618830c2),(2,p 0xeba72d42d6916b41528e612728f34618830c2),(5,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step15958 : Forces 15 137 12 [1,6,0,0,0,4,11,9,10,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step15959 : Forces 15 137 12 [1,6,0,0,0,4,0,9,10,8,11,0,3,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step15960 : Forces 15 137 12 [1,6,0,0,0,4,0,9,10,8,0,11,3,2] [] Required := by
  refine priced 10002 [(521,p 0x74e5a872d231682a51cc4cf34618830c2),(208,p 0x3a72d42d692a49cc3cd24418820c2),(417,p 0x2d6b2239cc3491c318818c2),(417,p 0x2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step7063 : Forces 15 137 11 [1,6,0,0,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15955⟩, step15956⟩, step15957⟩, True.intro⟩, step15958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15959⟩, step15960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7064 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,8,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step15961 : Forces 15 137 12 [1,6,0,0,0,4,0,9,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15962 : Forces 15 137 12 [1,6,11,0,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(645,p 0x74e5a8b94941320e61e68a41842082102),(323,p 0x74c5a8a94941120e61e68841842082102),(1290,p 0x2d6b2a4a503c73986922106),(968,p 0x2d6b12948f1ce61a2108)] ?_
  decide +kernel

theorem step27773 : Forces 15 137 13 [1,6,0,11,0,4,0,9,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27774 : Forces 15 137 13 [1,6,12,11,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 11 [(2,p 0x74b5a8a94941120e61a3148),(1,p 0x2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step27775 : Forces 15 137 13 [1,6,0,11,12,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a92730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(909,p 0x94a439ce)] ?_
  decide +kernel

theorem step27776 : Forces 15 137 13 [1,6,0,11,0,4,12,9,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(230,p 0x3a72d45ca4a0524e292622414834618830c2),(345,p 0x3a72d45ca4a0524e29262239482c418820c2),(804,p 0x3a62d454a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step38296 : Forces 15 137 15 [1,6,0,11,0,4,0,9,12,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step38297 : Forces 15 137 15 [1,6,14,11,0,4,0,9,12,8,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step38298 : Forces 15 137 15 [1,6,0,11,14,4,0,9,12,8,0,10,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step41982 : Forces 15 137 17 [1,6,0,11,0,4,14,9,12,8,0,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41983 : Forces 15 137 17 [1,6,16,11,0,4,14,9,12,8,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step41984 : Forces 15 137 17 [1,6,0,11,16,4,14,9,12,8,0,10,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step41985 : Forces 15 137 17 [1,6,0,11,0,4,14,9,12,8,16,10,3,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step40237 : Forces 15 137 16 [1,6,0,11,0,4,14,9,12,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step41982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41983⟩, True.intro⟩, step41984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38299 : Forces 15 137 15 [1,6,0,11,0,4,14,9,12,8,0,10,3,2] [] Required := by
  refine advance 11 14 ?_ step40237
  decide +kernel

theorem step38300 : Forces 15 137 15 [1,6,0,11,0,4,0,9,12,8,14,10,3,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step34900 : Forces 15 137 14 [1,6,0,11,0,4,0,9,12,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step38296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38297⟩, True.intro⟩, step38298⟩, True.intro⟩, step38299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27777 : Forces 15 137 13 [1,6,0,11,0,4,0,9,12,8,0,10,3,2] [] Required := by
  refine advance 11 13 ?_ step34900
  decide +kernel

theorem step27778 : Forces 15 137 13 [1,6,0,11,0,4,0,9,0,8,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15963 : Forces 15 137 12 [1,6,0,11,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step27773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27774⟩, True.intro⟩, step27775⟩, True.intro⟩, step27776⟩, True.intro⟩, step27777⟩, True.intro⟩, step27778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15964 : Forces 15 137 12 [1,6,0,0,11,4,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step15965 : Forces 15 137 12 [1,6,0,0,0,4,11,9,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

theorem step27779 : Forces 15 137 13 [1,6,0,0,0,4,0,9,11,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27780 : Forces 15 137 13 [1,6,12,0,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step38301 : Forces 15 137 15 [1,6,0,12,0,4,0,9,11,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step38302 : Forces 15 137 15 [1,6,14,12,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step38303 : Forces 15 137 15 [1,6,0,12,14,4,0,9,11,8,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1d396a1cb48b5a0a94730839439c834618830c2),(769,p 0x739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step38304 : Forces 15 137 15 [1,6,0,12,0,4,14,9,11,8,0,10,3,2] [] Required := by
  refine priced 9999 [(400,p 0x74e5a872d2316826414834618830c2),(533,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38305 : Forces 15 137 15 [1,6,0,12,0,4,0,9,11,8,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step34901 : Forces 15 137 14 [1,6,0,12,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step38301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38302⟩, True.intro⟩, step38303⟩, True.intro⟩, step38304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27781 : Forces 15 137 13 [1,6,0,12,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine advance 11 13 ?_ step34901
  decide +kernel

theorem step27782 : Forces 15 137 13 [1,6,0,0,12,4,0,9,11,8,0,10,3,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e614729134618830c2),(666,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step27783 : Forces 15 137 13 [1,6,0,0,0,4,12,9,11,8,0,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad044f34518828c2),(2,p 0x74b5a85ad23cd24418820c2),(2,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step27784 : Forces 15 137 13 [1,6,0,0,0,4,0,9,11,8,12,10,3,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step15966 : Forces 15 137 12 [1,6,0,0,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step27779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27780⟩, step27781⟩, step27782⟩, True.intro⟩, step27783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15967 : Forces 15 137 12 [1,6,0,0,0,4,0,9,0,8,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7065 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step15961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15962⟩, step15963⟩, step15964⟩, True.intro⟩, step15965⟩, True.intro⟩, step15966⟩, True.intro⟩, step15967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2901 : Forces 15 137 10 [1,6,0,0,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7059⟩, step7060⟩, step7061⟩, True.intro⟩, step7062⟩, True.intro⟩, step7063⟩, True.intro⟩, step7064⟩, step7065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2902 : Forces 15 137 10 [1,6,0,0,0,4,0,0,9,8,0,0,3,2] [] Required := by
  refine priced 10000 [(114,p 0x3ae9cb50e5a4baa51cc4d134618830c2),(454,p 0x3ae9cb50e5a4baa51cc44f34618830c2),(114,p 0x3ae98b50b5a4aaa49cc3cd24418820c2),(227,p 0x3ae96b50b5a4aa649cc3cd24418820c2),(114,p 0x1d5cb5a89a239cc34924318818c2),(227,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2903 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,8,9,0,3,2] [] Required := by
  refine priced 10001 [(225,p 0x3a7316398a3acae59cc4d13c618830c2),(451,p 0x3a7316398a32baa49cc44f34518828c2),(270,p 0x3a7316398a2eaa641cc3cd24418820c2),(45,p 0x398c2689e39cc3491c318818c2),(180,p 0x44739c18c6)] ?_
  decide +kernel

theorem step7066 : Forces 15 137 11 [1,6,0,0,0,4,0,0,0,8,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step7067 : Forces 15 137 11 [1,6,10,0,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0xe9cb51755320e61e68a41842082102),(1,p 0x3a5ad45513c73986922106),(5,p 0x5ad65513c73986922106),(1,p 0x16b59544f1ce61a2108)] ?_
  decide +kernel

theorem step7068 : Forces 15 137 11 [1,6,0,10,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0xe9cb51d5d528e622414834618830c2),(527,p 0xe98b51555320e61e314824418820c2),(526,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step7069 : Forces 15 137 11 [1,6,0,0,10,4,0,0,0,8,0,9,3,2] [] Required := by
  refine collision 4 6 11 14 14 ?_
  decide +kernel

theorem step7070 : Forces 15 137 11 [1,6,0,0,0,4,10,0,0,8,0,9,3,2] [] Required := by
  refine collision 5 7 11 14 14 ?_
  decide +kernel

theorem step15968 : Forces 15 137 12 [1,6,0,0,0,4,0,10,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15969 : Forces 15 137 12 [1,6,11,0,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(645,p 0x74e5a8b94941320e61e68a41842082102),(323,p 0x74c5a8a94941120e61e68841842082102),(1290,p 0x2d6b2a4a503c73986922106),(968,p 0x2d6b12948f1ce61a2108)] ?_
  decide +kernel

theorem step34902 : Forces 15 137 14 [1,6,0,11,0,4,0,10,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34903 : Forces 15 137 14 [1,6,13,11,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x74b5a8a94941120e61e3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step34904 : Forces 15 137 14 [1,6,0,11,13,4,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d474b4a0a94730939441c83c618830c2),(416,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step34905 : Forces 15 137 14 [1,6,0,11,0,4,13,10,0,8,0,9,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c418820c2),(666,p 0x1d316a2a525025271e314824418820c2),(1334,p 0x12948529418c6)] ?_
  decide +kernel

theorem step34906 : Forces 15 137 14 [1,6,0,11,0,4,0,10,13,8,0,9,3,2] [] Required := by
  refine priced 10004 [(541,p 0x3a72d4396916b41528e622414834618830c2),(135,p 0x3a72d4396916b41528e622394834618830c2),(135,p 0x1d396a16b49324e61e314824418820c2),(1081,p 0x739c18c6)] ?_
  decide +kernel

theorem step34907 : Forces 15 137 14 [1,6,0,11,0,4,0,10,0,8,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27785 : Forces 15 137 13 [1,6,0,11,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step34902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34903⟩, True.intro⟩, step34904⟩, True.intro⟩, step34905⟩, True.intro⟩, step34906⟩, True.intro⟩, step34907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15970 : Forces 15 137 12 [1,6,0,11,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step27785
  decide +kernel

theorem step15971 : Forces 15 137 12 [1,6,0,0,11,4,0,10,0,8,0,9,3,2] [] Required := by
  refine priced 9999 [(526,p 0x74e5a8e96941528e612729134618830c2),(527,p 0x74b5a8a94941120e60e728d24318818c2),(526,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step15972 : Forces 15 137 12 [1,6,0,0,0,4,11,10,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(135,p 0x74e5a8c96940a49c524c4d13c618830c2),(541,p 0x74e5a8b94940a49c524c44f2c418820c2),(540,p 0x3a62d454a4a04a4e3cd24418820c2),(203,p 0x2d6b2a4a503491c318818c2),(203,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step15973 : Forces 15 137 12 [1,6,0,0,0,4,0,10,11,8,0,9,3,2] [] Required := by
  refine priced 10000 [(450,p 0x74e5a872d239682a51cc4d134618830c2),(181,p 0x3a72d42d692649cc3cd24418820c2),(540,p 0x2d6b2239cc3491c318818c2),(631,p 0x2d6b1e39cc3491c318818c2),(1441,p 0x2108)] ?_
  decide +kernel

theorem step15974 : Forces 15 137 12 [1,6,0,0,0,4,0,10,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7071 : Forces 15 137 11 [1,6,0,0,0,4,0,10,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step15968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15969⟩, step15970⟩, step15971⟩, True.intro⟩, step15972⟩, True.intro⟩, step15973⟩, True.intro⟩, step15974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7072 : Forces 15 137 11 [1,6,0,0,0,4,0,0,10,8,0,9,3,2] [] Required := by
  refine priced 10000 [(179,p 0xe9cb50e5a4baa51cc4d134618830c2),(535,p 0xe9cb50e5a4baa51cc44f34518828c2),(715,p 0xb5ac99e39cc3491c318818c2),(357,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step7073 : Forces 15 137 11 [1,6,0,0,0,4,0,0,0,8,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x32baa49cc44f34518828c2),(2,p 0x2eaa641cc3cd24418820c2),(2,p 0x2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2904 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step7066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7067⟩, step7068⟩, step7069⟩, True.intro⟩, step7070⟩, step7071⟩, step7072⟩, True.intro⟩, step7073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
