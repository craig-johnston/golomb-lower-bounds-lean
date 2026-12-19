import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19894 : Forces 17 181 12 [1,3,0,0,0,6,0,10,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step38883 : Forces 17 181 13 [1,3,11,0,0,6,0,10,0,9,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step38884 : Forces 17 181 13 [1,3,11,12,0,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x86141ac426ad464b4a0b9473111ca40c51862883142),(1,p 0x10ba6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step38885 : Forces 17 181 13 [1,3,11,0,12,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0x86141ac4272d464c4a0b94730939478c41862083102),(151,p 0x86141ac426ad464c4a0b94730939478c41862083102),(152,p 0x86141ac426ad464c4a0a94730939478c41862083102),(303,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(151,p 0x426b5a2d6b12948739c2108),(455,p 0xf9ad68b5ac39ce)] ?_
  decide +kernel

theorem step61466 : Forces 17 181 14 [1,3,11,0,0,6,12,10,0,9,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step61467 : Forces 17 181 14 [1,3,11,13,0,6,12,10,0,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step61468 : Forces 17 181 14 [1,3,11,0,13,6,12,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(129,p 0x430a0d621396a3662502d2714930a49488e41872083902),(48,p 0x430a0d621396a3662502d2714930949478e41862083102),(162,p 0x430a0d621356a3262502d2714930949478c41862083102),(48,p 0x430a0d621356a326250292714930949478c41862083102),(16,p 0x430a0d61d356a325a50292714930949478c41862083102),(307,p 0x218506b0e9ab5192d2814938949878c41862083102),(16,p 0x218506b0d9ab5192d2814938949878c41862083102),(903,p 0xf9ad68b5ac4a52)] ?_
  decide +kernel

theorem step61469 : Forces 17 181 14 [1,3,11,0,0,6,12,10,13,9,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step61470 : Forces 17 181 14 [1,3,11,0,0,6,12,10,0,9,13,8,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step61471 : Forces 17 181 14 [1,3,11,0,0,6,12,10,0,9,0,8,13,0,5,2] [] Required := by
  refine priced 10000 [(194,p 0x42839a41cc4282d46cd4a0624e2d262689041872083902),(291,p 0x42839a41cc3a6ad464b4a0524e29262278c41862083102),(292,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(194,p 0x2141cd1ee61b316a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step61472 : Forces 17 181 14 [1,3,11,0,0,6,12,10,0,9,0,8,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 18 ?_
  decide +kernel

theorem step38886 : Forces 17 181 13 [1,3,11,0,0,6,12,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61467⟩, step61468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61469⟩, True.intro⟩, step61470⟩, True.intro⟩, step61471⟩, step61472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38887 : Forces 17 181 13 [1,3,11,0,0,6,0,10,12,9,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(227,p 0x86141ac366ad4316916b41528e62268c41852082902),(227,p 0x86141ac3662d42d6916b41524e61e68a41842082102),(76,p 0x4309ad619316a16b49320e61e58841842082102),(303,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step38888 : Forces 17 181 13 [1,3,11,0,0,6,0,10,0,9,12,8,0,0,5,2] [] Required := by
  refine priced 10008 [(36,p 0x86141ac20d5906a8d9894192ce62689041882084102),(127,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(313,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(128,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(64,p 0x86141ac1cd58d6a8c98941528e62278c41862083102),(206,p 0x2174d6b0a92941120e61a48841842082102),(248,p 0x2135ad1494911ce61a2108)] ?_
  decide +kernel

theorem step38889 : Forces 17 181 13 [1,3,11,0,0,6,0,10,0,9,0,8,12,0,5,2] [] Required := by
  refine priced 10004 [(118,p 0x85073483988505a8d9a94172ce62a88e41872083902),(176,p 0x85073483987cd5a8c96941528e62278c41862083102),(412,p 0x850734839874d5a8c96941528e62268c41852082902),(59,p 0x85073483986cd5a8b94941524e62268a41842082102),(235,p 0x85073473986cc5a8a94941120e61e58841842082102)] ?_
  decide +kernel

theorem step61473 : Forces 17 181 14 [1,3,11,0,0,6,0,10,0,9,0,8,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step61474 : Forces 17 181 14 [1,3,11,13,0,6,0,10,0,9,0,8,0,12,5,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step61475 : Forces 17 181 14 [1,3,11,0,13,6,0,10,0,9,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 13 16 19 ?_
  decide +kernel

theorem step61476 : Forces 17 181 14 [1,3,11,0,0,6,13,10,0,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step61477 : Forces 17 181 14 [1,3,11,0,0,6,0,10,13,9,0,8,0,12,5,2] [] Required := by
  refine priced 10001 [(641,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(385,p 0x74d6b0c96b51120e61a48841842082102),(512,p 0x74d6b0c96b5111ce61a2108),(257,p 0x35ad16b58f1ce61a2108)] ?_
  decide +kernel

theorem step61478 : Forces 17 181 14 [1,3,11,0,0,6,0,10,0,9,13,8,0,12,5,2] [] Required := by
  refine priced 10002 [(72,p 0x2141ac20d5906a8d98941728e62678c41862083102),(73,p 0x2141ac20d58e6a8c98941728e62278c41862083102),(362,p 0x2141ac20d58e6a8c98941528e62278c41862083102),(73,p 0x2141ac20d58d6a8c98941528e62278c41862083102),(362,p 0x74d6b0a94941120e61a58841842082102),(652,p 0x35ad1494911ce61a2108)] ?_
  decide +kernel

theorem step61479 : Forces 17 181 14 [1,3,11,0,0,6,0,10,0,9,0,8,13,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step38890 : Forces 17 181 13 [1,3,11,0,0,6,0,10,0,9,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step61473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61474⟩, step61475⟩, True.intro⟩, step61476⟩, True.intro⟩, step61477⟩, True.intro⟩, step61478⟩, True.intro⟩, step61479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19895 : Forces 17 181 12 [1,3,11,0,0,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38884⟩, step38885⟩, True.intro⟩, step38886⟩, True.intro⟩, step38887⟩, True.intro⟩, step38888⟩, True.intro⟩, step38889⟩, step38890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19896 : Forces 17 181 12 [1,3,0,11,0,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x10c2835884e5a8c98941728e622414834618830c2),(239,p 0x10c2835874d5a8c98941528e622414834618830c2),(158,p 0x10c2735864c5a8b94941320e61e314824418820c2),(238,p 0x10c2735864c5a8b94941320e61a314824418820c2),(80,p 0x10be6b5864c5a8a94941120e61a294824418820c2),(79,p 0x10ba6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step19897 : Forces 17 181 12 [1,3,0,0,11,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(110,p 0x10c2835884d5a8c98941728e61272913c618830c2),(368,p 0x10c2835884d5a8c98941728e612728f34618830c2),(91,p 0x10c2835884d5a8c96941728e612728f34618830c2),(19,p 0x10c2835884d5a8c96941528e612728f34618830c2),(92,p 0x10c2835884d5a8c96941528e610728f34618830c2),(91,p 0x10c283586cc5a8a94941324e610728d2c418820c2),(37,p 0x2135ad16b5894a488e73091c318818c2),(266,p 0x84d6b45ad625290e73891c318818c2),(37,p 0x2135ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step38891 : Forces 17 181 13 [1,3,0,0,0,6,11,10,0,9,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step38892 : Forces 17 181 13 [1,3,12,0,0,6,11,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 164 [(3,p 0x86141ac4282d46cc4a0624e2d262a89041872083902),(2,p 0x86141ac4282d46cc4a0624e2d262a88e41872083902),(2,p 0x86141ac3a6ad464b4a0524e29262278c41862083102),(8,p 0x4309cd619316a2a525025271e58841842082102),(1,p 0x2174d6b0c96b51525281a48841842082102),(3,p 0x85b35ac325ad45494a06922106)] ?_
  decide +kernel

theorem step38893 : Forces 17 181 13 [1,3,0,12,0,6,11,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(106,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(40,p 0x86141ac4272d464c4a05a4e292622414834618830c2),(40,p 0x86141ac3a6ad464b4a0524e292622414834618830c2),(545,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(40,p 0x86141ac366ad464b4a0524e292622394834518828c2),(266,p 0x85d35ac3262d45494a0314a24418820c2)] ?_
  decide +kernel

theorem step38894 : Forces 17 181 13 [1,3,0,0,12,6,11,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac426ad464c4a05a4e292612928f34618830c2),(1,p 0x430a0d61d356a325a50292712930f34518828c2),(1,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step38895 : Forces 17 181 13 [1,3,0,0,0,6,11,10,12,9,0,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step38896 : Forces 17 181 13 [1,3,0,0,0,6,11,10,0,9,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step38897 : Forces 17 181 13 [1,3,0,0,0,6,11,10,0,9,0,8,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073483987cd5a8c96940a49c524c44f34518828c2)] ?_
  decide +kernel

theorem step38898 : Forces 17 181 13 [1,3,0,0,0,6,11,10,0,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 13 15 17 ?_
  decide +kernel

theorem step19898 : Forces 17 181 12 [1,3,0,0,0,6,11,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38892⟩, step38893⟩, step38894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38895⟩, True.intro⟩, step38896⟩, True.intro⟩, step38897⟩, step38898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19899 : Forces 17 181 12 [1,3,0,0,0,6,0,10,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(208,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(313,p 0x10c2835874d5a862d231682a51cc44f34618830c2),(104,p 0x10c283586cc5a862d22d682a51cc44d2c518828c2),(313,p 0x10c283586cc5a862d22d682a49cc3cd2c418820c2),(104,p 0x109ad6992d6a2239cc3491c318818c2),(312,p 0xe73818c6)] ?_
  decide +kernel

theorem step19900 : Forces 17 181 12 [1,3,0,0,0,6,0,10,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 9998 [(103,p 0x10c2835841ab20d51b35283259cc4d13c618830c2),(257,p 0x10c2835841ab1cd51931282e59cc4513c618830c2),(103,p 0x10c2835841ab1cd51931282e59cc44f34618830c2),(103,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(102,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(52,p 0x109ad69525282241cc34924418820c2),(385,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step19901 : Forces 17 181 12 [1,3,0,0,0,6,0,10,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(3,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(1,p 0x10a0e690730d9ab51729282649cc3cb24418820c2)] ?_
  decide +kernel

theorem step38899 : Forces 17 181 13 [1,3,0,0,0,6,0,10,0,9,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step38900 : Forces 17 181 13 [1,3,12,0,0,6,0,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step38901 : Forces 17 181 13 [1,3,0,12,0,6,0,10,0,9,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(333,p 0x42835884e5a8c98941728e622414834618830c2),(167,p 0x42835874d5a8c98941528e622414834618830c2),(500,p 0x42735864c5a8b94941320e61e314824418820c2),(167,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step38902 : Forces 17 181 13 [1,3,0,0,12,6,0,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step38903 : Forces 17 181 13 [1,3,0,0,0,6,12,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step38904 : Forces 17 181 13 [1,3,0,0,0,6,0,10,12,9,0,8,0,11,5,2] [] Required := by
  refine priced 1000003 [(5848,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52632,p 0x42835874d5a862d231682a51cc44f34618830c2),(35087,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(5848,p 0x1ad6992d6a2239cc3491c318818c2),(8772,p 0x1ad6992d6a1e39cc3491c318818c2),(14620,p 0x6b5a2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step38905 : Forces 17 181 13 [1,3,0,0,0,6,0,10,0,9,12,8,0,11,5,2] [] Required := by
  refine priced 5002 [(345,p 0x42835841ab1cd51931282e51cc45134618830c2),(172,p 0x1ad69525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step38906 : Forces 17 181 13 [1,3,0,0,0,6,0,10,0,9,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step19902 : Forces 17 181 12 [1,3,0,0,0,6,0,10,0,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step38899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38900⟩, step38901⟩, step38902⟩, True.intro⟩, step38903⟩, True.intro⟩, step38904⟩, True.intro⟩, step38905⟩, True.intro⟩, step38906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8258 : Forces 17 181 11 [1,3,0,0,0,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19895⟩, step19896⟩, step19897⟩, True.intro⟩, step19898⟩, True.intro⟩, step19899⟩, True.intro⟩, step19900⟩, True.intro⟩, step19901⟩, step19902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19903 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x218506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x218506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x2184d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x426b5a64b5a88a239cc3491c318818c2),(2,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38907 : Forces 17 181 13 [1,3,11,0,0,6,0,0,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step38908 : Forces 17 181 13 [1,3,11,12,0,6,0,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step38909 : Forces 17 181 13 [1,3,11,0,12,6,0,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(41,p 0x86141ac426ad4356932b94730a39478c41862083102),(187,p 0x86141ac426ad4356932b94730939478c41862083102),(228,p 0x86141ac3e6ad435692ea94730939478c41862083102),(229,p 0x86141ac3e6ad431692ea94730939478c41862083102),(41,p 0x86141ac366ad431692ea94730939478c41862083102),(62,p 0x216cd6b0c96b5114473982108),(104,p 0x84d6b4c96b5114473982108),(62,p 0x2135ad16b5913c73982108),(332,p 0x84d6b45ad644739c2108),(63,p 0x426b5a2d6b2239ce)] ?_
  decide +kernel

theorem step61480 : Forces 17 181 14 [1,3,11,0,0,6,12,0,10,9,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step61481 : Forces 17 181 14 [1,3,11,13,0,6,12,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(111,p 0x430a0d61d356a18b49729071483111ca40c51862883142),(556,p 0x430a0d61d356a18b497290714830f1ca40c51862882942),(111,p 0x430a0d61b356a18b497290714830f1ca40c51862882942),(444,p 0x10b66b5864b5a89908388418314a),(334,p 0x216cd6b0c96b508420294a)] ?_
  decide +kernel

theorem step61482 : Forces 17 181 14 [1,3,11,0,13,6,12,0,10,9,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61483 : Forces 17 181 14 [1,3,11,0,0,6,12,13,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d22d682278c41852082902),(769,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step61484 : Forces 17 181 14 [1,3,11,0,0,6,12,0,10,9,13,8,0,0,5,2] [] Required := by
  refine priced 9997 [(381,p 0x430a0d6106ac735435a9325a0e2d062678e41862083102),(190,p 0x218506b0735635aa2e520e29062278c41862083102),(96,p 0x86135ac2a420e21061e58841842082102),(285,p 0x86135ac2a420e21061a58841842082102),(286,p 0x426b5a21081a2108)] ?_
  decide +kernel

theorem step61485 : Forces 17 181 14 [1,3,11,0,0,6,12,0,10,9,0,8,13,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x42839a41cc3a6ad435692e520e29062278c41852082902),(217,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step61486 : Forces 17 181 14 [1,3,11,0,0,6,12,0,10,9,0,8,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 18 ?_
  decide +kernel

theorem step38910 : Forces 17 181 13 [1,3,11,0,0,6,12,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61481⟩, step61482⟩, True.intro⟩, True.intro⟩, step61483⟩, True.intro⟩, True.intro⟩, step61484⟩, True.intro⟩, step61485⟩, step61486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38911 : Forces 17 181 13 [1,3,11,0,0,6,0,12,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(227,p 0x86141ac366ad4316916b41528e62268c41852082902),(227,p 0x86141ac3662d42d6916b41524e61e68a41842082102),(76,p 0x4309ad619316a16b49320e61e58841842082102),(303,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step38912 : Forces 17 181 13 [1,3,11,0,0,6,0,0,10,9,12,8,0,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x86141ac20d5906a8735265930e62688e41872083902),(436,p 0x86141ac20d58d6a86b5265728e62278e41862083102),(88,p 0x10b66b584d11ce61a48841842082102),(567,p 0x109ad6911ce7162108)] ?_
  decide +kernel

theorem step38913 : Forces 17 181 13 [1,3,11,0,0,6,0,0,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 10003 [(325,p 0x850734839884e5a86ad25d528e62278c41862083102),(415,p 0x85073483986cd5a862d25d528e62268c41852082902),(59,p 0x85073483986cd5a862d255524e62268a41852082902),(89,p 0x85073483986cd5a862d255524e62268a41842082102),(59,p 0x85073483986cd5a862d255524e61e68a41842082102),(59,p 0x107385ad644f1ce61a2108),(355,p 0x39ce)] ?_
  decide +kernel

theorem step38914 : Forces 17 181 13 [1,3,11,0,0,6,0,0,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step19904 : Forces 17 181 12 [1,3,11,0,0,6,0,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38908⟩, step38909⟩, True.intro⟩, step38910⟩, step38911⟩, True.intro⟩, True.intro⟩, step38912⟩, True.intro⟩, step38913⟩, step38914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19905 : Forces 17 181 12 [1,3,0,11,0,6,0,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10c2835874d5a862d265528e622394834618830c2),(555,p 0x10c273586cc5a862d255320e61e314824418820c2),(556,p 0xe73839ce)] ?_
  decide +kernel

theorem step19906 : Forces 17 181 12 [1,3,0,0,11,6,0,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x10c2835884d5a86ad265728e614728f3c618830c2),(1,p 0x10c2835884d5a862d25d528e612728f34618830c2),(1,p 0x109ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step38915 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41c520c4cf34618830c2),(4,p 0x10c2835884d5a862d25cb41c520c44f34618830c2),(12,p 0x10c2835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x10c26b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x109ad6992d6a22420e3491c318818c2),(2,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61487 : Forces 17 181 14 [1,3,12,0,0,6,11,0,10,9,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step61488 : Forces 17 181 14 [1,3,12,13,0,6,11,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(111,p 0x430a0d61d356a18b49729071483111ca40c51862883142),(556,p 0x430a0d61d356a18b497290714830f1ca40c51862882942),(111,p 0x430a0d61b356a18b497290714830f1ca40c51862882942),(444,p 0x10b66b5864b5a89908388418314a),(334,p 0x216cd6b0c96b508420294a)] ?_
  decide +kernel

theorem step61489 : Forces 17 181 14 [1,3,12,0,13,6,11,0,10,9,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61490 : Forces 17 181 14 [1,3,12,0,0,6,11,13,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step61491 : Forces 17 181 14 [1,3,12,0,0,6,11,0,10,9,13,8,0,0,5,2] [] Required := by
  refine priced 9997 [(381,p 0x430a0d6106ac735435a9325a0e2d062678e41862083102),(190,p 0x218506b0735635aa2e520e29062278c41862083102),(96,p 0x86135ac2a420e21061e58841842082102),(285,p 0x86135ac2a420e21061a58841842082102),(286,p 0x426b5a21081a2108)] ?_
  decide +kernel

theorem step61492 : Forces 17 181 14 [1,3,12,0,0,6,11,0,10,9,0,8,13,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x42839a41cc3a6ad435692e520e29062278c41852082902),(217,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step61493 : Forces 17 181 14 [1,3,12,0,0,6,11,0,10,9,0,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step38916 : Forces 17 181 13 [1,3,12,0,0,6,11,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61488⟩, step61489⟩, True.intro⟩, True.intro⟩, step61490⟩, True.intro⟩, True.intro⟩, step61491⟩, True.intro⟩, step61492⟩, step61493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38917 : Forces 17 181 13 [1,3,0,12,0,6,11,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0x86141ac4282d4356932620e2d062641483c718838c2),(625,p 0x86141ac366ad431692e520e29061e394834518828c2),(209,p 0x109ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step38918 : Forces 17 181 13 [1,3,0,0,12,6,11,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac426ad43169325a0e290612828f34618830c2),(1,p 0x86141ac3a6ad431692e520e250610828f34518828c2),(1,p 0x426b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step38919 : Forces 17 181 13 [1,3,0,0,0,6,11,12,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step38920 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,9,12,8,0,0,5,2] [] Required := by
  refine priced 10000 [(339,p 0x86141ac20d58e6a86b5264b41c5a0c4cf3c618830c2),(339,p 0x430a0d6106ac6b5464b41c520c44f34618830c2),(508,p 0x84d6b442102c91c318818c2)] ?_
  decide +kernel

theorem step38921 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x850734839884d5a862d264b41c520c4cf34618830c2),(5,p 0x850734839874d5a862d25ca41c4a0c44f34518828c2),(2,p 0x85073483986cd5a862d254a41c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step38922 : Forces 17 181 13 [1,3,0,0,0,6,11,0,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step19907 : Forces 17 181 12 [1,3,0,0,0,6,11,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38916⟩, step38917⟩, step38918⟩, True.intro⟩, True.intro⟩, step38919⟩, True.intro⟩, True.intro⟩, step38920⟩, True.intro⟩, step38921⟩, step38922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19908 : Forces 17 181 12 [1,3,0,0,0,6,0,11,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(208,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(313,p 0x10c2835874d5a862d231682a51cc44f34618830c2),(104,p 0x10c283586cc5a862d22d682a51cc44d2c518828c2),(313,p 0x10c283586cc5a862d22d682a49cc3cd2c418820c2),(104,p 0x109ad6992d6a2239cc3491c318818c2),(312,p 0xe73818c6)] ?_
  decide +kernel

theorem step19909 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step19910 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step38923 : Forces 17 181 13 [1,3,0,0,0,6,0,0,10,9,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38924 : Forces 17 181 13 [1,3,12,0,0,6,0,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step38925 : Forces 17 181 13 [1,3,0,12,0,6,0,0,10,9,0,8,0,11,5,2] [] Required := by
  refine priced 1000003 [(7752,p 0x4283588505a872d26592ce62a41483c718838c2),(15504,p 0x4283587cd5a862d265528e622394834618830c2),(23256,p 0x42835874d5a862d25d528e622394834618830c2),(69767,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step38926 : Forces 17 181 13 [1,3,0,0,12,6,0,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step38927 : Forces 17 181 13 [1,3,0,0,0,6,12,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step38928 : Forces 17 181 13 [1,3,0,0,0,6,0,12,10,9,0,8,0,11,5,2] [] Required := by
  refine priced 1000003 [(5848,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52632,p 0x42835874d5a862d231682a51cc44f34618830c2),(35087,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(5848,p 0x1ad6992d6a2239cc3491c318818c2),(8772,p 0x1ad6992d6a1e39cc3491c318818c2),(14620,p 0x6b5a2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step38929 : Forces 17 181 13 [1,3,0,0,0,6,0,0,10,9,12,8,0,11,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step38930 : Forces 17 181 13 [1,3,0,0,0,6,0,0,10,9,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19911 : Forces 17 181 12 [1,3,0,0,0,6,0,0,10,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step38923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38924⟩, step38925⟩, step38926⟩, True.intro⟩, step38927⟩, step38928⟩, True.intro⟩, True.intro⟩, step38929⟩, True.intro⟩, step38930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8259 : Forces 17 181 11 [1,3,0,0,0,6,0,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19904⟩, step19905⟩, step19906⟩, True.intro⟩, step19907⟩, step19908⟩, True.intro⟩, True.intro⟩, step19909⟩, True.intro⟩, step19910⟩, step19911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8260 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 909 [(12,p 0x218506b0835641aa36cb261cc4d13c718838c2),(18,p 0x218506b0835639aa32cae59cc44f34618830c2),(6,p 0x218506b0835635aa32cae51cc44f34618830c2),(20,p 0x218506b0835635aa32bae51cc44f34618830c2),(6,p 0x218506b07b5635aa32bae51cc44f34618830c2),(4,p 0x85b35ac2e9a241cc34924418820c2),(35,p 0x84d6b49a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8261 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 10004 [(60,p 0x2141cd20e621416a36db259cc5513c718838c2),(21,p 0x2141cd20e621396a36caa51cc4cf34618830c2),(88,p 0x2141cd20e61d356a32baa51cc44f34518828c2),(589,p 0x2141cd20e61d356a32baa49cc44f34518828c2),(38,p 0x2141cd20e61b356a32baa49cc44d2c518828c2),(29,p 0x2141cd20e61b356a32aaa49cc44d24418820c2),(21,p 0x2141cd20e61b356a2eaaa49cc44d24418820c2),(28,p 0x2141cd20e61b356a2eaaa49cc3cd24418820c2),(63,p 0x2141cd20e61b356a2eaa641cc3c924418820c2),(50,p 0x2141cd20e61b316a2eaa641cc3c924418820c2)] ?_
  decide +kernel

end Pure17L181
