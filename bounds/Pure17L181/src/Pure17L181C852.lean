import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3851 : Forces 17 181 10 [1,3,0,9,0,0,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(432,p 0x430a0d6216d931282eaa2414834618830c2),(4,p 0x430a0d61d6d931282aaa2394834618830c2),(13,p 0x430a0d61d6d92d282a9a2394834518828c2),(230,p 0x430a0d61d6592d282a9a239482c518828c2),(41,p 0x430a0d61b6592d282a99e31482c518828c2),(198,p 0x4309cd61965529282689a314824418820c2),(82,p 0x42e9ad619655252822896294824418820c2),(4,p 0x42e9ad6195d5252822896294824418820c2),(82,p 0x109ad6995d5252822796294824418820c2)] ?_
  decide +kernel

theorem step3852 : Forces 17 181 10 [1,3,0,0,9,0,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10006 [(303,p 0x430a0d62175931282ea92629134618830c2),(51,p 0x430a0d6216d931282ea92629134618830c2),(101,p 0x430a0d6216d931282ea92628f34618830c2),(50,p 0x430a0d61b6d92d282a990628d2c518828c2),(253,p 0x430a0d61b6592d282a890628d2c518828c2),(101,p 0x430a0d61b65729282a890628d2c518828c2),(101,p 0x426b5a65525292268c62891c318818c2),(50,p 0x839c5d5252922318c1c318818c2),(152,p 0x739c294a1e318c1c318818c2)] ?_
  decide +kernel

theorem step11183 : Forces 17 181 11 [1,3,0,0,0,9,0,8,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d6216d931282e51cc4cf34618830c2),(4,p 0x430a0d6216d92d282e51cc44f34618830c2),(12,p 0x430a0d61d6d92d282a49cc44f34518828c2),(8,p 0x4309ad61965729282641cc3cb24418820c2),(4,p 0x426b5a65729292239cc3491c318818c2),(2,p 0x109ad6975494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step27812 : Forces 17 181 12 [1,3,10,0,0,9,0,8,0,0,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6c98941728e62678c41862083102),(4,p 0x218506b10b6c96941728e62278c41862083102),(12,p 0x218506b0eb6c96941524e62278c41852082902),(8,p 0x2184d6b0cb2b94941320e61e58841842082102),(4,p 0x2135ad32b9494911ce61a2108),(2,p 0x84d6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step27813 : Forces 17 181 12 [1,3,10,11,0,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835875b64b4a0a9273111ca40c51852882942),(769,p 0x85b35ac32baa4a50447398314a)] ?_
  decide +kernel

theorem step27814 : Forces 17 181 12 [1,3,10,0,11,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(599,p 0x10c2835885b64c4a0b94730939478c41862083102),(60,p 0x10c2835875b64a4a0a92730839478c41862083102),(119,p 0x10c283586d954a4a0992730839468a41852082902),(120,p 0x216cd6b0caa4a524473982108),(240,p 0x2135ad2ea92948739c2108),(60,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step50755 : Forces 17 181 13 [1,3,10,0,0,9,11,8,0,0,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835885b64c4a05a4e29262678c41862083102),(4,p 0x10c2835885b64b4a05a4e29262278c41862083102),(12,p 0x10c2835875b64b4a0524e25262278c41852082902),(8,p 0x86135ac32cae525025271e58841842082102),(4,p 0x426b5a65729291a2108),(2,p 0x426b5a5d52529162108)] ?_
  decide +kernel

theorem step50756 : Forces 17 181 13 [1,3,10,12,0,9,11,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3adb25a5029271293111ca40c51852882942),(769,p 0x10b66b586575494a0314a)] ?_
  decide +kernel

theorem step50757 : Forces 17 181 13 [1,3,10,0,12,9,11,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac42db262502d2714930949478c41862083102),(1,p 0x430a0d61d6d92d2814938949878c41852082902),(1,p 0x109ad6975494a42108)] ?_
  decide +kernel

theorem step50758 : Forces 17 181 13 [1,3,10,0,0,9,11,8,12,0,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step106359 : Forces 17 181 16 [1,3,10,0,0,9,11,8,0,12,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106360 : Forces 17 181 16 [1,3,10,15,0,9,11,8,0,12,0,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step106361 : Forces 17 181 16 [1,3,10,0,15,9,11,8,0,12,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x430a0d621356a3262502d2714930949478c41862083102),(357,p 0x430a0d61d356a325a50292714930949478c41862083102),(715,p 0x85b35ac18b5894a42108)] ?_
  decide +kernel

theorem step106362 : Forces 17 181 16 [1,3,10,0,0,9,11,8,15,12,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106363 : Forces 17 181 16 [1,3,10,0,0,9,11,8,0,12,15,6,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x430a0d6106ac73546cc4a0624e29262688e41872083902),(268,p 0x430a0d60d6ac6b5464b4a0524e25262268a41852082902),(179,p 0x42d9ad61525281a48841842082102),(267,p 0x42d9ad6132528162108),(536,p 0x10b66b582529162108)] ?_
  decide +kernel

theorem step106364 : Forces 17 181 16 [1,3,10,0,0,9,11,8,0,12,0,6,15,0,5,2] [] Required := by
  refine priced 9999 [(141,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(70,p 0x42839a41cc4282d46cc4a0624e29262688e41872083902),(564,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(211,p 0x2141cd1ce61b316a2a525025271e58841842082102),(70,p 0x84e734c98b51525281a48841842082102)] ?_
  decide +kernel

theorem step106365 : Forces 17 181 16 [1,3,10,0,0,9,11,8,0,12,0,6,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step86088 : Forces 17 181 15 [1,3,10,0,0,9,11,8,0,12,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106360⟩, step106361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106362⟩, True.intro⟩, step106363⟩, True.intro⟩, step106364⟩, step106365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70138 : Forces 17 181 14 [1,3,10,0,0,9,11,8,0,12,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86088
  decide +kernel

theorem step50759 : Forces 17 181 13 [1,3,10,0,0,9,11,8,0,12,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70138
  decide +kernel

theorem step50760 : Forces 17 181 13 [1,3,10,0,0,9,11,8,0,0,12,6,0,0,5,2] [] Required := by
  refine priced 10002 [(91,p 0x86141ac20d5a16cd4a0624e31262688e41872083902),(227,p 0x86141ac20d59b64c4a05a4e29262678c41862083102),(364,p 0x86141ac20d59b64b4a05a4e29262278c41862083102),(45,p 0x10b66b5865525281648841842082102),(409,p 0x109ad6952529162108),(182,p 0x3a6b5a5494a42108)] ?_
  decide +kernel

theorem step50761 : Forces 17 181 13 [1,3,10,0,0,9,11,8,0,0,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(315,p 0x850734839885b64c4a05a4e29262678c41862083102),(472,p 0x850734839875b64b4a0524e25262278c41852082902),(158,p 0x42839a3dcc36caa525025271a48841842082102),(79,p 0x839c5d52529162108),(315,p 0x5294)] ?_
  decide +kernel

theorem step50762 : Forces 17 181 13 [1,3,10,0,0,9,11,8,0,0,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step27815 : Forces 17 181 12 [1,3,10,0,0,9,11,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50756⟩, step50757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50758⟩, step50759⟩, step50760⟩, True.intro⟩, step50761⟩, step50762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27816 : Forces 17 181 12 [1,3,10,0,0,9,0,8,11,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(328,p 0x10c2835885b314918a41728e62678c41862083102),(164,p 0x10c283587db314918a41528e62278c41862083102),(164,p 0x10c2835875b314918a41528e62268c41862083102),(164,p 0x10c27358659294914a41320e61a48841842082102),(491,p 0x216cd6b0caa52924473986922106)] ?_
  decide +kernel

theorem step50763 : Forces 17 181 13 [1,3,10,0,0,9,0,8,0,11,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step50764 : Forces 17 181 13 [1,3,10,12,0,9,0,8,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step50765 : Forces 17 181 13 [1,3,10,0,12,9,0,8,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step106366 : Forces 17 181 16 [1,3,10,0,0,9,12,8,0,11,0,6,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step106367 : Forces 17 181 16 [1,3,10,15,0,9,12,8,0,11,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step106368 : Forces 17 181 16 [1,3,10,0,15,9,12,8,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x430a0d621356a3262502d2714930949478c41862083102),(357,p 0x430a0d61d356a325a50292714930949478c41862083102),(715,p 0x85b35ac18b5894a42108)] ?_
  decide +kernel

theorem step106369 : Forces 17 181 16 [1,3,10,0,0,9,12,8,15,11,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0e9ab50c5a462d02d672278c41862083102),(2,p 0x10c283586cd5a862d22d682268a41852082902),(1,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step106370 : Forces 17 181 16 [1,3,10,0,0,9,12,8,0,11,15,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step106371 : Forces 17 181 16 [1,3,10,0,0,9,12,8,0,11,0,6,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step106372 : Forces 17 181 16 [1,3,10,0,0,9,12,8,0,11,0,6,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step86089 : Forces 17 181 15 [1,3,10,0,0,9,12,8,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step106366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106367⟩, step106368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106369⟩, True.intro⟩, step106370⟩, True.intro⟩, step106371⟩, step106372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70139 : Forces 17 181 14 [1,3,10,0,0,9,12,8,0,11,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step86089
  decide +kernel

theorem step50766 : Forces 17 181 13 [1,3,10,0,0,9,12,8,0,11,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step70139
  decide +kernel

theorem step50767 : Forces 17 181 13 [1,3,10,0,0,9,0,8,12,11,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step50768 : Forces 17 181 13 [1,3,10,0,0,9,0,8,0,11,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step50769 : Forces 17 181 13 [1,3,10,0,0,9,0,8,0,11,0,6,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x850734839874d5a8c96941524e62278c41852082902),(1,p 0x850734839874d5a8c96941524e62268a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step106373 : Forces 17 181 16 [1,3,10,0,0,9,0,8,0,11,0,6,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step106374 : Forces 17 181 16 [1,3,10,15,0,9,0,8,0,11,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step106375 : Forces 17 181 16 [1,3,10,0,15,9,0,8,0,11,0,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a94730939478c41862083102)] ?_
  decide +kernel

theorem step133978 : Forces 17 181 17 [1,3,10,0,0,9,15,8,0,11,0,6,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step133979 : Forces 17 181 17 [1,3,10,16,0,9,15,8,0,11,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step172837 : Forces 17 181 19 [1,3,10,0,16,9,15,8,0,11,0,6,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step172838 : Forces 17 181 19 [1,3,10,18,16,9,15,8,0,11,0,6,0,12,5,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step177876 : Forces 17 181 21 [1,3,10,0,16,9,15,8,18,11,0,6,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step177877 : Forces 17 181 21 [1,3,10,20,16,9,15,8,18,11,0,6,0,12,5,2] [] Required := by
  refine collision 0 5 5 9 50 ?_
  decide +kernel

theorem step177878 : Forces 17 181 21 [1,3,10,0,16,9,15,8,18,11,20,6,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step177879 : Forces 17 181 21 [1,3,10,0,16,9,15,8,18,11,0,6,20,12,5,2] [] Required := by
  refine collision 7 10 12 15 37 ?_
  decide +kernel

theorem step177043 : Forces 17 181 20 [1,3,10,0,16,9,15,8,18,11,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step177876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177878⟩, True.intro⟩, step177879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172839 : Forces 17 181 19 [1,3,10,0,16,9,15,8,18,11,0,6,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step177043
  decide +kernel

theorem step172840 : Forces 17 181 19 [1,3,10,0,16,9,15,8,0,11,18,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step172841 : Forces 17 181 19 [1,3,10,0,16,9,15,8,0,11,0,6,18,12,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step158964 : Forces 17 181 18 [1,3,10,0,16,9,15,8,0,11,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step172837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172839⟩, True.intro⟩, step172840⟩, True.intro⟩, step172841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133980 : Forces 17 181 17 [1,3,10,0,16,9,15,8,0,11,0,6,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step158964
  decide +kernel

theorem step133981 : Forces 17 181 17 [1,3,10,0,0,9,15,8,16,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step133982 : Forces 17 181 17 [1,3,10,0,0,9,15,8,0,11,16,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step133983 : Forces 17 181 17 [1,3,10,0,0,9,15,8,0,11,0,6,16,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b316a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step106376 : Forces 17 181 16 [1,3,10,0,0,9,15,8,0,11,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step133978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133979⟩, step133980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133981⟩, True.intro⟩, step133982⟩, True.intro⟩, step133983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106377 : Forces 17 181 16 [1,3,10,0,0,9,0,8,15,11,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(110,p 0x2141ac3e6ad4316918b41528e62268c41862083102),(549,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(110,p 0x84e6b0c98b51320e61a58841842082102),(220,p 0x74d6b0c98b51120e61a48841842082102),(659,p 0x1b35ac18b5911ce61a2108)] ?_
  decide +kernel

theorem step106378 : Forces 17 181 16 [1,3,10,0,0,9,0,8,0,11,15,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step106379 : Forces 17 181 16 [1,3,10,0,0,9,0,8,0,11,0,6,15,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step86090 : Forces 17 181 15 [1,3,10,0,0,9,0,8,0,11,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step106373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106374⟩, step106375⟩, True.intro⟩, step106376⟩, True.intro⟩, step106377⟩, True.intro⟩, step106378⟩, True.intro⟩, step106379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70140 : Forces 17 181 14 [1,3,10,0,0,9,0,8,0,11,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step86090
  decide +kernel

theorem step50770 : Forces 17 181 13 [1,3,10,0,0,9,0,8,0,11,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step70140
  decide +kernel

theorem step27817 : Forces 17 181 12 [1,3,10,0,0,9,0,8,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50764⟩, step50765⟩, True.intro⟩, step50766⟩, True.intro⟩, step50767⟩, True.intro⟩, step50768⟩, True.intro⟩, step50769⟩, step50770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27818 : Forces 17 181 12 [1,3,10,0,0,9,0,8,0,0,11,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10c2835841ab36c98941728e62278c41862083102),(370,p 0x2135ad2a4a521ce7162108)] ?_
  decide +kernel

theorem step27819 : Forces 17 181 12 [1,3,10,0,0,9,0,8,0,0,0,6,11,0,5,2] [] Required := by
  refine priced 61 [(1,p 0x10a0e6907310b6c98941728e62678c41862083102),(4,p 0x10a0e690730eb6c96941524e62278c41852082902),(1,p 0x10a0e690730db6b94941324e61e48841842082102)] ?_
  decide +kernel

theorem step27820 : Forces 17 181 12 [1,3,10,0,0,9,0,8,0,0,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step11184 : Forces 17 181 11 [1,3,10,0,0,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27813⟩, step27814⟩, True.intro⟩, step27815⟩, True.intro⟩, step27816⟩, step27817⟩, step27818⟩, True.intro⟩, step27819⟩, step27820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11185 : Forces 17 181 11 [1,3,0,10,0,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 204 [(12,p 0x218506b10b6c98941528e622414834618830c2),(2,p 0x218506b0db2c94941524e61e314824418820c2),(1,p 0x218506b0db2b94941324e61e314824418820c2),(7,p 0x2174d6b0cb2a94941320e61a294824418820c2),(2,p 0x1ce70a52839ce)] ?_
  decide +kernel

theorem step11186 : Forces 17 181 11 [1,3,0,0,10,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(42,p 0x218506b10bac98941728e61472913c718838c2),(335,p 0x218506b10b6c98941728e612728f34618830c2),(42,p 0x218506b10b6c98941528e612728f34618830c2),(378,p 0x218506b0eb6c96941524e610728f34518828c2),(125,p 0x109ad6975494a488e73091c318818c2),(105,p 0x426b5a5d525290e73891c318818c2),(126,p 0x109ad6975494a439ce1c318818c2)] ?_
  decide +kernel

theorem step27821 : Forces 17 181 12 [1,3,0,0,0,9,10,8,0,0,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b10b6c98940b49c524c4cf34618830c2),(4,p 0x218506b10b6c96940b49c524c44f34618830c2),(12,p 0x218506b0eb6c96940a49c4a4c44f34518828c2),(8,p 0x10c26b586595ca4a04a4e3cb24418820c2),(4,p 0x84d6b4cae52523491c318818c2),(2,p 0x84d6b4baa4a522c91c318818c2)] ?_
  decide +kernel

theorem step27822 : Forces 17 181 12 [1,3,11,0,0,9,10,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(157,p 0x10c283588616cd4a0624e31262a89041882084102),(157,p 0x10c2835885b64c4a05a4e29262688e41862083102),(367,p 0x10c283586d95ca4a0524e25262268a41842082102),(52,p 0x86139ac36caa525025271e58841842082102),(209,p 0x42e9ad6195d525281a48841842082102),(419,p 0x10b66b586574c94a06922106)] ?_
  decide +kernel

theorem step27823 : Forces 17 181 12 [1,3,0,11,0,9,10,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(521,p 0x10c2835885b64c4a05a4e292622414834618830c2),(139,p 0x10c283586d964a4a0524e25262239482c518828c2),(34,p 0x10c283586d95ca4a0524e25261e314824418820c2),(174,p 0x86139ac32caa525025271a294824418820c2),(208,p 0x85d35ac32caa4a5025271a294824418820c2),(139,p 0xe7385294)] ?_
  decide +kernel

theorem step27824 : Forces 17 181 12 [1,3,0,0,11,9,10,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10c2835885b64c4a05a4e292612928f34618830c2),(1,p 0x86141ac3adb25a50292712930f34518828c2),(1,p 0x2135ad2ea9294891c318818c2)] ?_
  decide +kernel

theorem step27825 : Forces 17 181 12 [1,3,0,0,0,9,10,8,11,0,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step50771 : Forces 17 181 13 [1,3,0,0,0,9,10,8,0,11,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70141 : Forces 17 181 14 [1,3,12,0,0,9,10,8,0,11,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70142 : Forces 17 181 14 [1,3,12,13,0,9,10,8,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(279,p 0x430a0d621396a366250312714931320a40e51872883942),(209,p 0x430a0d61b356a325a50292712931118a40a51852882942),(244,p 0x430a0d61b316a325250292712931118a40a51852882942),(139,p 0x85b35ac325ad45494a0314a),(209,p 0x216cd6b062d64c94a0294a),(418,p 0x85b35ac18b5894a4294a)] ?_
  decide +kernel

theorem step70143 : Forces 17 181 14 [1,3,12,0,13,9,10,8,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70144 : Forces 17 181 14 [1,3,12,0,0,9,10,8,13,11,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step70145 : Forces 17 181 14 [1,3,12,0,0,9,10,8,0,11,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step70146 : Forces 17 181 14 [1,3,12,0,0,9,10,8,0,11,0,6,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step70147 : Forces 17 181 14 [1,3,12,0,0,9,10,8,0,11,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 15 18 ?_
  decide +kernel

theorem step50772 : Forces 17 181 13 [1,3,12,0,0,9,10,8,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70142⟩, step70143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70144⟩, True.intro⟩, step70145⟩, True.intro⟩, step70146⟩, step70147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50773 : Forces 17 181 13 [1,3,0,12,0,9,10,8,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step50774 : Forces 17 181 13 [1,3,0,0,12,9,10,8,0,11,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step50775 : Forces 17 181 13 [1,3,0,0,0,9,10,8,12,11,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step50776 : Forces 17 181 13 [1,3,0,0,0,9,10,8,0,11,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50777 : Forces 17 181 13 [1,3,0,0,0,9,10,8,0,11,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step50778 : Forces 17 181 13 [1,3,0,0,0,9,10,8,0,11,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step27826 : Forces 17 181 12 [1,3,0,0,0,9,10,8,0,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50772⟩, step50773⟩, step50774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50775⟩, True.intro⟩, step50776⟩, True.intro⟩, step50777⟩, step50778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27827 : Forces 17 181 12 [1,3,0,0,0,9,10,8,0,0,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(78,p 0x10c2835841ab42d9a940c49c624c4d13c718838c2),(207,p 0x10c2835841ab36c98940b49c524c4cf34618830c2),(78,p 0x10c2835841ab36c98940b49c524c44f34618830c2),(260,p 0x10c2835841ab36c96940b49c524c44f34618830c2),(77,p 0x10c2835841ab36c96940b49c524c44f34518828c2),(52,p 0x216cd6b0caa4a502c924418820c2),(402,p 0x2135ad2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step27828 : Forces 17 181 12 [1,3,0,0,0,9,10,8,0,0,0,6,11,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x10a0e6907310c2d9a940c49c5a4c4d134618830c2),(89,p 0x10a0e6907310b6c98940b49c524c4cf34618830c2),(59,p 0x10a0e6907310b6c96940b49c524c44f34618830c2),(636,p 0x10a0e690730eb6c96940a49c4a4c44f34518828c2),(163,p 0x10a0e690730db6b94940a49c4a4c3cb24418820c2),(59,p 0x10738cae52523491c318818c2)] ?_
  decide +kernel

theorem step27829 : Forces 17 181 12 [1,3,0,0,0,9,10,8,0,0,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step11187 : Forces 17 181 11 [1,3,0,0,0,9,10,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27822⟩, step27823⟩, step27824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27825⟩, step27826⟩, step27827⟩, True.intro⟩, step27828⟩, step27829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11188 : Forces 17 181 11 [1,3,0,0,0,9,0,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(506,p 0x218506b10b6629231482e51cc4cf34618830c2),(35,p 0x218506b0eb262922d482a51cc44f34618830c2),(121,p 0x218506b0db262922d482a51cc44d2c518828c2),(35,p 0x218506b0db262922d482a49cc44d2c518828c2),(25,p 0x218506b0db25a9229482649cc3cd2c518828c2),(196,p 0x2184e6b0cb25a9229482641cc34b24418820c2),(45,p 0x10ba6b5865529492641cc34b24418820c2),(133,p 0x426b5a5ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step27830 : Forces 17 181 12 [1,3,0,0,0,9,0,8,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50779 : Forces 17 181 13 [1,3,11,0,0,9,0,8,0,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step50780 : Forces 17 181 13 [1,3,11,12,0,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step50781 : Forces 17 181 13 [1,3,11,0,12,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step70148 : Forces 17 181 14 [1,3,11,0,0,9,12,8,0,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70149 : Forces 17 181 14 [1,3,11,13,0,9,12,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70150 : Forces 17 181 14 [1,3,11,0,13,9,12,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70151 : Forces 17 181 14 [1,3,11,0,0,9,12,8,13,10,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step70152 : Forces 17 181 14 [1,3,11,0,0,9,12,8,0,10,13,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step70153 : Forces 17 181 14 [1,3,11,0,0,9,12,8,0,10,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step70154 : Forces 17 181 14 [1,3,11,0,0,9,12,8,0,10,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 16 20 ?_
  decide +kernel

theorem step50782 : Forces 17 181 13 [1,3,11,0,0,9,12,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70149⟩, step70150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70151⟩, True.intro⟩, step70152⟩, True.intro⟩, step70153⟩, step70154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50783 : Forces 17 181 13 [1,3,11,0,0,9,0,8,12,10,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step50784 : Forces 17 181 13 [1,3,11,0,0,9,0,8,0,10,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step50785 : Forces 17 181 13 [1,3,11,0,0,9,0,8,0,10,0,6,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x850734839874d5a8c96941524e62278c41852082902),(1,p 0x850734839874d5a8c96941524e62268a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step70155 : Forces 17 181 14 [1,3,11,0,0,9,0,8,0,10,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step70156 : Forces 17 181 14 [1,3,11,13,0,9,0,8,0,10,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step70157 : Forces 17 181 14 [1,3,11,0,13,9,0,8,0,10,0,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a94730939478c41862083102),(1,p 0x39ce)] ?_
  decide +kernel

theorem step70158 : Forces 17 181 14 [1,3,11,0,0,9,13,8,0,10,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step70159 : Forces 17 181 14 [1,3,11,0,0,9,0,8,13,10,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(645,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(323,p 0x109cd619316a16b49320e61a58841842082102),(322,p 0x6cd6b0c96b5111ce61a2108),(323,p 0x35ad16b5911ce61a2108)] ?_
  decide +kernel

theorem step70160 : Forces 17 181 14 [1,3,11,0,0,9,0,8,0,10,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step70161 : Forces 17 181 14 [1,3,11,0,0,9,0,8,0,10,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50786 : Forces 17 181 13 [1,3,11,0,0,9,0,8,0,10,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step70155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70156⟩, step70157⟩, True.intro⟩, step70158⟩, True.intro⟩, step70159⟩, True.intro⟩, step70160⟩, True.intro⟩, step70161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27831 : Forces 17 181 12 [1,3,11,0,0,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50780⟩, step50781⟩, True.intro⟩, step50782⟩, True.intro⟩, step50783⟩, True.intro⟩, step50784⟩, True.intro⟩, step50785⟩, step50786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27832 : Forces 17 181 12 [1,3,0,11,0,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(46,p 0x10c2835884e5a8c98941728e622414834618830c2),(139,p 0x10c2835884d5a8c98941528e622414834618830c2),(46,p 0x10c2835884d5a8c98941528e622394834618830c2),(417,p 0x10c283587cd5a8c98941528e622394834618830c2),(139,p 0x10c283586cc5a8c94941524e61e314824418820c2),(232,p 0x10ba6b5864c5a8a94941120e61a294824418820c2),(416,p 0xe73839ce)] ?_
  decide +kernel

theorem step27833 : Forces 17 181 12 [1,3,0,0,11,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 115 [(2,p 0x10c2835884e5a8c98941728e61472913c618830c2),(2,p 0x10c2835884d5a8c98941728e612728f34618830c2),(2,p 0x10c2835884d5a8c98941528e612728f34618830c2),(3,p 0x10c2835874d5a8c96941524e610728f34518828c2),(1,p 0x216cd6b05ad625292239cc1c318818c2)] ?_
  decide +kernel

theorem step50787 : Forces 17 181 13 [1,3,0,0,0,9,11,8,0,10,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70162 : Forces 17 181 14 [1,3,12,0,0,9,11,8,0,10,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70163 : Forces 17 181 14 [1,3,12,13,0,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step70164 : Forces 17 181 14 [1,3,12,0,13,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70165 : Forces 17 181 14 [1,3,12,0,0,9,11,8,13,10,0,6,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step70166 : Forces 17 181 14 [1,3,12,0,0,9,11,8,0,10,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70167 : Forces 17 181 14 [1,3,12,0,0,9,11,8,0,10,0,6,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step70168 : Forces 17 181 14 [1,3,12,0,0,9,11,8,0,10,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step50788 : Forces 17 181 13 [1,3,12,0,0,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70163⟩, step70164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70165⟩, True.intro⟩, step70166⟩, True.intro⟩, step70167⟩, step70168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50789 : Forces 17 181 13 [1,3,0,12,0,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step50790 : Forces 17 181 13 [1,3,0,0,12,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step50791 : Forces 17 181 13 [1,3,0,0,0,9,11,8,12,10,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step50792 : Forces 17 181 13 [1,3,0,0,0,9,11,8,0,10,12,6,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step50793 : Forces 17 181 13 [1,3,0,0,0,9,11,8,0,10,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step50794 : Forces 17 181 13 [1,3,0,0,0,9,11,8,0,10,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step27834 : Forces 17 181 12 [1,3,0,0,0,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50788⟩, step50789⟩, step50790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50791⟩, True.intro⟩, step50792⟩, True.intro⟩, step50793⟩, step50794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27835 : Forces 17 181 12 [1,3,0,0,0,9,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27836 : Forces 17 181 12 [1,3,0,0,0,9,0,8,0,10,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(95,p 0x10c2835841ab20d51b31283261cc4d13c718838c2),(48,p 0x10c2835841ab20d51b31282e51cc4cf34618830c2),(238,p 0x10c2835841ab1ad51931282e51cc4cf34618830c2),(48,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(238,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(190,p 0x42e9ad61525282241cc34924418820c2),(191,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step27837 : Forces 17 181 12 [1,3,0,0,0,9,0,8,0,10,0,6,11,0,5,2] [] Required := by
  refine priced 10000 [(229,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(571,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(57,p 0x10a0e690730d9ab51729282a49cc44b24418820c2),(57,p 0x10a0e690730d9ab51729282641cc34924418820c2),(57,p 0x10a0e690730d98b51529282641cc34924418820c2)] ?_
  decide +kernel

theorem step50795 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50796 : Forces 17 181 13 [1,3,12,0,0,9,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step50797 : Forces 17 181 13 [1,3,0,12,0,9,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(143,p 0x42835884e5a8c98941728e622414834618830c2),(428,p 0x4283587cd5a8c98941528e622394834618830c2),(143,p 0x42835874d5a8c98941528e622394834518828c2),(143,p 0x42735864c5a8a94941320e61a294824418820c2),(143,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step50798 : Forces 17 181 13 [1,3,0,0,12,9,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835884d5a8c98941528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step70169 : Forces 17 181 14 [1,3,0,0,0,9,12,8,0,10,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70170 : Forces 17 181 14 [1,3,13,0,0,9,12,8,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step70171 : Forces 17 181 14 [1,3,0,13,0,9,12,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(417,p 0x2141ac426ad464c4a05a4e292622414834618830c2),(208,p 0x2141ac3e6ad464c4a0524e292622414834618830c2),(278,p 0x109cd619316a2a525025271a294824418820c2),(139,p 0xe9ad619316a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step70172 : Forces 17 181 14 [1,3,0,0,13,9,12,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(244,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(203,p 0x2141ac4272d464c4a0624e29261492913c718838c2),(244,p 0x10a0d61b316a2e5250292712930d2c418820c2),(41,p 0x8506b0d98b515292812938d24418820c2),(447,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step70173 : Forces 17 181 14 [1,3,0,0,0,9,12,8,13,10,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step70174 : Forces 17 181 14 [1,3,0,0,0,9,12,8,0,10,13,6,0,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step70175 : Forces 17 181 14 [1,3,0,0,0,9,12,8,0,10,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 12 15 29 ?_
  decide +kernel

theorem step50799 : Forces 17 181 13 [1,3,0,0,0,9,12,8,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70170⟩, step70171⟩, step70172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70173⟩, True.intro⟩, step70174⟩, True.intro⟩, step70175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50800 : Forces 17 181 13 [1,3,0,0,0,9,0,8,12,10,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(266,p 0x42835884d5a862d231682e51cc4cf34618830c2),(160,p 0x42835874d5a862d231682a51cc44f34618830c2),(53,p 0x4283586cc5a862d231682a51cc44d2c518828c2),(212,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(266,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(213,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step50801 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step50802 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step27838 : Forces 17 181 12 [1,3,0,0,0,9,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step50795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50796⟩, step50797⟩, step50798⟩, True.intro⟩, step50799⟩, True.intro⟩, step50800⟩, True.intro⟩, step50801⟩, True.intro⟩, step50802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11189 : Forces 17 181 11 [1,3,0,0,0,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27831⟩, step27832⟩, step27833⟩, True.intro⟩, step27834⟩, True.intro⟩, step27835⟩, True.intro⟩, step27836⟩, True.intro⟩, step27837⟩, step27838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11190 : Forces 17 181 11 [1,3,0,0,0,9,0,8,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(60,p 0x218506b083567d931282e51cc4d134618830c2),(351,p 0x218506b083566d931282e51cc4cf34618830c2),(60,p 0x218506b083566d931282e51cc44f34618830c2),(217,p 0x218506b083566d92d282e51cc44f34618830c2),(37,p 0x2184e6b06b5665725282641cc34924418820c2),(169,p 0x10ba6b5865525282241cc34924418820c2),(120,p 0x109ad69725292239cc2c91c318818c2),(49,p 0x426b5a5494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step11191 : Forces 17 181 11 [1,3,0,0,0,9,0,8,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10001 [(317,p 0x2141cd20e6216d931282e51cc4cf34618830c2),(477,p 0x2141cd20e61d6d92d282a49cc44f34518828c2),(158,p 0x2141cd20e61b65529282641cc34924418820c2),(318,p 0x739c18c6)] ?_
  decide +kernel

end Pure17L181
