import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90042 : Forces 17 181 15 [1,3,0,12,0,10,0,0,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step90043 : Forces 17 181 15 [1,3,14,12,0,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59344739c294a)] ?_
  decide +kernel

theorem step90044 : Forces 17 181 15 [1,3,0,12,14,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8caea92730839439c834518828c2),(1,p 0x16b59344739c18c6)] ?_
  decide +kernel

theorem step112993 : Forces 17 181 16 [1,3,0,12,0,10,14,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112994 : Forces 17 181 16 [1,3,15,12,0,10,14,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step112995 : Forces 17 181 16 [1,3,0,12,15,10,14,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x2141ac4282d46592d0714830941442083c718838c2),(371,p 0x10a0d61d356a32b94838a418420a34618830c2),(370,p 0x264210)] ?_
  decide +kernel

theorem step143003 : Forces 17 181 17 [1,3,0,12,0,10,14,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143004 : Forces 17 181 17 [1,3,16,12,0,10,14,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step143005 : Forces 17 181 17 [1,3,0,12,16,10,14,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884e5a8c98940a49c524c34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step143006 : Forces 17 181 17 [1,3,0,12,0,10,14,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143007 : Forces 17 181 17 [1,3,0,12,0,10,14,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143008 : Forces 17 181 17 [1,3,0,12,0,10,14,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step112996 : Forces 17 181 16 [1,3,0,12,0,10,14,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143004⟩, True.intro⟩, step143005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143006⟩, True.intro⟩, step143007⟩, True.intro⟩, step143008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143009 : Forces 17 181 17 [1,3,0,12,0,10,14,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step143010 : Forces 17 181 17 [1,3,16,12,0,10,14,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step143011 : Forces 17 181 17 [1,3,0,12,16,10,14,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(278,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(555,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(556,p 0xb5ac4210)] ?_
  decide +kernel

theorem step165869 : Forces 17 181 18 [1,3,0,12,0,10,14,16,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165870 : Forces 17 181 18 [1,3,17,12,0,10,14,16,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x213dac3262d42d691e3148),(2857,p 0xb5ac294a)] ?_
  decide +kernel

theorem step165871 : Forces 17 181 18 [1,3,0,12,17,10,14,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step165872 : Forces 17 181 18 [1,3,0,12,0,10,14,16,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 40 ?_
  decide +kernel

theorem step165873 : Forces 17 181 18 [1,3,0,12,0,10,14,16,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step143012 : Forces 17 181 17 [1,3,0,12,0,10,14,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165870⟩, True.intro⟩, step165871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165872⟩, True.intro⟩, step165873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143013 : Forces 17 181 17 [1,3,0,12,0,10,14,0,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143014 : Forces 17 181 17 [1,3,0,12,0,10,14,0,15,8,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step112997 : Forces 17 181 16 [1,3,0,12,0,10,14,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143010⟩, True.intro⟩, step143011⟩, True.intro⟩, True.intro⟩, step143012⟩, True.intro⟩, True.intro⟩, step143013⟩, True.intro⟩, step143014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112998 : Forces 17 181 16 [1,3,0,12,0,10,14,0,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step112999 : Forces 17 181 16 [1,3,0,12,0,10,14,0,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step90045 : Forces 17 181 15 [1,3,0,12,0,10,14,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step112993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112994⟩, True.intro⟩, step112995⟩, True.intro⟩, True.intro⟩, step112996⟩, step112997⟩, True.intro⟩, step112998⟩, True.intro⟩, step112999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90046 : Forces 17 181 15 [1,3,0,12,0,10,0,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x42835884e5a8c98941528e622394834618830c2),(454,p 0x42835864c5a8b94941320e61e31482c418820c2),(1364,p 0x5ad625290e738529418c6),(454,p 0x94a439ce)] ?_
  decide +kernel

theorem step90047 : Forces 17 181 15 [1,3,0,12,0,10,0,0,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(353,p 0x42835884e5a862d265528e622394834618830c2),(118,p 0x42835874d5a862d25d528e622394834618830c2),(470,p 0x42835864c5a862d255320e61e31482c418820c2),(1059,p 0xb5ac88e738529418c6),(588,p 0x2239ce)] ?_
  decide +kernel

theorem step90048 : Forces 17 181 15 [1,3,0,12,0,10,0,0,0,8,14,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835841ab1cd51965728e622394834618830c2),(1,p 0x109cd61755120e61e314824418820c2),(2,p 0x2688e738529418c6)] ?_
  decide +kernel

theorem step90049 : Forces 17 181 15 [1,3,0,12,0,10,0,0,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step71634 : Forces 17 181 14 [1,3,0,12,0,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90043⟩, True.intro⟩, step90044⟩, True.intro⟩, step90045⟩, step90046⟩, step90047⟩, True.intro⟩, step90048⟩, True.intro⟩, step90049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53461 : Forces 17 181 13 [1,3,0,12,0,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71634
  decide +kernel

theorem step90050 : Forces 17 181 15 [1,3,0,0,12,10,0,0,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e612728f34618830c2),(4,p 0x8506b109ab5195d728e610728f34618830c2),(12,p 0x8506b0e9ab5195d524e610728f34518828c2),(8,p 0x84d6b0c98b51755320e60e728b24418820c2),(4,p 0x6b5a64b5a8aa288e73091c318818c2),(2,p 0x6b5a2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step90051 : Forces 17 181 15 [1,3,14,0,12,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59344739c2108)] ?_
  decide +kernel

theorem step90052 : Forces 17 181 15 [1,3,0,14,12,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8caea92730839439c834518828c2),(1,p 0x16b59344739c18c6)] ?_
  decide +kernel

theorem step113000 : Forces 17 181 16 [1,3,0,0,12,10,14,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step113001 : Forces 17 181 16 [1,3,15,0,12,10,14,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step113002 : Forces 17 181 16 [1,3,0,15,12,10,14,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x2141ac4282d46d92d0714830941442083c718838c2),(492,p 0x10a0d61b316a32a948389418420a2c518828c2),(655,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step143015 : Forces 17 181 17 [1,3,0,0,12,10,14,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165874 : Forces 17 181 18 [1,3,16,0,12,10,14,15,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165875 : Forces 17 181 18 [1,3,16,17,12,10,14,15,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step175317 : Forces 17 181 19 [1,3,16,0,12,10,14,15,17,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175318 : Forces 17 181 19 [1,3,16,18,12,10,14,15,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step177968 : Forces 17 181 22 [1,3,16,0,12,10,14,15,17,8,18,9,0,6,5,2] [21] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177969 : Forces 17 181 22 [1,3,16,21,12,10,14,15,17,8,18,9,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 52 ?_
  decide +kernel

theorem step177970 : Forces 17 181 22 [1,3,16,0,12,10,14,15,17,8,18,9,21,6,5,2] [] Required := by
  refine collision 7 9 12 15 32 ?_
  decide +kernel

theorem step177906 : Forces 17 181 21 [1,3,16,0,12,10,14,15,17,8,18,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177466 : Forces 17 181 20 [1,3,16,0,12,10,14,15,17,8,18,9,0,6,5,2] [] Required := by
  refine advance 0 3 ?_ step177906
  decide +kernel

theorem step175319 : Forces 17 181 19 [1,3,16,0,12,10,14,15,17,8,18,9,0,6,5,2] [] Required := by
  refine advance 1 3 ?_ step177466
  decide +kernel

theorem step175320 : Forces 17 181 19 [1,3,16,0,12,10,14,15,17,8,0,9,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step165876 : Forces 17 181 18 [1,3,16,0,12,10,14,15,17,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175319⟩, True.intro⟩, step175320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165877 : Forces 17 181 18 [1,3,16,0,12,10,14,15,0,8,17,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab1cd5192d2814938a49878c41862083102),(2,p 0x1ad68a4a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step165878 : Forces 17 181 18 [1,3,16,0,12,10,14,15,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 16 39 ?_
  decide +kernel

theorem step143016 : Forces 17 181 17 [1,3,16,0,12,10,14,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165876⟩, True.intro⟩, step165877⟩, True.intro⟩, step165878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143017 : Forces 17 181 17 [1,3,0,16,12,10,14,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884e5a8c98940a49c524c34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step143018 : Forces 17 181 17 [1,3,0,0,12,10,14,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143019 : Forces 17 181 17 [1,3,0,0,12,10,14,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143020 : Forces 17 181 17 [1,3,0,0,12,10,14,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step113003 : Forces 17 181 16 [1,3,0,0,12,10,14,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143016⟩, step143017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143018⟩, True.intro⟩, step143019⟩, True.intro⟩, step143020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143021 : Forces 17 181 17 [1,3,0,0,12,10,14,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step143022 : Forces 17 181 17 [1,3,16,0,12,10,14,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step143023 : Forces 17 181 17 [1,3,0,16,12,10,14,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(278,p 0x8506b109cb50c5a4c94838a418420a34618830c2),(555,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(556,p 0xb5ac4210)] ?_
  decide +kernel

theorem step165879 : Forces 17 181 18 [1,3,0,0,12,10,14,16,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175321 : Forces 17 181 19 [1,3,17,0,12,10,14,16,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175322 : Forces 17 181 19 [1,3,17,18,12,10,14,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step177467 : Forces 17 181 20 [1,3,17,0,12,10,14,16,15,8,18,9,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177468 : Forces 17 181 20 [1,3,17,19,12,10,14,16,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 41 ?_
  decide +kernel

theorem step177469 : Forces 17 181 20 [1,3,17,0,12,10,14,16,15,8,18,9,19,6,5,2] [] Required := by
  refine collision 6 8 12 15 30 ?_
  decide +kernel

theorem step175323 : Forces 17 181 19 [1,3,17,0,12,10,14,16,15,8,18,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175324 : Forces 17 181 19 [1,3,17,0,12,10,14,16,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165880 : Forces 17 181 18 [1,3,17,0,12,10,14,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175323⟩, True.intro⟩, step175324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165881 : Forces 17 181 18 [1,3,0,17,12,10,14,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step165882 : Forces 17 181 18 [1,3,0,0,12,10,14,16,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 40 ?_
  decide +kernel

theorem step165883 : Forces 17 181 18 [1,3,0,0,12,10,14,16,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step143024 : Forces 17 181 17 [1,3,0,0,12,10,14,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165880⟩, step165881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165882⟩, True.intro⟩, step165883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143025 : Forces 17 181 17 [1,3,0,0,12,10,14,0,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143026 : Forces 17 181 17 [1,3,0,0,12,10,14,0,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step113004 : Forces 17 181 16 [1,3,0,0,12,10,14,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143022⟩, step143023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143024⟩, True.intro⟩, True.intro⟩, step143025⟩, True.intro⟩, step143026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113005 : Forces 17 181 16 [1,3,0,0,12,10,14,0,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step113006 : Forces 17 181 16 [1,3,0,0,12,10,14,0,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step90053 : Forces 17 181 15 [1,3,0,0,12,10,14,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113001⟩, step113002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113003⟩, step113004⟩, True.intro⟩, step113005⟩, True.intro⟩, step113006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113007 : Forces 17 181 16 [1,3,0,0,12,10,0,14,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step113008 : Forces 17 181 16 [1,3,15,0,12,10,0,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step113009 : Forces 17 181 16 [1,3,0,15,12,10,0,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(1,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(1,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step143027 : Forces 17 181 17 [1,3,0,0,12,10,15,14,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165884 : Forces 17 181 18 [1,3,16,0,12,10,15,14,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165885 : Forces 17 181 18 [1,3,16,17,12,10,15,14,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step165886 : Forces 17 181 18 [1,3,16,0,12,10,15,14,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165887 : Forces 17 181 18 [1,3,16,0,12,10,15,14,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step165888 : Forces 17 181 18 [1,3,16,0,12,10,15,14,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 16 39 ?_
  decide +kernel

theorem step143028 : Forces 17 181 17 [1,3,16,0,12,10,15,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165886⟩, True.intro⟩, step165887⟩, True.intro⟩, step165888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143029 : Forces 17 181 17 [1,3,0,16,12,10,15,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884e5a8c98940a49c524c34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step165889 : Forces 17 181 18 [1,3,0,0,12,10,15,14,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175325 : Forces 17 181 19 [1,3,17,0,12,10,15,14,16,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175326 : Forces 17 181 19 [1,3,17,18,12,10,15,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step175327 : Forces 17 181 19 [1,3,17,0,12,10,15,14,16,8,18,9,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 51 ?_
  decide +kernel

theorem step175328 : Forces 17 181 19 [1,3,17,0,12,10,15,14,16,8,0,9,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step165890 : Forces 17 181 18 [1,3,17,0,12,10,15,14,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175327⟩, True.intro⟩, step175328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165891 : Forces 17 181 18 [1,3,0,17,12,10,15,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step165892 : Forces 17 181 18 [1,3,0,0,12,10,15,14,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step165893 : Forces 17 181 18 [1,3,0,0,12,10,15,14,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step143030 : Forces 17 181 17 [1,3,0,0,12,10,15,14,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165890⟩, step165891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165892⟩, True.intro⟩, step165893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143031 : Forces 17 181 17 [1,3,0,0,12,10,15,14,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143032 : Forces 17 181 17 [1,3,0,0,12,10,15,14,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step113010 : Forces 17 181 16 [1,3,0,0,12,10,15,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143028⟩, step143029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143030⟩, True.intro⟩, step143031⟩, True.intro⟩, step143032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143033 : Forces 17 181 17 [1,3,0,0,12,10,0,14,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step143034 : Forces 17 181 17 [1,3,16,0,12,10,0,14,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step143035 : Forces 17 181 17 [1,3,0,16,12,10,0,14,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(278,p 0x10a0d621396a18b48c5a0a94730839439c834618830c2),(555,p 0x10a0d61d356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step165894 : Forces 17 181 18 [1,3,0,0,12,10,16,14,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175329 : Forces 17 181 19 [1,3,17,0,12,10,16,14,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175330 : Forces 17 181 19 [1,3,17,18,12,10,16,14,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step175331 : Forces 17 181 19 [1,3,17,0,12,10,16,14,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step175332 : Forces 17 181 19 [1,3,17,0,12,10,16,14,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step165895 : Forces 17 181 18 [1,3,17,0,12,10,16,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175331⟩, True.intro⟩, step175332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165896 : Forces 17 181 18 [1,3,0,17,12,10,16,14,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step165897 : Forces 17 181 18 [1,3,0,0,12,10,16,14,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step165898 : Forces 17 181 18 [1,3,0,0,12,10,16,14,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step143036 : Forces 17 181 17 [1,3,0,0,12,10,16,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165895⟩, step165896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165897⟩, True.intro⟩, step165898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143037 : Forces 17 181 17 [1,3,0,0,12,10,0,14,15,8,16,9,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x42835841ab1cd51728e612728f34618830c2),(172,p 0x35ad0e73891c318818c2),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step143038 : Forces 17 181 17 [1,3,0,0,12,10,0,14,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113011 : Forces 17 181 16 [1,3,0,0,12,10,0,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143034⟩, step143035⟩, True.intro⟩, True.intro⟩, step143036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143037⟩, True.intro⟩, step143038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113012 : Forces 17 181 16 [1,3,0,0,12,10,0,14,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10002 [(227,p 0x2141ac20d5906a8c98941728e612729134618830c2),(455,p 0x2141ac20d58e6a8c98941728e610729134618830c2),(454,p 0x25290e73891c318818c2),(455,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step113013 : Forces 17 181 16 [1,3,0,0,12,10,0,14,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step90054 : Forces 17 181 15 [1,3,0,0,12,10,0,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113008⟩, step113009⟩, True.intro⟩, True.intro⟩, step113010⟩, True.intro⟩, step113011⟩, True.intro⟩, step113012⟩, True.intro⟩, step113013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90055 : Forces 17 181 15 [1,3,0,0,12,10,0,0,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step90056 : Forces 17 181 15 [1,3,0,0,12,10,0,0,0,8,14,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step90057 : Forces 17 181 15 [1,3,0,0,12,10,0,0,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e612728f34618830c2),(4,p 0x109ab5195d728e610728f34618830c2),(12,p 0xe9ab5195d524e610728f34518828c2),(8,p 0xc98b51755320e60e728b24418820c2),(4,p 0x64b5a8aa288e73091c318818c2),(2,p 0x2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step71635 : Forces 17 181 14 [1,3,0,0,12,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90051⟩, step90052⟩, True.intro⟩, True.intro⟩, step90053⟩, step90054⟩, step90055⟩, True.intro⟩, step90056⟩, True.intro⟩, step90057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53462 : Forces 17 181 13 [1,3,0,0,12,10,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71635
  decide +kernel

end Pure17L181
