import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24404 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step45393 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step45394 : Forces 17 181 13 [1,3,11,12,0,8,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(98,p 0x86141ac426ad464c4a0b9473111ca40c51862883142),(392,p 0x86141ac3a6ad464c4a0a9473111ca40c51862883142),(98,p 0x86141ac3a6ad464b4a0a9473111ca40c51862883142),(196,p 0x10c27b586cc5a8a94941120e61a2948),(392,p 0x10ba6b5864c5a8a9494111ce61a2948),(197,p 0x10ba6b5864c5a8a9294111ce61a2948)] ?_
  decide +kernel

theorem step45395 : Forces 17 181 13 [1,3,11,0,12,8,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9996 [(119,p 0x86141ac4282d46cc4a0b94730a39488e41872083902),(119,p 0x86141ac4282d46cc4a0b94730a39488e41862083102),(79,p 0x86141ac4272d464c4a0a94730939478c41862083102),(159,p 0x86141ac3a6ad464c4a0a94730939478c41862083102),(238,p 0x86141ac3a6ad464b4a0a94730839478c41862083102),(476,p 0x2135ad16b5894a439ce)] ?_
  decide +kernel

theorem step66058 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,6,0,9,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step66059 : Forces 17 181 14 [1,3,11,13,0,8,12,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step66060 : Forces 17 181 14 [1,3,11,0,13,8,12,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(317,p 0x430a0d621416a366250312716930a49488e41872083902),(318,p 0x430a0d61d356a325a50292714930949478c41862083102),(476,p 0x2135ad16b5894a42108),(635,p 0x3a6b5a)] ?_
  decide +kernel

theorem step66061 : Forces 17 181 14 [1,3,11,0,0,8,12,10,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step66062 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,6,13,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step66063 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,6,0,9,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step66064 : Forces 17 181 14 [1,3,11,0,0,8,12,10,0,6,0,9,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step45396 : Forces 17 181 13 [1,3,11,0,0,8,12,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step66058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66059⟩, step66060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66061⟩, True.intro⟩, step66062⟩, True.intro⟩, step66063⟩, step66064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45397 : Forces 17 181 13 [1,3,11,0,0,8,0,10,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(44,p 0x86141ac4272d4356918b41728e62678c41862083102),(44,p 0x86141ac3a6ad4316918b41528e62278c41862083102),(219,p 0x86141ac366ad4316918b41528e62278c41862083102),(570,p 0x86141ac366ad4316918b41528e62268a41852082902),(44,p 0x86141ac366ad4316918b41524e61e68a41852082902),(483,p 0x84d6b45ad61ce7162108),(43,p 0x3a6b5a)] ?_
  decide +kernel

theorem step45398 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,6,12,9,0,0,5,2] [] Required := by
  refine priced 10001 [(83,p 0x86141ac20d5906a8d9894192ce62689041872083902),(551,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(27,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(83,p 0x2174d6b0a94941120e61a58841842082102),(82,p 0x84d6b4a92941120e61a48841842082102),(248,p 0x2135ad1494911ce61a2108)] ?_
  decide +kernel

theorem step45399 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 82 [(2,p 0x850734839884e5a8c98941528e62278c41862083102),(2,p 0x850734839874d5a8c96941524e62278c41852082902),(3,p 0x85073483986cd5a8c96941524e62268a41852082902),(1,p 0x85073483986cd5a8b94941524e62268a41842082102)] ?_
  decide +kernel

theorem step66065 : Forces 17 181 14 [1,3,11,0,0,8,0,10,0,6,0,9,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step66066 : Forces 17 181 14 [1,3,11,13,0,8,0,10,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 10001 [(122,p 0x2141ac3a6ad464c4a0a9473111ca40c51862883142),(366,p 0x2141ac366ad464c4a0a9473111ca40c51862883142),(122,p 0x2141ac366ad464b4a0a92731118a40c51862883142),(731,p 0x426b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step66067 : Forces 17 181 14 [1,3,11,0,13,8,0,10,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 40 [(1,p 0x2141ac4272d464c4a0a94730939478c41862083102),(2,p 0x2141ac3a6ad464b4a0a94730839478c41862083102),(1,p 0x6b5a64b5a852524473982108),(3,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step130491 : Forces 17 181 17 [1,3,11,0,0,8,13,10,0,6,0,9,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130492 : Forces 17 181 17 [1,3,11,16,0,8,13,10,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step130493 : Forces 17 181 17 [1,3,11,0,16,8,13,10,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step130494 : Forces 17 181 17 [1,3,11,0,0,8,13,10,16,6,0,9,0,12,5,2] [] Required := by
  refine priced 10004 [(870,p 0x4283586cd5a862d22d682268c41852082902),(217,p 0xf9ad619316a1a48841842082102),(435,p 0x1ad6992d6a1a2108)] ?_
  decide +kernel

theorem step130495 : Forces 17 181 17 [1,3,11,0,0,8,13,10,0,6,16,9,0,12,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step130496 : Forces 17 181 17 [1,3,11,0,0,8,13,10,0,6,0,9,16,12,5,2] [] Required := by
  refine priced 11 [(2,p 0xc98b51529281e58841842082102),(1,p 0xc96b51525281a2108)] ?_
  decide +kernel

theorem step103255 : Forces 17 181 16 [1,3,11,0,0,8,13,10,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step130491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130492⟩, step130493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130494⟩, True.intro⟩, step130495⟩, True.intro⟩, step130496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82322 : Forces 17 181 15 [1,3,11,0,0,8,13,10,0,6,0,9,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step103255
  decide +kernel

theorem step66068 : Forces 17 181 14 [1,3,11,0,0,8,13,10,0,6,0,9,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step82322
  decide +kernel

theorem step66069 : Forces 17 181 14 [1,3,11,0,0,8,0,10,13,6,0,9,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step66070 : Forces 17 181 14 [1,3,11,0,0,8,0,10,0,6,13,9,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step66071 : Forces 17 181 14 [1,3,11,0,0,8,0,10,0,6,0,9,13,12,5,2] [] Required := by
  refine priced 10005 [(323,p 0x84e5a8d98941528e62278c41862083102),(645,p 0x6cd5a8c94941524e62268a41852082902),(322,p 0x39ce)] ?_
  decide +kernel

theorem step45400 : Forces 17 181 13 [1,3,11,0,0,8,0,10,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step66065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66066⟩, step66067⟩, True.intro⟩, step66068⟩, True.intro⟩, step66069⟩, True.intro⟩, step66070⟩, True.intro⟩, step66071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24405 : Forces 17 181 12 [1,3,11,0,0,8,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step45393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45394⟩, step45395⟩, True.intro⟩, step45396⟩, True.intro⟩, step45397⟩, True.intro⟩, step45398⟩, True.intro⟩, step45399⟩, step45400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24406 : Forces 17 181 12 [1,3,0,11,0,8,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0x10c2835884e5a8c98941728e622414834618830c2),(119,p 0x10c2835874d5a8c98941728e622414834618830c2),(357,p 0x10c2835874d5a8c96941528e622394834518828c2),(179,p 0x10c26b5864c5a8a94941120e61a294824418820c2),(178,p 0x10ba6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step24407 : Forces 17 181 12 [1,3,0,0,11,8,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(88,p 0x10c2835884f5a8c98941728e61472913c718838c2),(102,p 0x10c2835884e5a8c98941728e61472913c618830c2),(146,p 0x10c2835884e5a8c98941528e614728f34618830c2),(234,p 0x10c2835884e5a8c98941528e612728f34618830c2),(146,p 0x10c2835874d5a8c96941528e612728f34618830c2),(15,p 0x10c283586cc5a8b94941524e610728d2c518828c2),(190,p 0x2135ad16b5894a439ce1c318818c2),(336,p 0xe73818c6)] ?_
  decide +kernel

theorem step45401 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66072 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,6,0,9,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step66073 : Forces 17 181 14 [1,3,12,13,0,8,11,10,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step66074 : Forces 17 181 14 [1,3,12,0,13,8,11,10,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step66075 : Forces 17 181 14 [1,3,12,0,0,8,11,10,13,6,0,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step66076 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,6,13,9,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step66077 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,6,0,9,13,0,5,2] [] Required := by
  refine priced 9995 [(223,p 0x42839a41cc4282d46cd4a0624e2d262a89041872083902),(56,p 0x42839a41cc366ad464b4a0524e29262268a41852082902),(336,p 0x42839a41cc366ad45ca4a0524e25262268a41852082902),(223,p 0x2141cd20e61b356a2e525029272268a41842082102),(223,p 0x84f734c98b51529281a48841842082102)] ?_
  decide +kernel

theorem step82323 : Forces 17 181 15 [1,3,12,0,0,8,11,10,0,6,0,9,0,13,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step82324 : Forces 17 181 15 [1,3,12,14,0,8,11,10,0,6,0,9,0,13,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step82325 : Forces 17 181 15 [1,3,12,0,14,8,11,10,0,6,0,9,0,13,5,2] [] Required := by
  refine priced 9999 [(714,p 0x8506b0e9ab5192d2814938a49878c41862083102),(715,p 0x6cd6b0c96b50a4a42108),(714,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step82326 : Forces 17 181 15 [1,3,12,0,0,8,11,10,14,6,0,9,0,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step82327 : Forces 17 181 15 [1,3,12,0,0,8,11,10,0,6,14,9,0,13,5,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step82328 : Forces 17 181 15 [1,3,12,0,0,8,11,10,0,6,0,9,14,13,5,2] [] Required := by
  refine priced 10003 [(159,p 0x4282d46cd4a0624e2d262a89041882084102),(317,p 0x366ad45cb4a0524e25262268a41852082902),(159,p 0x19316a2e525025271e58841842082102),(635,p 0x19316a2a525025271e58841842082102),(476,p 0xb5ac294a),(317,p 0x5ad6)] ?_
  decide +kernel

theorem step66078 : Forces 17 181 14 [1,3,12,0,0,8,11,10,0,6,0,9,0,13,5,2] [] Required := by
  refine splitGap ?_ step82323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82324⟩, step82325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82326⟩, True.intro⟩, step82327⟩, True.intro⟩, step82328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45402 : Forces 17 181 13 [1,3,12,0,0,8,11,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step66072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66073⟩, step66074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66075⟩, True.intro⟩, step66076⟩, True.intro⟩, step66077⟩, step66078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45403 : Forces 17 181 13 [1,3,0,12,0,8,11,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10010 [(63,p 0x86141ac4282d46cc4a0624e31262a494844818840c2),(187,p 0x86141ac4272d464c4a05a4e292622414834618830c2),(438,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(375,p 0x217cd6b0c98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step45404 : Forces 17 181 13 [1,3,0,0,12,8,11,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(236,p 0x86141ac4282d46cc4a0624e2d261492913c718838c2),(95,p 0x86141ac3a6ad464b4a0524e292614928f34618830c2),(236,p 0x430a0d61d356a325a50292712930f34518828c2),(95,p 0x430a0d61b356a325a50292712930f34518828c2),(95,p 0x430a0d61b356a2e5250292712930d2c418820c2),(449,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step45405 : Forces 17 181 13 [1,3,0,0,0,8,11,10,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step45406 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,6,12,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step45407 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,6,0,9,12,0,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step45408 : Forces 17 181 13 [1,3,0,0,0,8,11,10,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 13 16 19 ?_
  decide +kernel

theorem step24408 : Forces 17 181 12 [1,3,0,0,0,8,11,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step45401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45402⟩, step45403⟩, step45404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45405⟩, True.intro⟩, step45406⟩, True.intro⟩, step45407⟩, step45408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24409 : Forces 17 181 12 [1,3,0,0,0,8,0,10,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(307,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(9,p 0x10c2835874d5a862d231682a51cc44d34518828c2),(498,p 0x10c283586cd5a862d22d682a51cc44d34518828c2),(8,p 0x10c283586cd5a862d22d682641cc3cd24418820c2),(141,p 0x86135ac3262d42d692641cc3cb24418820c2),(9,p 0x86135ac3262d42d692641cc34b24418820c2),(99,p 0x84d6b4c96b5091c318818c2)] ?_
  decide +kernel

theorem step24410 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0x10c2835841ab20d51b31283259cc4513c718838c2),(536,p 0x10c2835841ab1cd51931282e51cc44f34618830c2),(59,p 0x42d9ad61729282241cc34b24418820c2),(119,p 0x109ad69525282241cc34924418820c2),(238,p 0x426b5a29292239cc3491c318818c2)] ?_
  decide +kernel

theorem step24411 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 10002 [(65,p 0x10a0e6907310a0b51b35283259cc5513c718838c2),(14,p 0x10a0e69073109cb51b31282e51cc4cf34618830c2),(109,p 0x10a0e690730e9ab5192d282a51cc44f34518828c2),(483,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(108,p 0x10a0e690730d9ab5192d282a49cc44d2c518828c2),(72,p 0x10a0e690730d9ab51729282a49cc44d2c418820c2),(145,p 0x10a0e690730d9ab51729282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step45409 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,6,0,9,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step45410 : Forces 17 181 13 [1,3,12,0,0,8,0,10,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step45411 : Forces 17 181 13 [1,3,0,12,0,8,0,10,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 9998 [(341,p 0x42835884e5a8c98941728e622414834618830c2),(38,p 0x42835874d5a8c98941528e622414834618830c2),(113,p 0x42835874d5a8c98941528e622394834618830c2),(38,p 0x4283586cd5a8c96941528e622394834618830c2),(455,p 0x42735864c5a8b94941320e61e314824418820c2),(151,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step66079 : Forces 17 181 14 [1,3,0,0,12,8,0,10,0,6,0,9,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step66080 : Forces 17 181 14 [1,3,13,0,12,8,0,10,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step66081 : Forces 17 181 14 [1,3,0,13,12,8,0,10,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step66082 : Forces 17 181 14 [1,3,0,0,12,8,13,10,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 9998 [(95,p 0x2141ac4282d464c4a05a4e29261492913c718838c2),(476,p 0x2141ac4272d464c4a05a4e292614929134618830c2),(191,p 0x8506b0d98b517292814938d2c518828c2),(95,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step66083 : Forces 17 181 14 [1,3,0,0,12,8,0,10,13,6,0,9,0,11,5,2] [] Required := by
  refine priced 9999 [(444,p 0x2141ac426ad4316918b41728e612728f34618830c2),(89,p 0x2141ac3a6ad4316916b41528e612728f34518828c2),(178,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(89,p 0x2141ac3662d4316916b41524e610728f2c518828c2),(44,p 0xe9ad60b5ac88e73091c318818c2),(356,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step66084 : Forces 17 181 14 [1,3,0,0,12,8,0,10,0,6,13,9,0,11,5,2] [] Required := by
  refine priced 9995 [(52,p 0x2141ac20d5906a8c9894192ce614729144818840c2),(210,p 0x2141ac20d5906a8c98941728e612729134618830c2),(53,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(315,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(52,p 0x2141ac1ad58d6a8c96941524e610728f34618830c2),(499,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step66085 : Forces 17 181 14 [1,3,0,0,12,8,0,10,0,6,0,9,13,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step45412 : Forces 17 181 13 [1,3,0,0,12,8,0,10,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step66079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66080⟩, step66081⟩, True.intro⟩, True.intro⟩, step66082⟩, True.intro⟩, step66083⟩, True.intro⟩, step66084⟩, True.intro⟩, step66085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66086 : Forces 17 181 14 [1,3,0,0,0,8,12,10,0,6,0,9,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66087 : Forces 17 181 14 [1,3,13,0,0,8,12,10,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step82329 : Forces 17 181 15 [1,3,0,13,0,8,12,10,0,6,0,9,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82330 : Forces 17 181 15 [1,3,14,13,0,8,12,10,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82331 : Forces 17 181 15 [1,3,0,13,14,8,12,10,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step82332 : Forces 17 181 15 [1,3,0,13,0,8,12,10,14,6,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step82333 : Forces 17 181 15 [1,3,0,13,0,8,12,10,0,6,14,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82334 : Forces 17 181 15 [1,3,0,13,0,8,12,10,0,6,0,9,14,11,5,2] [] Required := by
  refine collision 5 8 12 15 30 ?_
  decide +kernel

theorem step66088 : Forces 17 181 14 [1,3,0,13,0,8,12,10,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step82329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82330⟩, True.intro⟩, step82331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82332⟩, True.intro⟩, step82333⟩, True.intro⟩, step82334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66089 : Forces 17 181 14 [1,3,0,0,13,8,12,10,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 10003 [(218,p 0x2141ac427ad46cc4a05a4e29261492913c718838c2),(88,p 0x2141ac427ad464c4a05a4e29261492913c718838c2),(218,p 0x2141ac427ad464c4a05a4e292614929134618830c2),(175,p 0x10a0d619316a2e5250292712930d2c418820c2),(524,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66090 : Forces 17 181 14 [1,3,0,0,0,8,12,10,13,6,0,9,0,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step66091 : Forces 17 181 14 [1,3,0,0,0,8,12,10,0,6,13,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step66092 : Forces 17 181 14 [1,3,0,0,0,8,12,10,0,6,0,9,13,11,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step45413 : Forces 17 181 13 [1,3,0,0,0,8,12,10,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step66086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66087⟩, step66088⟩, step66089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66090⟩, True.intro⟩, step66091⟩, True.intro⟩, step66092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45414 : Forces 17 181 13 [1,3,0,0,0,8,0,10,12,6,0,9,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step45415 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,6,12,9,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step45416 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,6,0,9,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step24412 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step45409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45410⟩, step45411⟩, step45412⟩, True.intro⟩, step45413⟩, True.intro⟩, step45414⟩, True.intro⟩, step45415⟩, True.intro⟩, step45416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10028 : Forces 17 181 11 [1,3,0,0,0,8,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24405⟩, step24406⟩, step24407⟩, True.intro⟩, step24408⟩, True.intro⟩, step24409⟩, True.intro⟩, step24410⟩, True.intro⟩, step24411⟩, step24412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24413 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x218506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x218506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x2184d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x426b5a64b5a88a239cc3491c318818c2),(2,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step24414 : Forces 17 181 12 [1,3,11,0,0,8,0,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(119,p 0x10c2835884e5a86ad265728e62278c41862083102),(238,p 0x10c2835874d5a86ad25d528e62278c41862083102),(476,p 0x10c283586cd5a862d25d528e62268c41852082902),(596,p 0x2135ad2e5ad444f1ce6162108)] ?_
  decide +kernel

theorem step24415 : Forces 17 181 12 [1,3,0,11,0,8,0,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 588 [(4,p 0x10c283588505a872d26592ce62641483c718838c2),(7,p 0x10c2835884e5a86ad265728e622394834618830c2),(17,p 0x10c283586cd5a862d25d528e622394834618830c2),(4,p 0x10c283586cd5a862d25d528e61e39482c518828c2),(33,p 0x10c2735864c5a862d255320e61e314824418820c2),(1,p 0x10ba6b5864c5a85ad25511ce61a294824418820c2)] ?_
  decide +kernel

theorem step24416 : Forces 17 181 12 [1,3,0,0,11,8,0,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(139,p 0x10c283588505a872d26572ce61472913c718838c2),(278,p 0x10c2835884e5a86ad265528e614728f34618830c2),(139,p 0x10c2835874d5a862d25d528e614728f34618830c2),(138,p 0x10c283586cd5a862d25d528e610728f34618830c2),(417,p 0x109ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step24417 : Forces 17 181 12 [1,3,0,0,0,8,11,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(205,p 0x10c283588505a872d264c41c5a0c5513c718838c2),(68,p 0x10c2835874d5a862d25ca41c520c44f34618830c2),(34,p 0x10c283586cd5a862d25ca41c520c44f34618830c2),(68,p 0x10c283586cd5a862d25ca41c520c44f34518828c2),(308,p 0x10c283586cd5a862d25ca41c520c3cf2c518828c2),(68,p 0x10c283586cd5a862d25ca41c4a0c3cf2c518828c2),(34,p 0x10c283586cc5a862d254a41c4a0c3cd24418820c2),(478,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step24418 : Forces 17 181 12 [1,3,0,0,0,8,0,11,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(307,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(9,p 0x10c2835874d5a862d231682a51cc44d34518828c2),(498,p 0x10c283586cd5a862d22d682a51cc44d34518828c2),(8,p 0x10c283586cd5a862d22d682641cc3cd24418820c2),(141,p 0x86135ac3262d42d692641cc3cb24418820c2),(9,p 0x86135ac3262d42d692641cc34b24418820c2),(99,p 0x84d6b4c96b5091c318818c2)] ?_
  decide +kernel

theorem step24419 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,6,11,9,0,0,5,2] [] Required := by
  refine priced 9999 [(317,p 0x10c2835841ab20d50e6a4cb259cc4d13c718838c2),(318,p 0x10c2835839ab1ad50d6a4cae51cc3cf34618830c2),(476,p 0x2135ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step24420 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,6,0,9,11,0,5,2] [] Required := by
  refine priced 10003 [(17,p 0x10a0e6907310a0b5105a4db259cc54f3c618830c2),(161,p 0x10a0e690730e9ab50d5a4baa51cc4cf34618830c2),(593,p 0x10a0e690730e9ab50c5a4baa49cc44f34518828c2),(221,p 0x10a0e690730d9ab50c5a4aaa49cc3cb24418820c2),(25,p 0x42739a64b5a899e39cc3491c318818c2),(17,p 0x42739a64b5a889e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step24421 : Forces 17 181 12 [1,3,0,0,0,8,0,0,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 8 10 13 15 16 ?_
  decide +kernel

theorem step10029 : Forces 17 181 11 [1,3,0,0,0,8,0,0,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step24413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24414⟩, step24415⟩, step24416⟩, True.intro⟩, step24417⟩, step24418⟩, True.intro⟩, True.intro⟩, step24419⟩, True.intro⟩, step24420⟩, step24421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10030 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 119 [(2,p 0x218506b0835641aa36cb259cc4d13c718838c2),(2,p 0x218506b0835641aa36cb259cc4513c718838c2),(2,p 0x218506b0835635aa32cae51cc44f34618830c2),(2,p 0x218506b06b5635aa32caa49cc3cd34518828c2),(5,p 0x84d6b49a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10031 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x2141cd20e621416a3adb259cc5513c718838c2),(640,p 0x2141cd20e61d356a32baa49cc44f34518828c2),(207,p 0x2141cd20e61b356a32aaa49cc44d2c418820c2),(83,p 0x2141cd20e61b356a2eaa641cc3cb24418820c2)] ?_
  decide +kernel

end Pure17L181
