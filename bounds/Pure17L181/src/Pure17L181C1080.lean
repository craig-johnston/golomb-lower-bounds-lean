import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90090 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step90091 : Forces 17 181 15 [1,3,14,0,12,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step90092 : Forces 17 181 15 [1,3,0,14,12,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step113105 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step113106 : Forces 17 181 16 [1,3,15,0,12,14,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step113107 : Forces 17 181 16 [1,3,0,15,12,14,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x2141ac4282d46d92d0714830941442083c718838c2),(492,p 0x10a0d61b316a32a948389418420a2c518828c2),(655,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step143237 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step166104 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step166105 : Forces 17 181 18 [1,3,16,17,12,14,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step166106 : Forces 17 181 18 [1,3,16,0,12,14,10,15,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step166107 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166108 : Forces 17 181 18 [1,3,16,0,12,14,10,15,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 16 39 ?_
  decide +kernel

theorem step143238 : Forces 17 181 17 [1,3,16,0,12,14,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166106⟩, True.intro⟩, step166107⟩, True.intro⟩, step166108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143239 : Forces 17 181 17 [1,3,0,16,12,14,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e2c518828c2),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step143240 : Forces 17 181 17 [1,3,0,0,12,14,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143241 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step143242 : Forces 17 181 17 [1,3,0,0,12,14,10,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step113108 : Forces 17 181 16 [1,3,0,0,12,14,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143238⟩, step143239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143240⟩, True.intro⟩, step143241⟩, True.intro⟩, step143242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143243 : Forces 17 181 17 [1,3,0,0,12,14,10,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step166109 : Forces 17 181 18 [1,3,16,0,12,14,10,0,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step166110 : Forces 17 181 18 [1,3,16,17,12,14,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step175405 : Forces 17 181 19 [1,3,16,0,12,14,10,17,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175406 : Forces 17 181 19 [1,3,16,18,12,14,10,17,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 50 ?_
  decide +kernel

theorem step175407 : Forces 17 181 19 [1,3,16,0,12,14,10,17,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step175408 : Forces 17 181 19 [1,3,16,0,12,14,10,17,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step166111 : Forces 17 181 18 [1,3,16,0,12,14,10,17,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175407⟩, True.intro⟩, step175408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166112 : Forces 17 181 18 [1,3,16,0,12,14,10,0,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166113 : Forces 17 181 18 [1,3,16,0,12,14,10,0,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143244 : Forces 17 181 17 [1,3,16,0,12,14,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166111⟩, True.intro⟩, True.intro⟩, step166112⟩, True.intro⟩, step166113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143245 : Forces 17 181 17 [1,3,0,16,12,14,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(286,p 0x10a0d621416a1ab499310714830a41442083c718838c2),(571,p 0x8506b0d98b50c5a4a948388418420a2c518828c2),(572,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step143246 : Forces 17 181 17 [1,3,0,0,12,14,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step143247 : Forces 17 181 17 [1,3,0,0,12,14,10,0,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143248 : Forces 17 181 17 [1,3,0,0,12,14,10,0,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step113109 : Forces 17 181 16 [1,3,0,0,12,14,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143244⟩, step143245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143246⟩, True.intro⟩, True.intro⟩, step143247⟩, True.intro⟩, step143248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113110 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step113111 : Forces 17 181 16 [1,3,0,0,12,14,10,0,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90093 : Forces 17 181 15 [1,3,0,0,12,14,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113106⟩, step113107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113108⟩, step113109⟩, True.intro⟩, step113110⟩, True.intro⟩, step113111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113112 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step113113 : Forces 17 181 16 [1,3,15,0,12,0,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step113114 : Forces 17 181 16 [1,3,0,15,12,0,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(555,p 0x2141ac3662d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step143249 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step166114 : Forces 17 181 18 [1,3,16,0,12,15,10,14,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step166115 : Forces 17 181 18 [1,3,16,17,12,15,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step166116 : Forces 17 181 18 [1,3,16,0,12,15,10,14,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step166117 : Forces 17 181 18 [1,3,16,0,12,15,10,14,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166118 : Forces 17 181 18 [1,3,16,0,12,15,10,14,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 16 39 ?_
  decide +kernel

theorem step143250 : Forces 17 181 17 [1,3,16,0,12,15,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166116⟩, True.intro⟩, step166117⟩, True.intro⟩, step166118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143251 : Forces 17 181 17 [1,3,0,16,12,15,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e2c518828c2),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step143252 : Forces 17 181 17 [1,3,0,0,12,15,10,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step143253 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143254 : Forces 17 181 17 [1,3,0,0,12,15,10,14,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113115 : Forces 17 181 16 [1,3,0,0,12,15,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143250⟩, step143251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143252⟩, True.intro⟩, step143253⟩, True.intro⟩, step143254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113116 : Forces 17 181 16 [1,3,0,0,12,0,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step113117 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step113118 : Forces 17 181 16 [1,3,0,0,12,0,10,14,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step90094 : Forces 17 181 15 [1,3,0,0,12,0,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113113⟩, step113114⟩, True.intro⟩, step113115⟩, True.intro⟩, True.intro⟩, step113116⟩, True.intro⟩, step113117⟩, True.intro⟩, step113118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113119 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step113120 : Forces 17 181 16 [1,3,15,0,12,0,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step113121 : Forces 17 181 16 [1,3,0,15,12,0,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x2141ac3a6ad431692e520e4c831439882c518828c2),(323,p 0x2141ac3662d431692a520e44731439882c518828c2),(1290,p 0x2d6b10840631818c6)] ?_
  decide +kernel

theorem step143255 : Forces 17 181 17 [1,3,0,0,12,15,10,0,14,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step166119 : Forces 17 181 18 [1,3,16,0,12,15,10,0,14,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step166120 : Forces 17 181 18 [1,3,16,17,12,15,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step166121 : Forces 17 181 18 [1,3,16,0,12,15,10,17,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step166122 : Forces 17 181 18 [1,3,16,0,12,15,10,0,14,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166123 : Forces 17 181 18 [1,3,16,0,12,15,10,0,14,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 37 ?_
  decide +kernel

theorem step143256 : Forces 17 181 17 [1,3,16,0,12,15,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166121⟩, True.intro⟩, True.intro⟩, step166122⟩, True.intro⟩, step166123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143257 : Forces 17 181 17 [1,3,0,16,12,15,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(286,p 0x10a0d621416a1ab499310714830a41442083c718838c2),(571,p 0x8506b0d98b50c5a4a948388418420a2c518828c2),(572,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step166124 : Forces 17 181 18 [1,3,0,0,12,15,10,16,14,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175409 : Forces 17 181 19 [1,3,17,0,12,15,10,16,14,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175410 : Forces 17 181 19 [1,3,17,18,12,15,10,16,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step175411 : Forces 17 181 19 [1,3,17,0,12,15,10,16,14,8,18,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step175412 : Forces 17 181 19 [1,3,17,0,12,15,10,16,14,8,0,9,18,6,5,2] [] Required := by
  refine collision 6 9 11 16 40 ?_
  decide +kernel

theorem step166125 : Forces 17 181 18 [1,3,17,0,12,15,10,16,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175411⟩, True.intro⟩, step175412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166126 : Forces 17 181 18 [1,3,0,17,12,15,10,16,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step166127 : Forces 17 181 18 [1,3,0,0,12,15,10,16,14,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step166128 : Forces 17 181 18 [1,3,0,0,12,15,10,16,14,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step143258 : Forces 17 181 17 [1,3,0,0,12,15,10,16,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166125⟩, step166126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166127⟩, True.intro⟩, step166128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143259 : Forces 17 181 17 [1,3,0,0,12,15,10,0,14,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143260 : Forces 17 181 17 [1,3,0,0,12,15,10,0,14,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113122 : Forces 17 181 16 [1,3,0,0,12,15,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143256⟩, step143257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143258⟩, True.intro⟩, True.intro⟩, step143259⟩, True.intro⟩, step143260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113123 : Forces 17 181 16 [1,3,0,0,12,0,10,15,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step143261 : Forces 17 181 17 [1,3,0,0,12,0,10,0,14,8,15,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step143262 : Forces 17 181 17 [1,3,16,0,12,0,10,0,14,8,15,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step143263 : Forces 17 181 17 [1,3,0,16,12,0,10,0,14,8,15,9,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x8506b0735635aa2e520e4c831439882c518828c2),(323,p 0x42835835ab2a520e44731431882c518828c2),(1290,p 0x10840631818c6)] ?_
  decide +kernel

theorem step166129 : Forces 17 181 18 [1,3,0,0,12,16,10,0,14,8,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step175413 : Forces 17 181 19 [1,3,17,0,12,16,10,0,14,8,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step175414 : Forces 17 181 19 [1,3,17,18,12,16,10,0,14,8,15,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 46 ?_
  decide +kernel

theorem step175415 : Forces 17 181 19 [1,3,17,0,12,16,10,18,14,8,15,9,0,6,5,2] [] Required := by
  refine collision 7 9 9 12 32 ?_
  decide +kernel

theorem step175416 : Forces 17 181 19 [1,3,17,0,12,16,10,0,14,8,15,9,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step166130 : Forces 17 181 18 [1,3,17,0,12,16,10,0,14,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166131 : Forces 17 181 18 [1,3,0,17,12,16,10,0,14,8,15,9,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x2141ac1cd58d6a8b948389418420a2c518828c2),(323,p 0x8506b06b5654a41c420c2c518828c2),(1290,p 0x842018c6)] ?_
  decide +kernel

theorem step166132 : Forces 17 181 18 [1,3,0,0,12,16,10,17,14,8,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4913c618830c2),(1177,p 0x1218c6)] ?_
  decide +kernel

theorem step166133 : Forces 17 181 18 [1,3,0,0,12,16,10,0,14,8,15,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step143264 : Forces 17 181 17 [1,3,0,0,12,16,10,0,14,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166130⟩, step166131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143265 : Forces 17 181 17 [1,3,0,0,12,0,10,16,14,8,15,9,0,6,5,2] [] Required := by
  refine priced 9998 [(308,p 0x42835841ab20d50d6a4a92629134618830c2),(307,p 0x2141ac20d58e6a8990628f34518828c2),(462,p 0x35ad0c63091c318818c2),(1846,p 0x18c61218c6)] ?_
  decide +kernel

theorem step143266 : Forces 17 181 17 [1,3,0,0,12,0,10,0,14,8,15,9,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113124 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143262⟩, step143263⟩, True.intro⟩, step143264⟩, True.intro⟩, step143265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113125 : Forces 17 181 16 [1,3,0,0,12,0,10,0,14,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step90095 : Forces 17 181 15 [1,3,0,0,12,0,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113120⟩, step113121⟩, True.intro⟩, step113122⟩, True.intro⟩, step113123⟩, True.intro⟩, True.intro⟩, step113124⟩, True.intro⟩, step113125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90096 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,8,14,9,0,6,5,2] [] Required := by
  refine priced 9997 [(357,p 0x42835841ab20d51b64b41ca9262913c618830c2),(357,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(357,p 0x1321080c63091c318818c2),(715,p 0x26421018c61218c6),(357,p 0x990840631818c6)] ?_
  decide +kernel

theorem step90097 : Forces 17 181 15 [1,3,0,0,12,0,10,0,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71640 : Forces 17 181 14 [1,3,0,0,12,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90091⟩, step90092⟩, True.intro⟩, step90093⟩, True.intro⟩, step90094⟩, step90095⟩, True.intro⟩, step90096⟩, True.intro⟩, step90097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53471 : Forces 17 181 13 [1,3,0,0,12,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71640
  decide +kernel

end Pure17L181
