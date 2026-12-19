import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89490 : Forces 17 181 15 [1,3,0,0,9,0,12,0,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step89491 : Forces 17 181 15 [1,3,14,0,9,0,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step89492 : Forces 17 181 15 [1,3,0,14,9,0,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step111656 : Forces 17 181 16 [1,3,0,0,9,14,12,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step111657 : Forces 17 181 16 [1,3,15,0,9,14,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step111658 : Forces 17 181 16 [1,3,0,15,9,14,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d46592d0714830941442083c718838c2),(1,p 0x10a0d61d356a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step141077 : Forces 17 181 17 [1,3,0,0,9,14,12,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step164319 : Forces 17 181 18 [1,3,16,0,9,14,12,15,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step164320 : Forces 17 181 18 [1,3,16,17,9,14,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164321 : Forces 17 181 18 [1,3,16,0,9,14,12,15,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a468a41852082902)] ?_
  decide +kernel

theorem step164322 : Forces 17 181 18 [1,3,16,0,9,14,12,15,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164323 : Forces 17 181 18 [1,3,16,0,9,14,12,15,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141078 : Forces 17 181 17 [1,3,16,0,9,14,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164321⟩, True.intro⟩, step164322⟩, True.intro⟩, step164323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141079 : Forces 17 181 17 [1,3,0,16,9,14,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(448,p 0x8506b10a0b519312816938a498524a3c718838c2),(149,p 0x42835874c5a8c96940a49c4a4c34618830c2),(149,p 0x2141ac3662d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step164324 : Forces 17 181 18 [1,3,0,0,9,14,12,15,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step174606 : Forces 17 181 19 [1,3,17,0,9,14,12,15,16,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174607 : Forces 17 181 19 [1,3,17,18,9,14,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step174608 : Forces 17 181 19 [1,3,17,0,9,14,12,15,16,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step174609 : Forces 17 181 19 [1,3,17,0,9,14,12,15,16,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164325 : Forces 17 181 18 [1,3,17,0,9,14,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174608⟩, True.intro⟩, step174609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164326 : Forces 17 181 18 [1,3,0,17,9,14,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164327 : Forces 17 181 18 [1,3,0,0,9,14,12,15,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164328 : Forces 17 181 18 [1,3,0,0,9,14,12,15,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141080 : Forces 17 181 17 [1,3,0,0,9,14,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164325⟩, step164326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164327⟩, True.intro⟩, step164328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141081 : Forces 17 181 17 [1,3,0,0,9,14,12,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step141082 : Forces 17 181 17 [1,3,0,0,9,14,12,15,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111659 : Forces 17 181 16 [1,3,0,0,9,14,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141078⟩, step141079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141080⟩, True.intro⟩, step141081⟩, True.intro⟩, step141082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111660 : Forces 17 181 16 [1,3,0,0,9,14,12,0,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111661 : Forces 17 181 16 [1,3,0,0,9,14,12,0,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111662 : Forces 17 181 16 [1,3,0,0,9,14,12,0,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89493 : Forces 17 181 15 [1,3,0,0,9,14,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111657⟩, step111658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111659⟩, step111660⟩, True.intro⟩, step111661⟩, True.intro⟩, step111662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111663 : Forces 17 181 16 [1,3,0,0,9,0,12,14,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step111664 : Forces 17 181 16 [1,3,15,0,9,0,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step111665 : Forces 17 181 16 [1,3,0,15,9,0,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(1,p 0x2141ac3662d464b4a0524e4c8314398834518828c2)] ?_
  decide +kernel

theorem step141083 : Forces 17 181 17 [1,3,0,0,9,15,12,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141084 : Forces 17 181 17 [1,3,16,0,9,15,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c68a41852082902),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step141085 : Forces 17 181 17 [1,3,0,16,9,15,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141086 : Forces 17 181 17 [1,3,0,0,9,15,12,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step141087 : Forces 17 181 17 [1,3,0,0,9,15,12,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141088 : Forces 17 181 17 [1,3,0,0,9,15,12,14,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111666 : Forces 17 181 16 [1,3,0,0,9,15,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141084⟩, step141085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141086⟩, True.intro⟩, step141087⟩, True.intro⟩, step141088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111667 : Forces 17 181 16 [1,3,0,0,9,0,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step141089 : Forces 17 181 17 [1,3,0,0,9,0,12,14,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step141090 : Forces 17 181 17 [1,3,16,0,9,0,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e44831468a41852082902),(2,p 0x1294863182108)] ?_
  decide +kernel

theorem step141091 : Forces 17 181 17 [1,3,0,16,9,0,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step141092 : Forces 17 181 17 [1,3,0,0,9,16,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step141093 : Forces 17 181 17 [1,3,0,0,9,0,12,14,16,8,15,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d60d6ac890628d2c518828c2)] ?_
  decide +kernel

theorem step141094 : Forces 17 181 17 [1,3,0,0,9,0,12,14,0,8,15,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step111668 : Forces 17 181 16 [1,3,0,0,9,0,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141090⟩, step141091⟩, True.intro⟩, step141092⟩, True.intro⟩, True.intro⟩, step141093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111669 : Forces 17 181 16 [1,3,0,0,9,0,12,14,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step89494 : Forces 17 181 15 [1,3,0,0,9,0,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111664⟩, step111665⟩, True.intro⟩, step111666⟩, True.intro⟩, True.intro⟩, step111667⟩, True.intro⟩, step111668⟩, True.intro⟩, step111669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111670 : Forces 17 181 16 [1,3,0,0,9,0,12,0,14,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step111671 : Forces 17 181 16 [1,3,15,0,9,0,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step111672 : Forces 17 181 16 [1,3,0,15,9,0,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(212,p 0x2141ac3662d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692a520e44731439882c518828c2),(425,p 0xb5ac318c)] ?_
  decide +kernel

theorem step141095 : Forces 17 181 17 [1,3,0,0,9,15,12,0,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141096 : Forces 17 181 17 [1,3,16,0,9,15,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a94838841868a41852082902),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step141097 : Forces 17 181 17 [1,3,0,16,9,15,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step164329 : Forces 17 181 18 [1,3,0,0,9,15,12,16,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164330 : Forces 17 181 18 [1,3,17,0,9,15,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a468a41852082902)] ?_
  decide +kernel

theorem step164331 : Forces 17 181 18 [1,3,0,17,9,15,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step164332 : Forces 17 181 18 [1,3,0,0,9,15,12,16,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164333 : Forces 17 181 18 [1,3,0,0,9,15,12,16,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141098 : Forces 17 181 17 [1,3,0,0,9,15,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164330⟩, step164331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164332⟩, True.intro⟩, step164333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141099 : Forces 17 181 17 [1,3,0,0,9,15,12,0,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141100 : Forces 17 181 17 [1,3,0,0,9,15,12,0,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111673 : Forces 17 181 16 [1,3,0,0,9,15,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141096⟩, step141097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141098⟩, True.intro⟩, True.intro⟩, step141099⟩, True.intro⟩, step141100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111674 : Forces 17 181 16 [1,3,0,0,9,0,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step141101 : Forces 17 181 17 [1,3,0,0,9,0,12,0,14,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141102 : Forces 17 181 17 [1,3,16,0,9,0,12,0,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step141103 : Forces 17 181 17 [1,3,0,16,9,0,12,0,14,8,15,10,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step141104 : Forces 17 181 17 [1,3,0,0,9,16,12,0,14,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step141105 : Forces 17 181 17 [1,3,0,0,9,0,12,16,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d60d6ac890628d2c518828c2)] ?_
  decide +kernel

theorem step141106 : Forces 17 181 17 [1,3,0,0,9,0,12,0,14,8,15,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111675 : Forces 17 181 16 [1,3,0,0,9,0,12,0,14,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141102⟩, step141103⟩, True.intro⟩, step141104⟩, True.intro⟩, step141105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111676 : Forces 17 181 16 [1,3,0,0,9,0,12,0,14,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89495 : Forces 17 181 15 [1,3,0,0,9,0,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111671⟩, step111672⟩, True.intro⟩, step111673⟩, True.intro⟩, step111674⟩, True.intro⟩, True.intro⟩, step111675⟩, True.intro⟩, step111676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89496 : Forces 17 181 15 [1,3,0,0,9,0,12,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 9997 [(357,p 0x42835841ab20d51b64b41ca9262913c618830c2),(357,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(357,p 0x1321080c63091c318818c2),(715,p 0x26421018c61218c6),(357,p 0x990840631818c6)] ?_
  decide +kernel

theorem step89497 : Forces 17 181 15 [1,3,0,0,9,0,12,0,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71565 : Forces 17 181 14 [1,3,0,0,9,0,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89491⟩, step89492⟩, True.intro⟩, step89493⟩, True.intro⟩, step89494⟩, step89495⟩, True.intro⟩, step89496⟩, True.intro⟩, step89497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53229 : Forces 17 181 13 [1,3,0,0,9,0,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71565
  decide +kernel

theorem step89498 : Forces 17 181 15 [1,3,0,0,9,0,0,12,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step89499 : Forces 17 181 15 [1,3,14,0,9,0,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a523c63182108)] ?_
  decide +kernel

theorem step89500 : Forces 17 181 15 [1,3,0,14,9,0,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c96941544831431882c518828c2),(1,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step111677 : Forces 17 181 16 [1,3,0,0,9,14,0,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111678 : Forces 17 181 16 [1,3,15,0,9,14,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step111679 : Forces 17 181 16 [1,3,0,15,9,14,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x2141ac3a6ad464b4a0a92730839439c834618830c2),(2,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(1,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step141107 : Forces 17 181 17 [1,3,0,0,9,14,15,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step164334 : Forces 17 181 18 [1,3,16,0,9,14,15,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step164335 : Forces 17 181 18 [1,3,16,17,9,14,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d45ca4a0524e),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step164336 : Forces 17 181 18 [1,3,16,0,9,14,15,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step164337 : Forces 17 181 18 [1,3,16,0,9,14,15,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164338 : Forces 17 181 18 [1,3,16,0,9,14,15,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141108 : Forces 17 181 17 [1,3,16,0,9,14,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164336⟩, True.intro⟩, step164337⟩, True.intro⟩, step164338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141109 : Forces 17 181 17 [1,3,0,16,9,14,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10007 [(313,p 0x8506b109cb519312816938a4984a4a34618830c2),(625,p 0x2141ac3662d464b4a0524e34518828c2)] ?_
  decide +kernel

theorem step141110 : Forces 17 181 17 [1,3,0,0,9,14,15,12,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x42835884e5a862d2316816b39134618830c2),(732,p 0x2141ac3662d4316916b40d2c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step141111 : Forces 17 181 17 [1,3,0,0,9,14,15,12,0,8,16,10,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(334,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x1294891c318818c2)] ?_
  decide +kernel

theorem step141112 : Forces 17 181 17 [1,3,0,0,9,14,15,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step111680 : Forces 17 181 16 [1,3,0,0,9,14,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141108⟩, step141109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141110⟩, True.intro⟩, step141111⟩, True.intro⟩, step141112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111681 : Forces 17 181 16 [1,3,0,0,9,14,0,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111682 : Forces 17 181 16 [1,3,0,0,9,14,0,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111683 : Forces 17 181 16 [1,3,0,0,9,14,0,12,0,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89501 : Forces 17 181 15 [1,3,0,0,9,14,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111678⟩, step111679⟩, True.intro⟩, True.intro⟩, step111680⟩, True.intro⟩, step111681⟩, True.intro⟩, step111682⟩, True.intro⟩, step111683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111684 : Forces 17 181 16 [1,3,0,0,9,0,14,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step111685 : Forces 17 181 16 [1,3,15,0,9,0,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step111686 : Forces 17 181 16 [1,3,0,15,9,0,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(1,p 0x2141ac3662d464b4a0524e4c8314398834518828c2)] ?_
  decide +kernel

theorem step141113 : Forces 17 181 17 [1,3,0,0,9,15,14,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141114 : Forces 17 181 17 [1,3,16,0,9,15,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c96940a49c68a41852082902),(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step141115 : Forces 17 181 17 [1,3,0,16,9,15,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10007 [(313,p 0x8506b109cb519312816938a4984a4a34618830c2),(625,p 0x2141ac3662d464b4a0524e34518828c2)] ?_
  decide +kernel

theorem step141116 : Forces 17 181 17 [1,3,0,0,9,15,14,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step141117 : Forces 17 181 17 [1,3,0,0,9,15,14,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141118 : Forces 17 181 17 [1,3,0,0,9,15,14,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step111687 : Forces 17 181 16 [1,3,0,0,9,15,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141114⟩, step141115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141116⟩, True.intro⟩, step141117⟩, True.intro⟩, step141118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111688 : Forces 17 181 16 [1,3,0,0,9,0,14,12,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step111689 : Forces 17 181 16 [1,3,0,0,9,0,14,12,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 10004 [(488,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(244,p 0x10a0d60d6acc96940a49c890628d2c518828c2),(488,p 0x25290c63091c318818c2),(487,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step111690 : Forces 17 181 16 [1,3,0,0,9,0,14,12,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step89502 : Forces 17 181 15 [1,3,0,0,9,0,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111685⟩, step111686⟩, True.intro⟩, step111687⟩, True.intro⟩, True.intro⟩, step111688⟩, True.intro⟩, step111689⟩, True.intro⟩, step111690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89503 : Forces 17 181 15 [1,3,0,0,9,0,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x42835884e5a862d231682ea92628f34618830c2),(615,p 0x4283586cc5a862d22d682a990628d2c518828c2),(154,p 0x6b5a2d6b1e68c62891c318818c2),(308,p 0x16b58f18c61218c6)] ?_
  decide +kernel

theorem step89504 : Forces 17 181 15 [1,3,0,0,9,0,0,12,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab20d51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step89505 : Forces 17 181 15 [1,3,0,0,9,0,0,12,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step71566 : Forces 17 181 14 [1,3,0,0,9,0,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89499⟩, step89500⟩, True.intro⟩, step89501⟩, step89502⟩, True.intro⟩, step89503⟩, True.intro⟩, step89504⟩, True.intro⟩, step89505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53230 : Forces 17 181 13 [1,3,0,0,9,0,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71566
  decide +kernel

theorem step89506 : Forces 17 181 15 [1,3,0,0,9,0,0,0,12,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4caea92628f34618830c2),(4,p 0x8506b109ab50c5a4baea90628f34618830c2),(12,p 0x8506b0e9ab50c5a4baa990628f34518828c2),(8,p 0x84d6b0c98b50b5a4aa688e628b24418820c2),(4,p 0x6b5a64b5a88a278c62891c318818c2),(2,p 0x6b5a2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step89507 : Forces 17 181 15 [1,3,14,0,9,0,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5913c63182108)] ?_
  decide +kernel

theorem step89508 : Forces 17 181 15 [1,3,0,14,9,0,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25d544831439882c518828c2)] ?_
  decide +kernel

theorem step111691 : Forces 17 181 16 [1,3,0,0,9,14,0,0,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111692 : Forces 17 181 16 [1,3,15,0,9,14,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step111693 : Forces 17 181 16 [1,3,0,15,9,14,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(1,p 0x2141ac3662d431692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step141119 : Forces 17 181 17 [1,3,0,0,9,14,15,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141120 : Forces 17 181 17 [1,3,16,0,9,14,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step141121 : Forces 17 181 17 [1,3,0,16,9,14,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948388418420a34518828c2)] ?_
  decide +kernel

theorem step164339 : Forces 17 181 18 [1,3,0,0,9,14,15,16,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164340 : Forces 17 181 18 [1,3,17,0,9,14,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164341 : Forces 17 181 18 [1,3,0,17,9,14,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step174610 : Forces 17 181 19 [1,3,0,0,9,14,15,16,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(8,p 0x42835841ab1ad50f34618830c2),(12,p 0x42835839ab1ad50f34518828c2),(8,p 0x109ad60b24418820c2),(6,p 0x1ad6891c318818c2)] ?_
  decide +kernel

theorem step177321 : Forces 17 181 20 [1,3,18,0,9,14,15,16,12,8,17,10,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177322 : Forces 17 181 20 [1,3,18,19,9,14,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 37 ?_
  decide +kernel

theorem step177323 : Forces 17 181 20 [1,3,18,0,9,14,15,16,12,8,17,10,19,6,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step174611 : Forces 17 181 19 [1,3,18,0,9,14,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step177321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174612 : Forces 17 181 19 [1,3,0,18,9,14,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step174613 : Forces 17 181 19 [1,3,0,0,9,14,15,16,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step164342 : Forces 17 181 18 [1,3,0,0,9,14,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174611⟩, step174612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164343 : Forces 17 181 18 [1,3,0,0,9,14,15,16,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step141122 : Forces 17 181 17 [1,3,0,0,9,14,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164340⟩, step164341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164342⟩, True.intro⟩, step164343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164344 : Forces 17 181 18 [1,3,0,0,9,14,15,0,12,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step164345 : Forces 17 181 18 [1,3,17,0,9,14,15,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164346 : Forces 17 181 18 [1,3,0,17,9,14,15,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164347 : Forces 17 181 18 [1,3,0,0,9,14,15,17,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 12 46 ?_
  decide +kernel

theorem step164348 : Forces 17 181 18 [1,3,0,0,9,14,15,0,12,8,16,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141123 : Forces 17 181 17 [1,3,0,0,9,14,15,0,12,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164345⟩, step164346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141124 : Forces 17 181 17 [1,3,0,0,9,14,15,0,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step111694 : Forces 17 181 16 [1,3,0,0,9,14,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141120⟩, step141121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141122⟩, True.intro⟩, True.intro⟩, step141123⟩, True.intro⟩, step141124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111695 : Forces 17 181 16 [1,3,0,0,9,14,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x2141ac4272d4316918b41728e612728f34618830c2),(615,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(154,p 0x6b5a2d6b0e73891c318818c2),(308,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step111696 : Forces 17 181 16 [1,3,0,0,9,14,0,0,12,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111697 : Forces 17 181 16 [1,3,0,0,9,14,0,0,12,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89509 : Forces 17 181 15 [1,3,0,0,9,14,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111692⟩, step111693⟩, True.intro⟩, True.intro⟩, step111694⟩, step111695⟩, True.intro⟩, True.intro⟩, step111696⟩, True.intro⟩, step111697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111698 : Forces 17 181 16 [1,3,0,0,9,0,14,0,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step111699 : Forces 17 181 16 [1,3,15,0,9,0,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step111700 : Forces 17 181 16 [1,3,0,15,9,0,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(212,p 0x2141ac3662d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692a520e44731439882c518828c2),(425,p 0xb5ac318c)] ?_
  decide +kernel

theorem step141125 : Forces 17 181 17 [1,3,0,0,9,15,14,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141126 : Forces 17 181 17 [1,3,16,0,9,15,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step141127 : Forces 17 181 17 [1,3,0,16,9,15,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x8506b0d98b50c5a4b948388418420a34518828c2)] ?_
  decide +kernel

theorem step141128 : Forces 17 181 17 [1,3,0,0,9,15,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step141129 : Forces 17 181 17 [1,3,0,0,9,15,14,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141130 : Forces 17 181 17 [1,3,0,0,9,15,14,0,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step111701 : Forces 17 181 16 [1,3,0,0,9,15,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141126⟩, step141127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141128⟩, True.intro⟩, True.intro⟩, step141129⟩, True.intro⟩, step141130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111702 : Forces 17 181 16 [1,3,0,0,9,0,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step111703 : Forces 17 181 16 [1,3,0,0,9,0,14,0,12,8,15,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b565ca41c88e628d2c518828c2)] ?_
  decide +kernel

theorem step111704 : Forces 17 181 16 [1,3,0,0,9,0,14,0,12,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89510 : Forces 17 181 15 [1,3,0,0,9,0,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111699⟩, step111700⟩, True.intro⟩, step111701⟩, True.intro⟩, step111702⟩, True.intro⟩, True.intro⟩, step111703⟩, True.intro⟩, step111704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89511 : Forces 17 181 15 [1,3,0,0,9,0,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x42835884e5a862d231682ea92628f34618830c2),(615,p 0x4283586cc5a862d22d682a990628d2c518828c2),(154,p 0x6b5a2d6b1e68c62891c318818c2),(308,p 0x16b58f18c61218c6)] ?_
  decide +kernel

theorem step89512 : Forces 17 181 15 [1,3,0,0,9,0,0,0,12,8,14,10,0,6,5,2] [] Required := by
  refine priced 10004 [(561,p 0x2141ac20d58e6a8caea92628f34618830c2),(187,p 0x10a0d60d6acbaa88e628f2c518828c2),(187,p 0xd6b489e68c628b1c318818c2),(280,p 0x35ad2278c63091c318818c2),(187,p 0x44f18c61218c6)] ?_
  decide +kernel

theorem step89513 : Forces 17 181 15 [1,3,0,0,9,0,0,0,12,8,0,10,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71567 : Forces 17 181 14 [1,3,0,0,9,0,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89507⟩, step89508⟩, True.intro⟩, step89509⟩, step89510⟩, step89511⟩, True.intro⟩, True.intro⟩, step89512⟩, True.intro⟩, step89513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53231 : Forces 17 181 13 [1,3,0,0,9,0,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71567
  decide +kernel

theorem step53232 : Forces 17 181 13 [1,3,0,0,9,0,0,0,0,8,12,10,0,6,5,2] [] Required := by
  refine priced 10000 [(163,p 0x8506b0835641aa3acb2b9462913c718838c2),(487,p 0x8506b0835639aa32cae990628f34618830c2),(244,p 0x35ad2a89e68c628b1c318818c2),(82,p 0x2a89e68c628b1c318818c2),(244,p 0x9a278c63091c318818c2)] ?_
  decide +kernel

theorem step53233 : Forces 17 181 13 [1,3,0,0,9,0,0,0,0,8,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32caea92628f34618830c2),(4,p 0x21356a32baea90628f34618830c2),(12,p 0x1d356a32baa990628f34518828c2),(8,p 0x19316a2eaa688e628b24418820c2),(4,p 0x192d6a2a8a278c62891c318818c2),(2,p 0xb5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step11932 : Forces 17 181 11 [1,3,0,0,9,0,0,0,0,8,0,0,10,6,5,2] [] Required := by
  refine priced 10005 [(22,p 0x861416a36caea94629134618830c2),(215,p 0x861356a32baea90628f34618830c2),(431,p 0x85d356a32baa990628f34518828c2),(173,p 0x85b316a2ebaa890628d2c518828c2),(172,p 0x6592d6a2eaa278c628b1c318818c2),(86,p 0x6592d6a2a8a278c62891c318818c2),(173,p 0x6572d6a2a8a278c62891c318818c2)] ?_
  decide +kernel

theorem step11933 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,8,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32cae51cc4cf34618830c2),(4,p 0x21861356a32bae51cc44f34618830c2),(12,p 0x2185d356a32baa49cc44f34518828c2),(8,p 0x216d9316a2eaa641cc3cb24418820c2),(4,p 0x1b6592d6a2a8a239cc3491c318818c2),(2,p 0x1b64b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11934 : Forces 17 181 11 [1,3,10,0,0,9,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11935 : Forces 17 181 11 [1,3,0,10,0,9,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x10bac98b51755120e61e314824418820c2),(1666,p 0xc96b59344739c294a)] ?_
  decide +kernel

end Pure17L181
