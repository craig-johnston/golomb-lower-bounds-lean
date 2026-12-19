import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89386 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step89387 : Forces 17 181 15 [1,3,14,0,9,0,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step89388 : Forces 17 181 15 [1,3,0,14,9,0,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step111453 : Forces 17 181 16 [1,3,0,0,9,14,10,0,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step111454 : Forces 17 181 16 [1,3,15,0,9,14,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step111455 : Forces 17 181 16 [1,3,0,15,9,14,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step140807 : Forces 17 181 17 [1,3,0,0,9,14,10,15,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step140808 : Forces 17 181 17 [1,3,16,0,9,14,10,15,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step140809 : Forces 17 181 17 [1,3,0,16,9,14,10,15,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step140810 : Forces 17 181 17 [1,3,0,0,9,14,10,15,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step140811 : Forces 17 181 17 [1,3,0,0,9,14,10,15,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step140812 : Forces 17 181 17 [1,3,0,0,9,14,10,15,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 39 ?_
  decide +kernel

theorem step111456 : Forces 17 181 16 [1,3,0,0,9,14,10,15,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140808⟩, step140809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140810⟩, True.intro⟩, step140811⟩, True.intro⟩, step140812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111457 : Forces 17 181 16 [1,3,0,0,9,14,10,0,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111458 : Forces 17 181 16 [1,3,0,0,9,14,10,0,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111459 : Forces 17 181 16 [1,3,0,0,9,14,10,0,0,8,0,12,15,6,5,2] [] Required := by
  refine collision 4 7 11 14 33 ?_
  decide +kernel

theorem step89389 : Forces 17 181 15 [1,3,0,0,9,14,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111454⟩, step111455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111456⟩, step111457⟩, True.intro⟩, step111458⟩, True.intro⟩, step111459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111460 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step111461 : Forces 17 181 16 [1,3,15,0,9,0,10,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step111462 : Forces 17 181 16 [1,3,0,15,9,0,10,14,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step111463 : Forces 17 181 16 [1,3,0,0,9,15,10,14,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step111464 : Forces 17 181 16 [1,3,0,0,9,0,10,14,15,8,0,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a0990628f2c518828c2),(1,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step140813 : Forces 17 181 17 [1,3,0,0,9,0,10,14,0,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step164134 : Forces 17 181 18 [1,3,16,0,9,0,10,14,0,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x426b585ca4a04a4e44731458841842082102),(4,p 0xd6b452523c63142108),(2,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step164135 : Forces 17 181 18 [1,3,16,17,9,0,10,14,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5664b4a0524e4483143988)] ?_
  decide +kernel

theorem step164136 : Forces 17 181 18 [1,3,16,0,9,17,10,14,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164137 : Forces 17 181 18 [1,3,16,0,9,0,10,14,17,8,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831468a41852082902)] ?_
  decide +kernel

theorem step164138 : Forces 17 181 18 [1,3,16,0,9,0,10,14,0,8,15,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140814 : Forces 17 181 17 [1,3,16,0,9,0,10,14,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164135⟩, True.intro⟩, step164136⟩, True.intro⟩, True.intro⟩, step164137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140815 : Forces 17 181 17 [1,3,0,16,9,0,10,14,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5664b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step140816 : Forces 17 181 17 [1,3,0,0,9,16,10,14,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step140817 : Forces 17 181 17 [1,3,0,0,9,0,10,14,16,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step140818 : Forces 17 181 17 [1,3,0,0,9,0,10,14,0,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step111465 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140814⟩, step140815⟩, True.intro⟩, step140816⟩, True.intro⟩, True.intro⟩, step140817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111466 : Forces 17 181 16 [1,3,0,0,9,0,10,14,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89390 : Forces 17 181 15 [1,3,0,0,9,0,10,14,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111461⟩, step111462⟩, True.intro⟩, step111463⟩, True.intro⟩, True.intro⟩, step111464⟩, True.intro⟩, step111465⟩, True.intro⟩, step111466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111467 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step111468 : Forces 17 181 16 [1,3,15,0,9,0,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step111469 : Forces 17 181 16 [1,3,0,15,9,0,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(212,p 0x2141ac3662d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692a520e44731439882c518828c2),(425,p 0xb5ac318c)] ?_
  decide +kernel

theorem step140819 : Forces 17 181 17 [1,3,0,0,9,15,10,0,14,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step164139 : Forces 17 181 18 [1,3,16,0,9,15,10,0,14,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step164140 : Forces 17 181 18 [1,3,16,17,9,15,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step174576 : Forces 17 181 19 [1,3,16,0,9,15,10,17,14,8,0,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174577 : Forces 17 181 19 [1,3,16,18,9,15,10,17,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step177962 : Forces 17 181 22 [1,3,16,0,9,15,10,17,14,8,18,12,0,6,5,2] [21] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177963 : Forces 17 181 22 [1,3,16,21,9,15,10,17,14,8,18,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 30 ?_
  decide +kernel

theorem step177964 : Forces 17 181 22 [1,3,16,0,9,15,10,17,14,8,18,12,21,6,5,2] [] Required := by
  refine collision 4 7 12 16 34 ?_
  decide +kernel

theorem step177898 : Forces 17 181 21 [1,3,16,0,9,15,10,17,14,8,18,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177290 : Forces 17 181 20 [1,3,16,0,9,15,10,17,14,8,18,12,0,6,5,2] [] Required := by
  refine advance 0 3 ?_ step177898
  decide +kernel

theorem step174578 : Forces 17 181 19 [1,3,16,0,9,15,10,17,14,8,18,12,0,6,5,2] [] Required := by
  refine advance 1 3 ?_ step177290
  decide +kernel

theorem step174579 : Forces 17 181 19 [1,3,16,0,9,15,10,17,14,8,0,12,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164141 : Forces 17 181 18 [1,3,16,0,9,15,10,17,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174578⟩, True.intro⟩, step174579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164142 : Forces 17 181 18 [1,3,16,0,9,15,10,0,14,8,17,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164143 : Forces 17 181 18 [1,3,16,0,9,15,10,0,14,8,0,12,17,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x21356a18b4992d0714830941478c41862083102),(137,p 0x21356a18b4972d0714830841478c41862083102),(409,p 0x1d356a18b497290712830841478c41852082902),(273,p 0xc98b50b5a4a92838841858841842082102),(136,p 0x325ad444841c2108),(454,p 0x16b5884202108)] ?_
  decide +kernel

theorem step140820 : Forces 17 181 17 [1,3,16,0,9,15,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164141⟩, True.intro⟩, True.intro⟩, step164142⟩, True.intro⟩, step164143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140821 : Forces 17 181 17 [1,3,0,16,9,15,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step164144 : Forces 17 181 18 [1,3,0,0,9,15,10,16,14,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step174580 : Forces 17 181 19 [1,3,17,0,9,15,10,16,14,8,0,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174581 : Forces 17 181 19 [1,3,17,18,9,15,10,16,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step174582 : Forces 17 181 19 [1,3,17,0,9,15,10,16,14,8,18,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 30 ?_
  decide +kernel

theorem step174583 : Forces 17 181 19 [1,3,17,0,9,15,10,16,14,8,0,12,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step164145 : Forces 17 181 18 [1,3,17,0,9,15,10,16,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174582⟩, True.intro⟩, step174583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164146 : Forces 17 181 18 [1,3,0,17,9,15,10,16,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step164147 : Forces 17 181 18 [1,3,0,0,9,15,10,16,14,8,17,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164148 : Forces 17 181 18 [1,3,0,0,9,15,10,16,14,8,0,12,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step140822 : Forces 17 181 17 [1,3,0,0,9,15,10,16,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164145⟩, step164146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164147⟩, True.intro⟩, step164148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140823 : Forces 17 181 17 [1,3,0,0,9,15,10,0,14,8,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step140824 : Forces 17 181 17 [1,3,0,0,9,15,10,0,14,8,0,12,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111470 : Forces 17 181 16 [1,3,0,0,9,15,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140820⟩, step140821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140822⟩, True.intro⟩, True.intro⟩, step140823⟩, True.intro⟩, step140824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111471 : Forces 17 181 16 [1,3,0,0,9,0,10,15,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step140825 : Forces 17 181 17 [1,3,0,0,9,0,10,0,14,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140826 : Forces 17 181 17 [1,3,16,0,9,0,10,0,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step140827 : Forces 17 181 17 [1,3,0,16,9,0,10,0,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x10a0d6106ac835435a932620e54a31441883c718838c2),(1,p 0x10a0d6106ac835435a9325a0e54931441883c718838c2),(7,p 0x42835835ab2e520e44831439882c518828c2),(2,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step140828 : Forces 17 181 17 [1,3,0,0,9,16,10,0,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step164149 : Forces 17 181 18 [1,3,0,0,9,0,10,16,14,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step164150 : Forces 17 181 18 [1,3,17,0,9,0,10,16,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831468a41852082902)] ?_
  decide +kernel

theorem step164151 : Forces 17 181 18 [1,3,0,17,9,0,10,16,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step164152 : Forces 17 181 18 [1,3,0,0,9,17,10,16,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164153 : Forces 17 181 18 [1,3,0,0,9,0,10,16,14,8,15,12,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step140829 : Forces 17 181 17 [1,3,0,0,9,0,10,16,14,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164150⟩, step164151⟩, True.intro⟩, step164152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140830 : Forces 17 181 17 [1,3,0,0,9,0,10,0,14,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step111472 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140826⟩, step140827⟩, True.intro⟩, step140828⟩, True.intro⟩, step140829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111473 : Forces 17 181 16 [1,3,0,0,9,0,10,0,14,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89391 : Forces 17 181 15 [1,3,0,0,9,0,10,0,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111468⟩, step111469⟩, True.intro⟩, step111470⟩, True.intro⟩, step111471⟩, True.intro⟩, True.intro⟩, step111472⟩, True.intro⟩, step111473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111474 : Forces 17 181 16 [1,3,0,0,9,0,10,0,0,8,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step111475 : Forces 17 181 16 [1,3,15,0,9,0,10,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step111476 : Forces 17 181 16 [1,3,0,15,9,0,10,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 9996 [(208,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(729,p 0x10a0d60d6accae520e44831439882c518828c2),(105,p 0x6b5a55121071e318a1c318818c2),(104,p 0x8420318c)] ?_
  decide +kernel

theorem step111477 : Forces 17 181 16 [1,3,0,0,9,15,10,0,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step140831 : Forces 17 181 17 [1,3,0,0,9,0,10,15,0,8,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step164154 : Forces 17 181 18 [1,3,16,0,9,0,10,15,0,8,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x426b585ca4a04a4e44731458841842082102),(4,p 0xd6b452523c63142108),(2,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step164155 : Forces 17 181 18 [1,3,16,17,9,0,10,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164156 : Forces 17 181 18 [1,3,16,0,9,17,10,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164157 : Forces 17 181 18 [1,3,16,0,9,0,10,15,17,8,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step164158 : Forces 17 181 18 [1,3,16,0,9,0,10,15,0,8,14,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e54931478c41862083102),(4,p 0x64b4a05a4e54831478c41862083102),(12,p 0x64b4a0524e4c831478c41852082902),(8,p 0x5ca4a04a4e44731458841842082102),(4,p 0x52523c63142108),(2,p 0x1294863182108)] ?_
  decide +kernel

theorem step140832 : Forces 17 181 17 [1,3,16,0,9,0,10,15,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164155⟩, True.intro⟩, step164156⟩, True.intro⟩, True.intro⟩, step164157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140833 : Forces 17 181 17 [1,3,0,16,9,0,10,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step140834 : Forces 17 181 17 [1,3,0,0,9,16,10,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step164159 : Forces 17 181 18 [1,3,0,0,9,0,10,15,16,8,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step174584 : Forces 17 181 19 [1,3,17,0,9,0,10,15,16,8,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step174585 : Forces 17 181 19 [1,3,17,18,9,0,10,15,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 38 ?_
  decide +kernel

theorem step177291 : Forces 17 181 20 [1,3,17,0,9,18,10,15,16,8,14,12,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177292 : Forces 17 181 20 [1,3,17,19,9,18,10,15,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 39 ?_
  decide +kernel

theorem step177293 : Forces 17 181 20 [1,3,17,0,9,18,10,15,16,8,14,12,19,6,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step174586 : Forces 17 181 19 [1,3,17,0,9,18,10,15,16,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174587 : Forces 17 181 19 [1,3,17,0,9,0,10,15,16,8,14,12,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164160 : Forces 17 181 18 [1,3,17,0,9,0,10,15,16,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174585⟩, True.intro⟩, step174586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164161 : Forces 17 181 18 [1,3,0,17,9,0,10,15,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164162 : Forces 17 181 18 [1,3,0,0,9,17,10,15,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164163 : Forces 17 181 18 [1,3,0,0,9,0,10,15,16,8,14,12,17,6,5,2] [] Required := by
  refine collision 6 10 10 14 49 ?_
  decide +kernel

theorem step140835 : Forces 17 181 17 [1,3,0,0,9,0,10,15,16,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164160⟩, step164161⟩, True.intro⟩, step164162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140836 : Forces 17 181 17 [1,3,0,0,9,0,10,15,0,8,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step111478 : Forces 17 181 16 [1,3,0,0,9,0,10,15,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140832⟩, step140833⟩, True.intro⟩, step140834⟩, True.intro⟩, True.intro⟩, step140835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140837 : Forces 17 181 17 [1,3,0,0,9,0,10,0,15,8,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140838 : Forces 17 181 17 [1,3,16,0,9,0,10,0,15,8,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step140839 : Forces 17 181 17 [1,3,0,16,9,0,10,0,15,8,14,12,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x10a0d6106ac835435a932620e54a31441883c718838c2),(1,p 0x10a0d6106ac835435a9325a0e54931441883c718838c2),(7,p 0x42835835ab2e520e44831439882c518828c2),(2,p 0x1ad69121071e318a1c318818c2)] ?_
  decide +kernel

theorem step140840 : Forces 17 181 17 [1,3,0,0,9,16,10,0,15,8,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step140841 : Forces 17 181 17 [1,3,0,0,9,0,10,16,15,8,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step140842 : Forces 17 181 17 [1,3,0,0,9,0,10,0,15,8,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step111479 : Forces 17 181 16 [1,3,0,0,9,0,10,0,15,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140838⟩, step140839⟩, True.intro⟩, step140840⟩, True.intro⟩, step140841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111480 : Forces 17 181 16 [1,3,0,0,9,0,10,0,0,8,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89392 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111475⟩, step111476⟩, True.intro⟩, step111477⟩, True.intro⟩, step111478⟩, step111479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89393 : Forces 17 181 15 [1,3,0,0,9,0,10,0,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71552 : Forces 17 181 14 [1,3,0,0,9,0,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89387⟩, step89388⟩, True.intro⟩, step89389⟩, True.intro⟩, step89390⟩, step89391⟩, True.intro⟩, step89392⟩, True.intro⟩, step89393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53196 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71552
  decide +kernel

theorem step53197 : Forces 17 181 13 [1,3,0,0,9,0,10,0,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 10000 [(800,p 0x42e9ab5195ca41c990628f34518828c2),(133,p 0x36c98b51754941c88e628b24418820c2),(134,p 0x32c96b51754841c78e628b1c318818c2),(133,p 0x32c96b51544841c78c62891c318818c2),(133,p 0x32b96b51544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53198 : Forces 17 181 13 [1,3,0,0,9,0,0,10,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282ea92628f34618830c2),(4,p 0x10c309ab5192d282ea90628f34618830c2),(12,p 0x10c2e9ab5192d282a990628f34518828c2),(8,p 0x10b6c98b51729282688e628b24418820c2),(4,p 0x36cb25ad429292278c62891c318818c2),(2,p 0x36c96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step53199 : Forces 17 181 13 [1,3,12,0,9,0,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step53200 : Forces 17 181 13 [1,3,0,12,9,0,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(166,p 0x86184e5a8c989417549314418834618830c2),(539,p 0x86174d5a8c9694154c8314398834518828c2),(42,p 0x8616cc5a8c9694154c831439882c518828c2),(124,p 0x85d64c5a8b96941544831439882c518828c2),(125,p 0x85b64c5a8b96941344731431882c518828c2)] ?_
  decide +kernel

theorem step89394 : Forces 17 181 15 [1,3,0,0,9,12,0,10,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89395 : Forces 17 181 15 [1,3,14,0,9,12,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step89396 : Forces 17 181 15 [1,3,0,14,9,12,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x430c272d464c4a0b94730939441c834618830c2),(278,p 0x430ba62d464b4a0a92730839439c834618830c2),(185,p 0x21759316a2e52504c839839ca24418820c2),(186,p 0x216d9316a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step111481 : Forces 17 181 16 [1,3,0,0,9,12,14,10,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step111482 : Forces 17 181 16 [1,3,15,0,9,12,14,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a42108)] ?_
  decide +kernel

theorem step111483 : Forces 17 181 16 [1,3,0,15,9,12,14,10,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step111484 : Forces 17 181 16 [1,3,0,0,9,12,14,10,15,8,0,0,0,6,5,2] [] Required := by
  refine priced 10005 [(313,p 0x8618505a862d2316816b39134618830c2),(104,p 0x8617cd5a862d2316816b39134618830c2),(208,p 0x430b262d42d6916b40f2c518828c2),(1042,p 0xeb2b96b50b1c318818c2)] ?_
  decide +kernel

theorem step140843 : Forces 17 181 17 [1,3,0,0,9,12,14,10,0,8,15,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step140844 : Forces 17 181 17 [1,3,16,0,9,12,14,10,0,8,15,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step140845 : Forces 17 181 17 [1,3,0,16,9,12,14,10,0,8,15,0,0,6,5,2] [] Required := by
  refine priced 5002 [(230,p 0x861418b1cc519312816938a4984a4a34618830c2),(115,p 0x2184d62c63145cb4a0524e2c518828c2),(115,p 0x2174c62c63145cb4a04a4e2c518828c2),(57,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step140846 : Forces 17 181 17 [1,3,0,0,9,12,14,10,16,8,15,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step164164 : Forces 17 181 18 [1,3,0,0,9,12,14,10,0,8,15,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step164165 : Forces 17 181 18 [1,3,17,0,9,12,14,10,0,8,15,16,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164166 : Forces 17 181 18 [1,3,0,17,9,12,14,10,0,8,15,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164167 : Forces 17 181 18 [1,3,0,0,9,12,14,10,17,8,15,16,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step164168 : Forces 17 181 18 [1,3,0,0,9,12,14,10,0,8,15,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140847 : Forces 17 181 17 [1,3,0,0,9,12,14,10,0,8,15,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164165⟩, step164166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140848 : Forces 17 181 17 [1,3,0,0,9,12,14,10,0,8,15,0,16,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731464b4a05a4e292612929134618830c2),(2,p 0xc630a92940b1c318818c2),(1,p 0x318c1294891c318818c2)] ?_
  decide +kernel

theorem step111485 : Forces 17 181 16 [1,3,0,0,9,12,14,10,0,8,15,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140844⟩, step140845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140846⟩, True.intro⟩, True.intro⟩, step140847⟩, step140848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140849 : Forces 17 181 17 [1,3,0,0,9,12,14,10,0,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step140850 : Forces 17 181 17 [1,3,16,0,9,12,14,10,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step140851 : Forces 17 181 17 [1,3,0,16,9,12,14,10,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 10007 [(313,p 0x8506b109cb519312816938a4984a4a34618830c2),(312,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(313,p 0x2141ac3662d45cb4a0524e2c518828c2),(624,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step140852 : Forces 17 181 17 [1,3,0,0,9,12,14,10,16,8,0,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step140853 : Forces 17 181 17 [1,3,0,0,9,12,14,10,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step140854 : Forces 17 181 17 [1,3,0,0,9,12,14,10,0,8,0,15,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d464c4a05a4e292612928f34618830c2),(51,p 0x21356a325a502d2714930f34618830c2),(100,p 0x1f316a325a502d2712930f34518828c2),(244,p 0x1d316a325a50292712930f34518828c2),(99,p 0x1d316a325a50292712930f2c518828c2),(300,p 0xc98b517292812938d24418820c2),(191,p 0x64b5a8a92940b24318818c2),(4,p 0x64b5a8a92940b1c318818c2),(4,p 0x192d6a14948b1c318818c2),(144,p 0x192d6a1494891c318818c2),(78,p 0x2d6b1294891c318818c2),(27,p 0x5ad625291218c6)] ?_
  decide +kernel

theorem step111486 : Forces 17 181 16 [1,3,0,0,9,12,14,10,0,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140850⟩, step140851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140852⟩, True.intro⟩, step140853⟩, True.intro⟩, step140854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111487 : Forces 17 181 16 [1,3,0,0,9,12,14,10,0,8,0,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89397 : Forces 17 181 15 [1,3,0,0,9,12,14,10,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111482⟩, step111483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111484⟩, True.intro⟩, step111485⟩, step111486⟩, step111487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89398 : Forces 17 181 15 [1,3,0,0,9,12,0,10,14,8,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x430c272d4316918b41728e612729134618830c2),(392,p 0x430b662d4316916b41524e610728d2c518828c2),(196,p 0x7595cb5a888e730b1c318818c2),(196,p 0x1d6572d6a0e738b1c318818c2),(197,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111488 : Forces 17 181 16 [1,3,0,0,9,12,0,10,0,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step111489 : Forces 17 181 16 [1,3,15,0,9,12,0,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step111490 : Forces 17 181 16 [1,3,0,15,9,12,0,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c731464c4a0b94730939441c834618830c2),(95,p 0x2184e62c6b1464b4a0a92730839439c834618830c2),(191,p 0x10ba6316318a2e52504c839841ca2c518828c2),(190,p 0x10b66316318a2e525044839839ca24418820c2),(96,p 0x3a63185494a039ce1c318818c2)] ?_
  decide +kernel

theorem step140855 : Forces 17 181 17 [1,3,0,0,9,12,15,10,0,8,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step140856 : Forces 17 181 17 [1,3,16,0,9,12,15,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step140857 : Forces 17 181 17 [1,3,0,16,9,12,15,10,0,8,14,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step140858 : Forces 17 181 17 [1,3,0,0,9,12,15,10,16,8,14,0,0,6,5,2] [] Required := by
  refine priced 10004 [(139,p 0x2185062c8314358918c41134618830c2),(278,p 0x2185062c7314318918c41134618830c2),(416,p 0x85b318b18c50d24418820c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step140859 : Forces 17 181 17 [1,3,0,0,9,12,15,10,0,8,14,16,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step140860 : Forces 17 181 17 [1,3,0,0,9,12,15,10,0,8,14,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111491 : Forces 17 181 16 [1,3,0,0,9,12,15,10,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140856⟩, step140857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140858⟩, True.intro⟩, True.intro⟩, step140859⟩, step140860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111492 : Forces 17 181 16 [1,3,0,0,9,12,0,10,15,8,14,0,0,6,5,2] [] Required := by
  refine priced 10002 [(566,p 0x2185062c7314318918c41728e612729134618830c2),(126,p 0x85d318b18c51520e610728d2c518828c2),(189,p 0x2164c62c88e730b1c318818c2),(62,p 0x1d318c0e738b1c318818c2),(441,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step111493 : Forces 17 181 16 [1,3,0,0,9,12,0,10,0,8,14,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step111494 : Forces 17 181 16 [1,3,0,0,9,12,0,10,0,8,14,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89399 : Forces 17 181 15 [1,3,0,0,9,12,0,10,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111489⟩, step111490⟩, True.intro⟩, True.intro⟩, step111491⟩, True.intro⟩, step111492⟩, True.intro⟩, True.intro⟩, step111493⟩, step111494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111495 : Forces 17 181 16 [1,3,0,0,9,12,0,10,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111496 : Forces 17 181 16 [1,3,15,0,9,12,0,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step111497 : Forces 17 181 16 [1,3,0,15,9,12,0,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(435,p 0x2141ac3a62d464b4a0a92730839439c834518828c2),(434,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step140861 : Forces 17 181 17 [1,3,0,0,9,12,15,10,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step140862 : Forces 17 181 17 [1,3,16,0,9,12,15,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step140863 : Forces 17 181 17 [1,3,0,16,9,12,15,10,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step140864 : Forces 17 181 17 [1,3,0,0,9,12,15,10,16,8,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(451,p 0x42835884e5a862d2316816b39134618830c2),(75,p 0x2141ac3662d42d6916b40d2c518828c2),(76,p 0x2141ac3262d42d6916b40d2c518828c2),(75,p 0x2141ac3262d42d6916b40d2c418820c2),(902,p 0xe6b4b96b50b1c318818c2)] ?_
  decide +kernel

theorem step164169 : Forces 17 181 18 [1,3,0,0,9,12,15,10,0,8,16,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step164170 : Forces 17 181 18 [1,3,17,0,9,12,15,10,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164171 : Forces 17 181 18 [1,3,0,17,9,12,15,10,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step164172 : Forces 17 181 18 [1,3,0,0,9,12,15,10,17,8,16,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step164173 : Forces 17 181 18 [1,3,0,0,9,12,15,10,0,8,16,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step140865 : Forces 17 181 17 [1,3,0,0,9,12,15,10,0,8,16,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164170⟩, step164171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140866 : Forces 17 181 17 [1,3,0,0,9,12,15,10,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111498 : Forces 17 181 16 [1,3,0,0,9,12,15,10,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140862⟩, step140863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140864⟩, True.intro⟩, step140865⟩, True.intro⟩, step140866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140867 : Forces 17 181 17 [1,3,0,0,9,12,0,10,15,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step140868 : Forces 17 181 17 [1,3,16,0,9,12,0,10,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step140869 : Forces 17 181 17 [1,3,0,16,9,12,0,10,15,8,0,14,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step140870 : Forces 17 181 17 [1,3,0,0,9,12,16,10,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(451,p 0x42835884e5a862d2316816b39134618830c2),(75,p 0x2141ac3662d42d6916b40d2c518828c2),(76,p 0x2141ac3262d42d6916b40d2c518828c2),(75,p 0x2141ac3262d42d6916b40d2c418820c2),(902,p 0xe6b4b96b50b1c318818c2)] ?_
  decide +kernel

theorem step140871 : Forces 17 181 17 [1,3,0,0,9,12,0,10,15,8,16,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51728e612729134618830c2),(666,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step140872 : Forces 17 181 17 [1,3,0,0,9,12,0,10,15,8,0,14,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d4316918b41728e612728f34618830c2),(51,p 0x426ad4316916b41728e610728f34618830c2),(100,p 0x3e62d4316916b41724e610728f34518828c2),(244,p 0x3a62d4316916b41524e610728f34518828c2),(99,p 0x3a62d4316916b41524e610728f2c518828c2),(300,p 0x19316a16b49320e60e728d24418820c2),(191,p 0x64b5a888e730b24318818c2),(8,p 0x64b5a888e730b1c318818c2),(144,p 0x64b5a888e73091c318818c2),(78,p 0x2d6b0e73891c318818c2),(27,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step111499 : Forces 17 181 16 [1,3,0,0,9,12,0,10,15,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140868⟩, step140869⟩, True.intro⟩, True.intro⟩, step140870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140871⟩, True.intro⟩, step140872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111500 : Forces 17 181 16 [1,3,0,0,9,12,0,10,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step111501 : Forces 17 181 16 [1,3,0,0,9,12,0,10,0,8,0,14,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89400 : Forces 17 181 15 [1,3,0,0,9,12,0,10,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111496⟩, step111497⟩, True.intro⟩, True.intro⟩, step111498⟩, True.intro⟩, step111499⟩, True.intro⟩, step111500⟩, True.intro⟩, step111501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89401 : Forces 17 181 15 [1,3,0,0,9,12,0,10,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a8c96941524e610728f34518828c2),(1,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71553 : Forces 17 181 14 [1,3,0,0,9,12,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89395⟩, step89396⟩, True.intro⟩, True.intro⟩, step89397⟩, True.intro⟩, step89398⟩, True.intro⟩, step89399⟩, step89400⟩, step89401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53201 : Forces 17 181 13 [1,3,0,0,9,12,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71553
  decide +kernel

end Pure17L181
