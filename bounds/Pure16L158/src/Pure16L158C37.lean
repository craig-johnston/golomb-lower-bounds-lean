import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6242 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,9,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(4,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51754941c88e628b24418820c2),(2,p 0x3dad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step11643 : Forces 16 158 13 [1,3,11,0,6,0,8,0,0,9,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step11644 : Forces 16 158 13 [1,3,11,12,6,0,8,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step11645 : Forces 16 158 13 [1,3,11,0,6,12,8,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 9998 [(481,p 0x1f3dac3e7ad46d92d0714830a41488e41872083902),(54,p 0x1f3dac3e7ad4657290714830941478e41872083902),(26,p 0x1f3dac3662d45d5290710830841468a41852082902),(722,p 0x7cd6b0b96b51544841c2108),(27,p 0xd6b44a52)] ?_
  decide +kernel

theorem step17078 : Forces 16 158 14 [1,3,11,0,6,0,8,12,0,9,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step17079 : Forces 16 158 14 [1,3,11,13,6,0,8,12,0,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step17080 : Forces 16 158 14 [1,3,11,0,6,13,8,12,0,9,0,10,0,5,2] [] Required := by
  refine priced 10001 [(469,p 0xf9ed61f3d6a3262502d2714930a49488e41872083902),(156,p 0xf9ed61f3d6a325a502d2714930949478c41862083102),(781,p 0x1ed68b5ac4a52),(157,p 0xd6b44a52)] ?_
  decide +kernel

theorem step17081 : Forces 16 158 14 [1,3,11,0,6,0,8,12,13,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(182,p 0xf9ed61f3d6a18b48c5a05ace54a31478c41862083102),(545,p 0x7cf6b0f98b50c5a45ad04c831468a41852082902),(303,p 0x3e7b586cc5a85ad244831468a41852082902),(788,p 0xd6b4318c)] ?_
  decide +kernel

theorem step17082 : Forces 16 158 14 [1,3,11,0,6,0,8,12,0,9,13,10,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0xf9ed60f6ac7b5464b4a05a4e54931478c41862083102),(107,p 0xf9ed60f6ac7b5464b4a05a4e4c831478c41852082902),(323,p 0xf9ed60f6ac6b5464b4a0524e4c831478c41852082902),(107,p 0xf9ed60f6ac6b5464b4a0524e4c831468a41852082902),(108,p 0x1f39ac2a4a503c63142108)] ?_
  decide +kernel

theorem step17083 : Forces 16 158 14 [1,3,11,0,6,0,8,12,0,9,0,10,13,5,2] [] Required := by
  refine collision 6 8 12 15 20 ?_
  decide +kernel

theorem step11646 : Forces 16 158 13 [1,3,11,0,6,0,8,12,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17079⟩, True.intro⟩, step17080⟩, True.intro⟩, True.intro⟩, step17081⟩, True.intro⟩, step17082⟩, True.intro⟩, step17083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17084 : Forces 16 158 14 [1,3,11,0,6,0,8,0,12,9,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17085 : Forces 16 158 14 [1,3,11,13,6,0,8,0,12,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17086 : Forces 16 158 14 [1,3,11,0,6,13,8,0,12,9,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step17087 : Forces 16 158 14 [1,3,11,0,6,0,8,13,12,9,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step17088 : Forces 16 158 14 [1,3,11,0,6,0,8,0,12,9,13,10,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17089 : Forces 16 158 14 [1,3,11,0,6,0,8,0,12,9,0,10,13,5,2] [] Required := by
  refine priced 9999 [(571,p 0x3e6ad431692a520e4c831468a41852082902),(286,p 0x3662d42d692a520e44831468a41852082902),(572,p 0x64b5a8990838f1cc5162106),(285,p 0x192d6a26420e3c73142908)] ?_
  decide +kernel

theorem step11647 : Forces 16 158 13 [1,3,11,0,6,0,8,0,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17085⟩, True.intro⟩, step17086⟩, True.intro⟩, step17087⟩, True.intro⟩, True.intro⟩, step17088⟩, True.intro⟩, step17089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11648 : Forces 16 158 13 [1,3,11,0,6,0,8,0,0,9,12,10,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(124,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(247,p 0x1f3dac1ed58d6a8cae520e4c831478c41852082902),(123,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902),(124,p 0x7b5a4c8420318c)] ?_
  decide +kernel

theorem step11649 : Forces 16 158 13 [1,3,11,0,6,0,8,0,0,9,0,10,12,5,2] [] Required := by
  refine priced 9999 [(417,p 0x7cd5a8baa520e44831468a41852082902),(416,p 0x6cc5a8baa520e44731458a41842082102),(1250,p 0x192d6a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step6243 : Forces 16 158 12 [1,3,11,0,6,0,8,0,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11644⟩, True.intro⟩, step11645⟩, True.intro⟩, step11646⟩, step11647⟩, True.intro⟩, step11648⟩, True.intro⟩, step11649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6244 : Forces 16 158 12 [1,3,0,11,6,0,8,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 1667 [(145,p 0x3e7b587cd5a8cae520e4c8314398834518828c2),(24,p 0x3e7b5864b5a8aaa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step6245 : Forces 16 158 12 [1,3,0,0,6,11,8,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(63,p 0x3e7b587cf5a8cae5a0e29061482913c718838c2),(566,p 0x3e7b587cf5a8cae5a0e290612828f34618830c2),(63,p 0x3e7b587cf5a8cae520e290612828f34618830c2),(189,p 0x3e73582d6b2a990838b1c318818c2),(188,p 0x3e6b582d6b2a890838b1c318818c2),(63,p 0x94a418c6)] ?_
  decide +kernel

theorem step6246 : Forces 16 158 12 [1,3,0,0,6,0,8,11,0,9,0,10,0,5,2] [] Required := by
  refine priced 999997 [(13245,p 0x3e7b587cf5a8c98940b49ca9462913c618830c2),(36424,p 0x3e7b587cd5a8c96940a49c992628f2c518828c2),(46357,p 0x3e7b587cc5a8b94940a49c990628d2c518828c2),(9934,p 0x1f3dac325ad45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step11650 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,9,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17090 : Forces 16 158 14 [1,3,12,0,6,0,8,0,11,9,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17091 : Forces 16 158 14 [1,3,12,13,6,0,8,0,11,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17092 : Forces 16 158 14 [1,3,12,0,6,13,8,0,11,9,0,10,0,5,2] [] Required := by
  refine priced 10006 [(215,p 0xf9ed61f3d6a1eb4992d0714830a41488e41872083902),(323,p 0xf9ed61f3d6a1ab4972d0714830a41488e41872083902),(430,p 0x1f3dac325ad44c841c2908)] ?_
  decide +kernel

theorem step17093 : Forces 16 158 14 [1,3,12,0,6,0,8,13,11,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x7cf6b0f9ab50c5a45ad04c931478a41852082902),(286,p 0x3e7b586cc5a85ad24c831468a41852082902),(143,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17094 : Forces 16 158 14 [1,3,12,0,6,0,8,0,11,9,13,10,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17095 : Forces 16 158 14 [1,3,12,0,6,0,8,0,11,9,0,10,13,5,2] [] Required := by
  refine collision 8 10 12 15 20 ?_
  decide +kernel

theorem step11651 : Forces 16 158 13 [1,3,12,0,6,0,8,0,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17091⟩, True.intro⟩, step17092⟩, True.intro⟩, step17093⟩, True.intro⟩, True.intro⟩, step17094⟩, True.intro⟩, step17095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11652 : Forces 16 158 13 [1,3,0,12,6,0,8,0,11,9,0,10,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x1f3dac3e6ad431692e520e54931441883c718838c2),(784,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(54,p 0x1f3dac3e6ad431692a520e4c8314398834518828c2),(81,p 0xf9ed6192d6a2a4a0e447314398834518828c2)] ?_
  decide +kernel

theorem step11653 : Forces 16 158 13 [1,3,0,0,6,12,8,0,11,9,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step11654 : Forces 16 158 13 [1,3,0,0,6,0,8,12,11,9,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step11655 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,9,12,10,0,5,2] [] Required := by
  refine priced 9998 [(128,p 0x1f3dac1ed58f6a86b525cb41ca94628f3c618830c2),(128,p 0x1f3dac1ed58f6a86b525cb41ca92628f34618830c2),(257,p 0xf9ed60f6ac6b545ca41c992628f34518828c2),(128,p 0x7cf6b07b565ca41c890628d2c518828c2),(256,p 0x7cf6b0735654a41c890628d2c518828c2),(129,p 0x3e6b584c841c78c628b1c318818c2),(128,p 0x7b5a21081a318a1c318818c2)] ?_
  decide +kernel

theorem step11656 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,9,0,10,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(209,p 0x64b5a85ad254941c88e628b24418820c2),(208,p 0x325ad44c941c78e628b1c318818c2),(208,p 0x5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6247 : Forces 16 158 12 [1,3,0,0,6,0,8,0,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11651⟩, step11652⟩, True.intro⟩, step11653⟩, True.intro⟩, step11654⟩, True.intro⟩, True.intro⟩, step11655⟩, True.intro⟩, step11656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6248 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,9,11,10,0,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3e7b583dab1ed5195cb41ca92628f34618830c2),(555,p 0x3e7b583dab1ad5195ca41c990628f34518828c2),(139,p 0x1f3dac1cd59754941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6249 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,9,0,10,11,5,2] [] Required := by
  refine priced 10001 [(526,p 0xf9cb51954a41c990628f2c518828c2),(527,p 0xd98b51754a41c88e628d2c418820c2),(526,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2767 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step6242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6243⟩, step6244⟩, True.intro⟩, step6245⟩, True.intro⟩, step6246⟩, step6247⟩, True.intro⟩, step6248⟩, True.intro⟩, step6249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6250 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,9,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step6251 : Forces 16 158 12 [1,3,11,0,6,0,8,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6252 : Forces 16 158 12 [1,3,0,11,6,0,8,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 12 15 17 ?_
  decide +kernel

theorem step6253 : Forces 16 158 12 [1,3,0,0,6,11,8,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6254 : Forces 16 158 12 [1,3,0,0,6,0,8,11,0,9,0,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step11657 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,9,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11658 : Forces 16 158 13 [1,3,12,0,6,0,8,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11659 : Forces 16 158 13 [1,3,0,12,6,0,8,0,11,9,0,0,10,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step11660 : Forces 16 158 13 [1,3,0,0,6,12,8,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step11661 : Forces 16 158 13 [1,3,0,0,6,0,8,12,11,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step11662 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,9,12,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec58d62863125ca41c990628f2c518828c2),(834,p 0x631844841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step11663 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,9,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(209,p 0x64b5a85ad254941c88e628b24418820c2),(208,p 0x325ad44c941c78e628b1c318818c2),(208,p 0x5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6255 : Forces 16 158 12 [1,3,0,0,6,0,8,0,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step11657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11658⟩, step11659⟩, True.intro⟩, step11660⟩, True.intro⟩, step11661⟩, True.intro⟩, True.intro⟩, step11662⟩, step11663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6256 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,9,11,0,10,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f3d8b1ec5195cb41c992628f34618830c2),(357,p 0x1f3d8b1ec5195cb41c990628f34518828c2),(357,p 0x18c6154c841c78c628b1c318818c2),(358,p 0x18c61544841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step6257 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,9,0,11,10,5,2] [] Required := by
  refine priced 10001 [(526,p 0xf9cb51954a41c990628f2c518828c2),(527,p 0xd98b51754a41c88e628d2c418820c2),(526,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2768 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step6250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6251⟩, step6252⟩, True.intro⟩, step6253⟩, True.intro⟩, step6254⟩, step6255⟩, True.intro⟩, step6256⟩, step6257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2769 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d95cb41ca92628f34618830c2),(4,p 0xfbe7b166d95ca41c990628f34518828c2),(4,p 0xfbe63165d754941c88e628b24418820c2),(2,p 0x3e631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step6258 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ecae5a0e54931478c41862083102),(4,p 0x7df3d8b36cae520e4c831478c41852082902),(4,p 0x7df318b2ebaa4a0e44731458841842082102),(2,p 0x1f318c2a99084063182108)] ?_
  decide +kernel

theorem step6259 : Forces 16 158 12 [1,3,10,11,6,0,8,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f6572d072a498a1cc40c61863083182),(4,p 0xfbe7b166d95ca41c99062873103186),(4,p 0x3ef98c5975d5250722398a),(2,p 0xf98c6154c8420318c)] ?_
  decide +kernel

theorem step6260 : Forces 16 158 12 [1,3,10,0,6,11,8,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x3ef9ec59f6572d0714830941478c41862083102),(1,p 0x3ef9ec59b657290712830841478c41852082902),(1,p 0xf98c6154c84202108)] ?_
  decide +kernel

theorem step6261 : Forces 16 158 12 [1,3,10,0,6,0,8,11,0,0,9,0,0,5,2] [] Required := by
  refine priced 9996 [(317,p 0x3ef9ec59f64b4a05a4e54931478c41862083102),(635,p 0x3ef9ec5995cb4a0524e4c831468a41852082902),(159,p 0x1f318c2e4a523c63142108)] ?_
  decide +kernel

theorem step11664 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step11665 : Forces 16 158 13 [1,3,10,12,6,0,8,0,11,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step11666 : Forces 16 158 13 [1,3,10,0,6,12,8,0,11,0,9,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step11667 : Forces 16 158 13 [1,3,10,0,6,0,8,12,11,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x1f7cf62cc98a48b5205a8e4c931478c41862083102),(741,p 0x1f7cf62cc98a48b520528e4c931468a41852082902),(123,p 0x1f318c14a5063182108),(741,p 0xd6b45294)] ?_
  decide +kernel

theorem step11668 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,12,9,0,0,5,2] [] Required := by
  refine priced 9999 [(286,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(285,p 0x1f7cf62c6b1431892e5a0e4c931478c41852082902),(286,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(857,p 0x6b5a)] ?_
  decide +kernel

theorem step11669 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,0,9,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step11670 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,0,9,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ac5992d492a4a0e44731468a41852082902),(2,p 0x318c14a508420318c),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step6262 : Forces 16 158 12 [1,3,10,0,6,0,8,0,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11665⟩, True.intro⟩, step11666⟩, True.intro⟩, step11667⟩, True.intro⟩, step11668⟩, True.intro⟩, step11669⟩, step11670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6263 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,11,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3ef9ec58f628cae5a0e4c931478c41862083102),(1,p 0x35ad264210)] ?_
  decide +kernel

theorem step6264 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,0,9,11,0,5,2] [] Required := by
  refine priced 10001 [(111,p 0x3e7b583dab3ecae5a0e54931478c41862083102),(778,p 0x3e7b583dab36cae520e4c831478c41852082902),(222,p 0xf9ad61755321071e318a)] ?_
  decide +kernel

theorem step6265 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a99084063182108)] ?_
  decide +kernel

theorem step2770 : Forces 16 158 11 [1,3,10,0,6,0,8,0,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6259⟩, True.intro⟩, step6260⟩, True.intro⟩, step6261⟩, step6262⟩, step6263⟩, True.intro⟩, step6264⟩, step6265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2771 : Forces 16 158 11 [1,3,0,10,6,0,8,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(15,p 0x7df3d8b3ecae5a0e54931441883c618830c2),(137,p 0x7df3d8b3ecae5a0e549314398834618830c2),(16,p 0x7df3d8b36cae5a0e4c9314398834618830c2),(686,p 0x7df3d8b36cae520e4c8314398834518828c2),(15,p 0x7df358b32bae520e4c8314398834518828c2),(91,p 0x7d9318b2ebae520e44731431882c518828c2),(16,p 0x1f318c2ebaa4a0e3c731431882c518828c2)] ?_
  decide +kernel

theorem step2772 : Forces 16 158 11 [1,3,0,0,6,10,8,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x7df3d8b3ecae5a0e290612828f34618830c2),(1,p 0x7df3d8b36cae520e250610828f34518828c2),(1,p 0x1f318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step2773 : Forces 16 158 11 [1,3,0,0,6,0,8,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(276,p 0x7df3d8b3ec96940b49ca92628f34618830c2),(17,p 0x7df3d8b36c96940b49c992628f34518828c2),(138,p 0x7df3d8b36c96940b49c990628f34518828c2),(17,p 0x7df3d8b36c96940b49c990628f2c518828c2),(104,p 0x7df3d8b36b96940b49c990628f2c518828c2),(86,p 0x7df3d8b32b96940b49c990628f2c518828c2),(155,p 0x7df3d8b32b96940a49c990628f2c518828c2),(17,p 0x7df3d8b32b96940a49c990628d2c518828c2),(104,p 0x7df3d8b32b96940a49c890628d2c518828c2),(224,p 0xf98c61525291a318a1c318818c2)] ?_
  decide +kernel

theorem step6266 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11671 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step11672 : Forces 16 158 13 [1,3,11,12,6,0,8,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step11673 : Forces 16 158 13 [1,3,11,0,6,12,8,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step11674 : Forces 16 158 13 [1,3,11,0,6,0,8,12,10,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x1f7cf62cc98a48b5205a8e4c931478c41862083102),(741,p 0x1f7cf62cc98a48b520528e4c931468a41852082902),(123,p 0x1f318c14a5063182108),(741,p 0xd6b45294)] ?_
  decide +kernel

theorem step11675 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,12,9,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x1f7cf62c7b1431892e5a0e4c931478c41862083102),(263,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(264,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step11676 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,0,9,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step17096 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,0,9,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step17097 : Forces 16 158 14 [1,3,11,13,6,0,8,0,10,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 12 15 19 ?_
  decide +kernel

theorem step17098 : Forces 16 158 14 [1,3,11,0,6,13,8,0,10,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 12 15 19 ?_
  decide +kernel

theorem step17099 : Forces 16 158 14 [1,3,11,0,6,0,8,13,10,0,9,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b520528e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step23662 : Forces 16 158 17 [1,3,11,0,6,0,8,0,10,13,9,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23663 : Forces 16 158 17 [1,3,11,16,6,0,8,0,10,13,9,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step23664 : Forces 16 158 17 [1,3,11,0,6,16,8,0,10,13,9,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step26052 : Forces 16 158 19 [1,3,11,0,6,0,8,16,10,13,9,0,12,5,2] [18] Required := by
  refine priced 118 [(4,p 0xf9ec58f628631254931478c41862083102),(4,p 0xf9ec58d62863124c831478c41852082902),(4,p 0x3e631644731458841842082102),(2,p 0x18c6063182108)] ?_
  decide +kernel

theorem step26053 : Forces 16 158 19 [1,3,11,18,6,0,8,16,10,13,9,0,12,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step26054 : Forces 16 158 19 [1,3,11,0,6,18,8,16,10,13,9,0,12,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step26055 : Forces 16 158 19 [1,3,11,0,6,0,8,16,10,13,9,18,12,5,2] [] Required := by
  refine collision 7 10 10 13 39 ?_
  decide +kernel

theorem step25423 : Forces 16 158 18 [1,3,11,0,6,0,8,16,10,13,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step26052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26053⟩, True.intro⟩, step26054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23665 : Forces 16 158 17 [1,3,11,0,6,0,8,16,10,13,9,0,12,5,2] [] Required := by
  refine advance 12 14 ?_ step25423
  decide +kernel

theorem step23666 : Forces 16 158 17 [1,3,11,0,6,0,8,0,10,13,9,16,12,5,2] [] Required := by
  refine priced 10001 [(220,p 0x325a0e54931478e41872083902),(549,p 0x2e520e4c831478a41852082902),(110,p 0x2a520e44831468a41852082902),(550,p 0x8420318c)] ?_
  decide +kernel

theorem step21779 : Forces 16 158 16 [1,3,11,0,6,0,8,0,10,13,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step23662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23663⟩, True.intro⟩, step23664⟩, True.intro⟩, step23665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19839 : Forces 16 158 15 [1,3,11,0,6,0,8,0,10,13,9,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step21779
  decide +kernel

theorem step17100 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,13,9,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step19839
  decide +kernel

theorem step17101 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,0,9,13,12,5,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3d4932620e5ca31488e41872083902),(11,p 0x1f31492e5a0e4c931478c41852082902),(706,p 0x1b31492e520e4c831478c41852082902),(11,p 0x1b31492e520e4c831468a41852082902),(70,p 0x192d492a520e4c831458a41842082102),(129,p 0x172949264a0e3c73142108)] ?_
  decide +kernel

theorem step11677 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step17096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17097⟩, True.intro⟩, step17098⟩, True.intro⟩, step17099⟩, True.intro⟩, step17100⟩, True.intro⟩, step17101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6267 : Forces 16 158 12 [1,3,11,0,6,0,8,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step11671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11672⟩, True.intro⟩, step11673⟩, True.intro⟩, step11674⟩, True.intro⟩, step11675⟩, True.intro⟩, step11676⟩, step11677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6268 : Forces 16 158 12 [1,3,0,11,6,0,8,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(113,p 0x3ef9ec59b31492e5a0e4c9314398834618830c2),(717,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(113,p 0x3ef9ac5992d492e520e4c8314398834518828c2),(38,p 0x3ec98c5972d492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step6269 : Forces 16 158 12 [1,3,0,0,6,11,8,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x3ef9ec59f31492e5a0e290612828f34618830c2),(2,p 0x3ef9ec59b31492e520e250610828f34518828c2),(1,p 0xf98c60a52899083891c318818c2),(1,p 0x3e6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step6270 : Forces 16 158 12 [1,3,0,0,6,0,8,11,10,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3ef9ec599314916a40b51c992628f2c518828c2),(477,p 0x3e6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step6271 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,11,9,0,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x3ef9ec58f6286b125cb41ca92628f3c618830c2),(322,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(161,p 0x3ef9ec58d62863125cb41c990628f2c518828c2),(162,p 0x3e63184c841c78c628b1c318818c2),(484,p 0xd6b418c6)] ?_
  decide +kernel

theorem step6272 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,0,9,11,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x3e7b583dab3e62925cb41ca92628f34618830c2),(38,p 0x3e7b583dab3662925ca41c992628f34518828c2),(647,p 0x3e7b583dab3662925ca41c990628f34518828c2),(38,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(76,p 0x3e7b5835ab325a9254941c88e62891c318818c2),(76,p 0x1f3dac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step11678 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,0,9,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11679 : Forces 16 158 13 [1,3,12,0,6,0,8,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11680 : Forces 16 158 13 [1,3,0,12,6,0,8,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 12 15 18 ?_
  decide +kernel

theorem step11681 : Forces 16 158 13 [1,3,0,0,6,12,8,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step11682 : Forces 16 158 13 [1,3,0,0,6,0,8,12,10,0,9,0,11,5,2] [] Required := by
  refine priced 9996 [(145,p 0xf9ec59f354918a40b51c992628f2c518828c2),(725,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(144,p 0xf9ec5992d4916a40b51c992628d2c518828c2)] ?_
  decide +kernel

theorem step11683 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,12,9,0,11,5,2] [] Required := by
  refine priced 25 [(1,p 0xf9ec58f62863125cb41c992628f34618830c2),(1,p 0xf9ec58d62863125ca41c990628f2c518828c2),(1,p 0x63184c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step11684 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,0,9,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6273 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step11678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11679⟩, step11680⟩, True.intro⟩, step11681⟩, True.intro⟩, step11682⟩, True.intro⟩, step11683⟩, True.intro⟩, step11684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2774 : Forces 16 158 11 [1,3,0,0,6,0,8,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step6266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6267⟩, step6268⟩, True.intro⟩, step6269⟩, True.intro⟩, step6270⟩, True.intro⟩, step6271⟩, True.intro⟩, step6272⟩, step6273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2775 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,10,9,0,0,5,2] [] Required := by
  refine priced 9996 [(202,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(370,p 0x7df3d8b1ec5195cb41c992628f34618830c2),(202,p 0x7df3d8b1ac5195cb41c990628f2c518828c2),(202,p 0xf98c61544841c68c628b1c318818c2),(68,p 0x3e631855121070c63091c318818c2),(67,p 0xf98c61321080c63091c318818c2),(101,p 0x35ad2642101c318818c2)] ?_
  decide +kernel

theorem step2776 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,0,9,10,0,5,2] [] Required := by
  refine priced 10000 [(175,p 0x7cf6b07b567d95cb41ca92628f34618830c2),(702,p 0x7cf6b07b566d95ca41c990628f34518828c2),(176,p 0xf9cd61755321071a318a1c318818c2)] ?_
  decide +kernel

theorem step6274 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,0,9,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41ca92628f34618830c2),(4,p 0x3e7b166d95ca41c990628f34518828c2),(4,p 0x3e63165d754941c88e628b24418820c2),(2,p 0x631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step6275 : Forces 16 158 12 [1,3,11,0,6,0,8,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6276 : Forces 16 158 12 [1,3,0,11,6,0,8,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 12 15 17 ?_
  decide +kernel

theorem step6277 : Forces 16 158 12 [1,3,0,0,6,11,8,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6278 : Forces 16 158 12 [1,3,0,0,6,0,8,11,0,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(114,p 0x1f3d8b3ec96940b49c992628f34518828c2),(795,p 0x1f3d8b36b96940a49c990628f2c518828c2),(284,p 0x18c6175494a078c628b1c318818c2),(227,p 0x63185c94a478c62891c318818c2),(57,p 0x63185494a4318c1c318818c2)] ?_
  decide +kernel

theorem step11685 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11686 : Forces 16 158 13 [1,3,12,0,6,0,8,0,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11687 : Forces 16 158 13 [1,3,0,12,6,0,8,0,11,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11688 : Forces 16 158 13 [1,3,0,0,6,12,8,0,11,0,9,0,10,5,2] [] Required := by
  refine priced 5001 [(294,p 0xf9ec59f31492e5a0e290612828f34618830c2),(59,p 0xf9ec5992d492e4a0e250610828f2c518828c2),(59,p 0xf9ec5972d492a4a0e250610828d2c418820c2),(176,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step11689 : Forces 16 158 13 [1,3,0,0,6,0,8,12,11,0,9,0,10,5,2] [] Required := by
  refine priced 9996 [(145,p 0xf9ec59f354918a40b51c992628f2c518828c2),(725,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(144,p 0xf9ec5992d4916a40b51c992628d2c518828c2)] ?_
  decide +kernel

theorem step11690 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,12,9,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0xf9ec58f62863125cb41c992628f34618830c2),(1,p 0xf9ec58d62863125ca41c990628f2c518828c2),(1,p 0x63184c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step11691 : Forces 16 158 13 [1,3,0,0,6,0,8,0,11,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6279 : Forces 16 158 12 [1,3,0,0,6,0,8,0,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step11685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11686⟩, step11687⟩, True.intro⟩, step11688⟩, True.intro⟩, step11689⟩, True.intro⟩, step11690⟩, True.intro⟩, step11691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6280 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,11,9,0,10,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f3d8b1ec5195cb41c992628f34618830c2),(357,p 0x1f3d8b1ec5195cb41c990628f34518828c2),(357,p 0x18c6154c841c78c628b1c318818c2),(358,p 0x18c61544841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step6281 : Forces 16 158 12 [1,3,0,0,6,0,8,0,0,0,9,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41ca92628f34618830c2),(4,p 0x6d95ca41c990628f34518828c2),(4,p 0x5d754941c88e628b24418820c2),(2,p 0x55321080c63091c318818c2)] ?_
  decide +kernel

theorem step2777 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step6274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6275⟩, step6276⟩, True.intro⟩, step6277⟩, True.intro⟩, step6278⟩, step6279⟩, step6280⟩, True.intro⟩, step6281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1236 : Forces 16 158 10 [1,3,0,0,6,0,8,0,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step2769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2770⟩, step2771⟩, True.intro⟩, step2772⟩, True.intro⟩, step2773⟩, step2774⟩, step2775⟩, True.intro⟩, step2776⟩, step2777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1237 : Forces 16 158 10 [1,3,0,0,6,0,8,0,0,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0xf9ed61f7db64b41ca9462913c718838c2),(727,p 0xf9ed61f65954a41c990628d2c518828c2),(182,p 0xf9ed6195d54c841c78e628b1c318818c2)] ?_
  decide +kernel

end Pure16L158
