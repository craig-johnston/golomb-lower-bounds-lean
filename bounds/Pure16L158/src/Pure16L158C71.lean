import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7183 : Forces 16 158 12 [1,3,0,0,8,0,6,0,10,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12728 : Forces 16 158 13 [1,3,11,0,8,0,6,0,10,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step12729 : Forces 16 158 13 [1,3,11,12,8,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step12730 : Forces 16 158 13 [1,3,11,0,8,12,6,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step12731 : Forces 16 158 13 [1,3,11,0,8,0,6,12,10,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step17675 : Forces 16 158 14 [1,3,11,0,8,0,6,0,10,9,12,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17676 : Forces 16 158 14 [1,3,11,13,8,0,6,0,10,9,12,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step17677 : Forces 16 158 14 [1,3,11,0,8,13,6,0,10,9,12,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step17678 : Forces 16 158 14 [1,3,11,0,8,0,6,13,10,9,12,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17679 : Forces 16 158 14 [1,3,11,0,8,0,6,0,10,9,12,13,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17680 : Forces 16 158 14 [1,3,11,0,8,0,6,0,10,9,12,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step12732 : Forces 16 158 13 [1,3,11,0,8,0,6,0,10,9,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step17675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17676⟩, True.intro⟩, step17677⟩, True.intro⟩, step17678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17679⟩, step17680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17681 : Forces 16 158 14 [1,3,11,0,8,0,6,0,10,9,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17682 : Forces 16 158 14 [1,3,11,13,8,0,6,0,10,9,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17683 : Forces 16 158 14 [1,3,11,0,8,13,6,0,10,9,0,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17684 : Forces 16 158 14 [1,3,11,0,8,0,6,13,10,9,0,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17685 : Forces 16 158 14 [1,3,11,0,8,0,6,0,10,9,13,12,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23999 : Forces 16 158 17 [1,3,11,0,8,0,6,0,10,9,0,12,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step24000 : Forces 16 158 17 [1,3,11,16,8,0,6,0,10,9,0,12,13,5,2] [] Required := by
  refine collision 1 4 11 14 30 ?_
  decide +kernel

theorem step24001 : Forces 16 158 17 [1,3,11,0,8,16,6,0,10,9,0,12,13,5,2] [] Required := by
  refine collision 4 7 11 14 30 ?_
  decide +kernel

theorem step24002 : Forces 16 158 17 [1,3,11,0,8,0,6,16,10,9,0,12,13,5,2] [] Required := by
  refine collision 6 9 11 15 32 ?_
  decide +kernel

theorem step24003 : Forces 16 158 17 [1,3,11,0,8,0,6,0,10,9,16,12,13,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step22150 : Forces 16 158 16 [1,3,11,0,8,0,6,0,10,9,0,12,13,5,2] [] Required := by
  refine splitGap ?_ step23999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24000⟩, True.intro⟩, step24001⟩, True.intro⟩, step24002⟩, True.intro⟩, True.intro⟩, step24003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20136 : Forces 16 158 15 [1,3,11,0,8,0,6,0,10,9,0,12,13,5,2] [] Required := by
  refine advance 0 3 ?_ step22150
  decide +kernel

theorem step17686 : Forces 16 158 14 [1,3,11,0,8,0,6,0,10,9,0,12,13,5,2] [] Required := by
  refine advance 1 3 ?_ step20136
  decide +kernel

theorem step12733 : Forces 16 158 13 [1,3,11,0,8,0,6,0,10,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17682⟩, True.intro⟩, step17683⟩, True.intro⟩, step17684⟩, True.intro⟩, True.intro⟩, step17685⟩, True.intro⟩, step17686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12734 : Forces 16 158 13 [1,3,11,0,8,0,6,0,10,9,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step7184 : Forces 16 158 12 [1,3,11,0,8,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12729⟩, True.intro⟩, step12730⟩, True.intro⟩, step12731⟩, True.intro⟩, True.intro⟩, step12732⟩, step12733⟩, step12734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7185 : Forces 16 158 12 [1,3,0,11,8,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step7186 : Forces 16 158 12 [1,3,0,0,8,11,6,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step7187 : Forces 16 158 12 [1,3,0,0,8,0,6,11,10,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x3efbe62d4316916b40b59c992628f2c518828c2),(666,p 0xfbec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step7188 : Forces 16 158 12 [1,3,0,0,8,0,6,0,10,9,11,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(3,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step12735 : Forces 16 158 13 [1,3,0,0,8,0,6,0,10,9,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17687 : Forces 16 158 14 [1,3,12,0,8,0,6,0,10,9,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17688 : Forces 16 158 14 [1,3,12,13,8,0,6,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17689 : Forces 16 158 14 [1,3,12,0,8,13,6,0,10,9,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17690 : Forces 16 158 14 [1,3,12,0,8,0,6,13,10,9,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17691 : Forces 16 158 14 [1,3,12,0,8,0,6,0,10,9,13,11,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17692 : Forces 16 158 14 [1,3,12,0,8,0,6,0,10,9,0,11,13,5,2] [] Required := by
  refine priced 10001 [(789,p 0x3e6ad431692a520e4c831478a41852082902),(264,p 0x3662d42d692a520e44731458a41842082102),(526,p 0x2d6b22420e3c63142108)] ?_
  decide +kernel

theorem step12736 : Forces 16 158 13 [1,3,12,0,8,0,6,0,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step17687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17688⟩, True.intro⟩, step17689⟩, True.intro⟩, step17690⟩, True.intro⟩, True.intro⟩, step17691⟩, True.intro⟩, step17692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12737 : Forces 16 158 13 [1,3,0,12,8,0,6,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 10003 [(831,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(66,p 0x1f3dac325ad42d692a520e4c831439882c518828c2),(33,p 0x1f3dac325ad42d692a520e4c831439882c418820c2),(67,p 0x1f3dac325ad42d692a4a0e44731439882c418820c2),(66,p 0x7cf6b0c96b515250722398a24418820c2)] ?_
  decide +kernel

theorem step12738 : Forces 16 158 13 [1,3,0,0,8,12,6,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 2501 [(125,p 0x1f3dac3e7ad43d69325a0e29061482913c718838c2),(14,p 0x1f3dac3e6ad431692e520e290612828f34618830c2),(97,p 0xf9cd60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step12739 : Forces 16 158 13 [1,3,0,0,8,0,6,12,10,9,0,11,0,5,2] [] Required := by
  refine priced 10004 [(148,p 0x1f3dac3e7ad4356918b40b59ca9462913c618830c2),(237,p 0xf9ed61f356a18b48b5a0990628d2c518828c2),(562,p 0x7cf6b0d98b50c5a4990628d2c518828c2),(207,p 0x7cf6b0c96b50b5a478e628b1c318818c2),(89,p 0x3e7b5864b5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step12740 : Forces 16 158 13 [1,3,0,0,8,0,6,0,10,9,12,11,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x1f3dac1ed58f6a87b5264c41ca92628f34618830c2),(257,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(85,p 0xf9ed60f6ac7b545cb41ca92628f34518828c2),(342,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(86,p 0xf9ed60f6ac6b545ca41c990628f2c518828c2),(342,p 0xd6b418c6)] ?_
  decide +kernel

theorem step12741 : Forces 16 158 13 [1,3,0,0,8,0,6,0,10,9,0,11,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step7189 : Forces 16 158 12 [1,3,0,0,8,0,6,0,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step12735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12736⟩, step12737⟩, True.intro⟩, step12738⟩, True.intro⟩, step12739⟩, True.intro⟩, True.intro⟩, step12740⟩, True.intro⟩, step12741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12742 : Forces 16 158 13 [1,3,0,0,8,0,6,0,10,9,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12743 : Forces 16 158 13 [1,3,12,0,8,0,6,0,10,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12744 : Forces 16 158 13 [1,3,0,12,8,0,6,0,10,9,0,0,11,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12745 : Forces 16 158 13 [1,3,0,0,8,12,6,0,10,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12746 : Forces 16 158 13 [1,3,0,0,8,0,6,12,10,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step17693 : Forces 16 158 14 [1,3,0,0,8,0,6,0,10,9,12,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17694 : Forces 16 158 14 [1,3,13,0,8,0,6,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17695 : Forces 16 158 14 [1,3,0,13,8,0,6,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step17696 : Forces 16 158 14 [1,3,0,0,8,13,6,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step17697 : Forces 16 158 14 [1,3,0,0,8,0,6,13,10,9,12,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17698 : Forces 16 158 14 [1,3,0,0,8,0,6,0,10,9,12,13,11,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step12747 : Forces 16 158 13 [1,3,0,0,8,0,6,0,10,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step17693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17694⟩, step17695⟩, True.intro⟩, step17696⟩, True.intro⟩, step17697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12748 : Forces 16 158 13 [1,3,0,0,8,0,6,0,10,9,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7190 : Forces 16 158 12 [1,3,0,0,8,0,6,0,10,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step12742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12743⟩, step12744⟩, True.intro⟩, step12745⟩, True.intro⟩, step12746⟩, True.intro⟩, True.intro⟩, step12747⟩, step12748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3242 : Forces 16 158 11 [1,3,0,0,8,0,6,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7184⟩, step7185⟩, True.intro⟩, step7186⟩, True.intro⟩, step7187⟩, True.intro⟩, True.intro⟩, step7188⟩, step7189⟩, step7190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3243 : Forces 16 158 11 [1,3,0,0,8,0,6,0,0,9,10,0,0,5,2] [] Required := by
  refine priced 10000 [(385,p 0x7df3d8b1ec5195cb41ca92628f3c618830c2),(192,p 0x7df3d8b1ec5195cb41c990628f34518828c2),(192,p 0x7df3d8b1ac5195cb41c990628f34518828c2),(385,p 0x3e631855121070c63091c318818c2)] ?_
  decide +kernel

theorem step7191 : Forces 16 158 12 [1,3,0,0,8,0,6,0,0,9,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(4,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51754941c88e628b24418820c2),(2,p 0x3dad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step12749 : Forces 16 158 13 [1,3,11,0,8,0,6,0,0,9,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step12750 : Forces 16 158 13 [1,3,11,12,8,0,6,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step12751 : Forces 16 158 13 [1,3,11,0,8,12,6,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 9996 [(139,p 0x1f3dac3e7ad46572d0714830a41488e41872083902),(417,p 0x1f3dac3e7ad46572d0714830941478c41862083102),(138,p 0x1f3dac3e7ad4657290714830941478c41862083102),(417,p 0x1f35ac16b59544841c2108)] ?_
  decide +kernel

theorem step17699 : Forces 16 158 14 [1,3,11,0,8,0,6,12,0,9,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step17700 : Forces 16 158 14 [1,3,11,13,8,0,6,12,0,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step17701 : Forces 16 158 14 [1,3,11,0,8,13,6,12,0,9,0,10,0,5,2] [] Required := by
  refine priced 10001 [(469,p 0xf9ed61f3d6a3262502d2714930a49488e41872083902),(156,p 0xf9ed61f3d6a325a502d2714930949478c41862083102),(781,p 0x1ed68b5ac4a52),(157,p 0xd6b44a52)] ?_
  decide +kernel

theorem step17702 : Forces 16 158 14 [1,3,11,0,8,0,6,12,13,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x7cf6b0f9ab50c5a45ad04c931478a41852082902),(286,p 0x3e7b586cc5a85ad24c831468a41852082902),(143,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17703 : Forces 16 158 14 [1,3,11,0,8,0,6,12,0,9,13,10,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0xf9ed60f6ac7b5464b4a05a4e54931478c41862083102),(107,p 0xf9ed60f6ac7b5464b4a05a4e4c831478c41852082902),(323,p 0xf9ed60f6ac6b5464b4a0524e4c831478c41852082902),(107,p 0xf9ed60f6ac6b5464b4a0524e4c831468a41852082902),(108,p 0x1f39ac2a4a503c63142108)] ?_
  decide +kernel

theorem step17704 : Forces 16 158 14 [1,3,11,0,8,0,6,12,0,9,0,10,13,5,2] [] Required := by
  refine collision 6 8 12 14 18 ?_
  decide +kernel

theorem step12752 : Forces 16 158 13 [1,3,11,0,8,0,6,12,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17700⟩, True.intro⟩, step17701⟩, True.intro⟩, True.intro⟩, step17702⟩, True.intro⟩, step17703⟩, True.intro⟩, step17704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17705 : Forces 16 158 14 [1,3,11,0,8,0,6,0,12,9,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17706 : Forces 16 158 14 [1,3,11,13,8,0,6,0,12,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step17707 : Forces 16 158 14 [1,3,11,0,8,13,6,0,12,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step17708 : Forces 16 158 14 [1,3,11,0,8,0,6,13,12,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7cf6b0f98b50c5a45ad04c931468a41852082902),(666,p 0x3e7b5864c5a85ad244831458a41842082102)] ?_
  decide +kernel

theorem step17709 : Forces 16 158 14 [1,3,11,0,8,0,6,0,12,9,13,10,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17710 : Forces 16 158 14 [1,3,11,0,8,0,6,0,12,9,0,10,13,5,2] [] Required := by
  refine priced 9999 [(571,p 0x3e6ad431692a520e4c831468a41852082902),(286,p 0x3662d42d692a520e44831468a41852082902),(572,p 0x64b5a8990838f1cc5162106),(285,p 0x192d6a26420e3c73142908)] ?_
  decide +kernel

theorem step12753 : Forces 16 158 13 [1,3,11,0,8,0,6,0,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17706⟩, True.intro⟩, step17707⟩, True.intro⟩, step17708⟩, True.intro⟩, True.intro⟩, step17709⟩, True.intro⟩, step17710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12754 : Forces 16 158 13 [1,3,11,0,8,0,6,0,0,9,12,10,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(124,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(247,p 0x1f3dac1ed58d6a8cae520e4c831478c41852082902),(123,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902),(124,p 0x7b5a4c8420318c)] ?_
  decide +kernel

theorem step12755 : Forces 16 158 13 [1,3,11,0,8,0,6,0,0,9,0,10,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x7cd5a8baa520e44831468a41852082902),(1,p 0xb5acaa2420e3c63142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step7192 : Forces 16 158 12 [1,3,11,0,8,0,6,0,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12750⟩, True.intro⟩, step12751⟩, True.intro⟩, step12752⟩, step12753⟩, True.intro⟩, step12754⟩, True.intro⟩, step12755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7193 : Forces 16 158 12 [1,3,0,11,8,0,6,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(847,p 0x3e7b587cd5a8cae520e4c8314398834518828c2),(170,p 0x3e7b5864c5a8aaa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7194 : Forces 16 158 12 [1,3,0,0,8,11,6,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(185,p 0x3e7b587cf5a8db25a0e29061482913c718838c2),(463,p 0x3e7b587cf5a8cae5a0e290612828f34618830c2),(93,p 0x3e6b582d6b2a990838b1c318818c2),(185,p 0x3e6b582d6b2a890838b1c318818c2),(93,p 0x3e6b582d6b2a89083891c318818c2),(185,p 0x1ed68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step7195 : Forces 16 158 12 [1,3,0,0,8,0,6,11,0,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(116,p 0x3e7b587cf5a8c98940b49ca9462913c718838c2),(464,p 0x3e7b587cd5a8c96940a49c990628f2c518828c2),(43,p 0x3e7b587cd5a8b94940a49c990628d2c518828c2),(247,p 0x3e7b5874c5a8b94940a49c990628d2c518828c2),(260,p 0x3e7b5864c5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step12756 : Forces 16 158 13 [1,3,0,0,8,0,6,0,11,9,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17711 : Forces 16 158 14 [1,3,12,0,8,0,6,0,11,9,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17712 : Forces 16 158 14 [1,3,12,13,8,0,6,0,11,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17713 : Forces 16 158 14 [1,3,12,0,8,13,6,0,11,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(260,p 0xf9ed61f3d6a1eb4992d0714830a41488e41872083902),(389,p 0xf9ed61f396a18b497290714830941478c41862083102),(130,p 0x1f3dac325ad44c841c2908),(260,p 0x7cd6b05ad64c841c2108)] ?_
  decide +kernel

theorem step17714 : Forces 16 158 14 [1,3,12,0,8,0,6,13,11,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(445,p 0x7cf6b0d98b50c5a45ad04c831468a41852082902),(444,p 0x3e7b5864c5a85ad244731458a41842082102),(222,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17715 : Forces 16 158 14 [1,3,12,0,8,0,6,0,11,9,13,10,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17716 : Forces 16 158 14 [1,3,12,0,8,0,6,0,11,9,0,10,13,5,2] [] Required := by
  refine collision 8 10 12 15 20 ?_
  decide +kernel

theorem step12757 : Forces 16 158 13 [1,3,12,0,8,0,6,0,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17712⟩, True.intro⟩, step17713⟩, True.intro⟩, step17714⟩, True.intro⟩, True.intro⟩, step17715⟩, True.intro⟩, step17716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12758 : Forces 16 158 13 [1,3,0,12,8,0,6,0,11,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step12759 : Forces 16 158 13 [1,3,0,0,8,12,6,0,11,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step12760 : Forces 16 158 13 [1,3,0,0,8,0,6,12,11,9,0,10,0,5,2] [] Required := by
  refine priced 10004 [(148,p 0x1f3dac3e7ad4356918b40b59ca9462913c618830c2),(237,p 0xf9ed61f356a18b48b5a0990628d2c518828c2),(562,p 0x7cf6b0d98b50c5a4990628d2c518828c2),(207,p 0x7cf6b0c96b50b5a478e628b1c318818c2),(89,p 0x3e7b5864b5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step12761 : Forces 16 158 13 [1,3,0,0,8,0,6,0,11,9,12,10,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x1f3dac1ed58f6a87b5264c41ca92628f34618830c2),(257,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(85,p 0xf9ed60f6ac7b545cb41ca92628f34518828c2),(342,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(86,p 0xf9ed60f6ac6b545ca41c990628f2c518828c2),(342,p 0xd6b418c6)] ?_
  decide +kernel

theorem step12762 : Forces 16 158 13 [1,3,0,0,8,0,6,0,11,9,0,10,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7196 : Forces 16 158 12 [1,3,0,0,8,0,6,0,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12757⟩, step12758⟩, True.intro⟩, step12759⟩, True.intro⟩, step12760⟩, True.intro⟩, True.intro⟩, step12761⟩, True.intro⟩, step12762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7197 : Forces 16 158 12 [1,3,0,0,8,0,6,0,0,9,11,10,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x3e7b583dab1ed5195cb41ca92628f3c618830c2),(400,p 0x3e7b583dab1ad5195ca41c990628f2c518828c2),(133,p 0xf9ed61754941c88e628b2c418820c2),(133,p 0xf9ed61754941c88e628b24418820c2),(134,p 0xf9ed6174c941c88e628b24418820c2),(133,p 0x1ed69544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7198 : Forces 16 158 12 [1,3,0,0,8,0,6,0,0,9,0,10,11,5,2] [] Required := by
  refine priced 10001 [(784,p 0xf9ab51954a41c890628f2c518828c2),(196,p 0xc96b51754941c88e628b24418820c2),(393,p 0xc96b5154c941c88e628b1c318818c2),(196,p 0x16b5954c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3244 : Forces 16 158 11 [1,3,0,0,8,0,6,0,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step7191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7192⟩, step7193⟩, True.intro⟩, step7194⟩, True.intro⟩, step7195⟩, step7196⟩, True.intro⟩, step7197⟩, True.intro⟩, step7198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7199 : Forces 16 158 12 [1,3,0,0,8,0,6,0,0,9,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step7200 : Forces 16 158 12 [1,3,11,0,8,0,6,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7201 : Forces 16 158 12 [1,3,0,11,8,0,6,0,0,9,0,0,10,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1f7cd5a8cae520e4c8314398834518828c2),(172,p 0x1f6cc5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7202 : Forces 16 158 12 [1,3,0,0,8,11,6,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7203 : Forces 16 158 12 [1,3,0,0,8,0,6,11,0,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step12763 : Forces 16 158 13 [1,3,0,0,8,0,6,0,11,9,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12764 : Forces 16 158 13 [1,3,12,0,8,0,6,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12765 : Forces 16 158 13 [1,3,0,12,8,0,6,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step12766 : Forces 16 158 13 [1,3,0,0,8,12,6,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step12767 : Forces 16 158 13 [1,3,0,0,8,0,6,12,11,9,0,0,10,5,2] [] Required := by
  refine priced 10001 [(139,p 0xfbe7ad4356918b40b59ca94629134618830c2),(417,p 0x7df356a18b48b5a0990628f2c518828c2),(138,p 0x7db316a16b48b5a0890628d2c518828c2),(139,p 0x3ed98b50b5a4890628d2c518828c2),(695,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step12768 : Forces 16 158 13 [1,3,0,0,8,0,6,0,11,9,12,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec58d62863125ca41c990628f2c518828c2),(834,p 0x631844841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step12769 : Forces 16 158 13 [1,3,0,0,8,0,6,0,11,9,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7204 : Forces 16 158 12 [1,3,0,0,8,0,6,0,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12764⟩, step12765⟩, True.intro⟩, step12766⟩, True.intro⟩, step12767⟩, True.intro⟩, True.intro⟩, step12768⟩, step12769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7205 : Forces 16 158 12 [1,3,0,0,8,0,6,0,0,9,11,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(834,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7206 : Forces 16 158 12 [1,3,0,0,8,0,6,0,0,9,0,11,10,5,2] [] Required := by
  refine priced 10001 [(784,p 0xf9ab51954a41c890628f2c518828c2),(196,p 0xc96b51754941c88e628b24418820c2),(393,p 0xc96b5154c941c88e628b1c318818c2),(196,p 0x16b5954c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3245 : Forces 16 158 11 [1,3,0,0,8,0,6,0,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step7199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7200⟩, step7201⟩, True.intro⟩, step7202⟩, True.intro⟩, step7203⟩, step7204⟩, True.intro⟩, step7205⟩, step7206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
