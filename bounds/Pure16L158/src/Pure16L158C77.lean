import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7335 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12880 : Forces 16 158 13 [1,3,11,0,9,0,6,0,8,0,10,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step12881 : Forces 16 158 13 [1,3,11,12,9,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step12882 : Forces 16 158 13 [1,3,11,0,9,12,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf9aa4972d0714830941478e41872083902),(3,p 0x1f7cf62cc98a497290712830941478a41852082902),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12883 : Forces 16 158 13 [1,3,11,0,9,0,6,12,8,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x1f7cf62cc98a48b5205a8e4c931478c41862083102),(741,p 0x1f7cf62cc98a48b520528e4c931468a41852082902),(123,p 0x1f318c14a5063182108),(741,p 0xd6b45294)] ?_
  decide +kernel

theorem step17793 : Forces 16 158 14 [1,3,11,0,9,0,6,0,8,12,10,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17794 : Forces 16 158 14 [1,3,11,13,9,0,6,0,8,12,10,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step17795 : Forces 16 158 14 [1,3,11,0,9,13,6,0,8,12,10,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step17796 : Forces 16 158 14 [1,3,11,0,9,0,6,13,8,12,10,0,0,5,2] [] Required := by
  refine priced 10000 [(70,p 0x3ef9ec58d628631254931488e41872083902),(70,p 0x3ef9ec58c62863124c831478c41852082902),(489,p 0x3ef9ec58c62863124c831468a41852082902),(630,p 0xfbe631644731458841842082102),(489,p 0xd98c6073182108)] ?_
  decide +kernel

theorem step17797 : Forces 16 158 14 [1,3,11,0,9,0,6,0,8,12,10,13,0,5,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step17798 : Forces 16 158 14 [1,3,11,0,9,0,6,0,8,12,10,0,13,5,2] [] Required := by
  refine collision 8 10 12 15 20 ?_
  decide +kernel

theorem step12884 : Forces 16 158 13 [1,3,11,0,9,0,6,0,8,12,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step17793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17794⟩, True.intro⟩, step17795⟩, True.intro⟩, step17796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17797⟩, step17798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12885 : Forces 16 158 13 [1,3,11,0,9,0,6,0,8,0,10,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step17799 : Forces 16 158 14 [1,3,11,0,9,0,6,0,8,0,10,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step17800 : Forces 16 158 14 [1,3,11,13,9,0,6,0,8,0,10,0,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x1f3d8b3662925ca41c99062873103186),(4,p 0x7cc62cb96a495250722398a),(2,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step17801 : Forces 16 158 14 [1,3,11,0,9,13,6,0,8,0,10,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step17802 : Forces 16 158 14 [1,3,11,0,9,0,6,13,8,0,10,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step24099 : Forces 16 158 17 [1,3,11,0,9,0,6,0,8,13,10,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24100 : Forces 16 158 17 [1,3,11,16,9,0,6,0,8,13,10,0,12,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step24101 : Forces 16 158 17 [1,3,11,0,9,16,6,0,8,13,10,0,12,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step24102 : Forces 16 158 17 [1,3,11,0,9,0,6,16,8,13,10,0,12,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ec58c62863124c831468a41852082902),(1,p 0x63183c63142908)] ?_
  decide +kernel

theorem step24103 : Forces 16 158 17 [1,3,11,0,9,0,6,0,8,13,10,16,12,5,2] [] Required := by
  refine priced 17 [(1,p 0x2e520e4c831468a41852082902),(1,p 0x2a520e44731458a41852082902)] ?_
  decide +kernel

theorem step22255 : Forces 16 158 16 [1,3,11,0,9,0,6,0,8,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step24099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24100⟩, True.intro⟩, step24101⟩, True.intro⟩, step24102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20179 : Forces 16 158 15 [1,3,11,0,9,0,6,0,8,13,10,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step22255
  decide +kernel

theorem step17803 : Forces 16 158 14 [1,3,11,0,9,0,6,0,8,13,10,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step20179
  decide +kernel

theorem step17804 : Forces 16 158 14 [1,3,11,0,9,0,6,0,8,0,10,13,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c731468a41852082902),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step12886 : Forces 16 158 13 [1,3,11,0,9,0,6,0,8,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step17799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17800⟩, True.intro⟩, step17801⟩, True.intro⟩, step17802⟩, True.intro⟩, step17803⟩, True.intro⟩, step17804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7336 : Forces 16 158 12 [1,3,11,0,9,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12881⟩, True.intro⟩, step12882⟩, True.intro⟩, step12883⟩, True.intro⟩, step12884⟩, True.intro⟩, step12885⟩, step12886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7337 : Forces 16 158 12 [1,3,0,11,9,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(69,p 0x3ef9ec59b31492e5a0e54931441883c718838c2),(764,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(70,p 0x3ef9ec59931492e520e4c8314398834518828c2),(69,p 0x3ec98c5972d492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step7338 : Forces 16 158 12 [1,3,0,0,9,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x3ef9ec59f35492e5a0e290612828f3c718838c2),(371,p 0x3ef9ec59931492e520e250612828f2c518828c2),(370,p 0xfb663165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step7339 : Forces 16 158 12 [1,3,0,0,9,0,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3ef9ec599314916a40b51c992628f2c518828c2),(477,p 0x3e6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step7340 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(3,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step7341 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 9998 [(60,p 0x3e7b583dab3e7a9264c41cb9462913c718838c2),(27,p 0x3e7b583dab3662925ca41c992628f34518828c2),(752,p 0x3e7b583dab3662925ca41c990628f34518828c2),(27,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(68,p 0x3e7b5835ab325a9254941c88e62891c318818c2),(30,p 0x1f3dac2e52924c941c88e62891c318818c2),(68,p 0x1f3dac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step12887 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12888 : Forces 16 158 13 [1,3,12,0,9,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12889 : Forces 16 158 13 [1,3,0,12,9,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 10003 [(57,p 0xf9ec59b31492e5a0e54931441883c618830c2),(772,p 0xf9ec59b31492e520e4c8314398834518828c2),(114,p 0xf9ac5992d492e520e4c831439882c518828c2),(86,p 0xc630b96a49325071e398a24418820c2)] ?_
  decide +kernel

theorem step12890 : Forces 16 158 13 [1,3,0,0,9,12,6,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12891 : Forces 16 158 13 [1,3,0,0,9,0,6,12,8,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step17805 : Forces 16 158 14 [1,3,0,0,9,0,6,0,8,12,10,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17806 : Forces 16 158 14 [1,3,13,0,9,0,6,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17807 : Forces 16 158 14 [1,3,0,13,9,0,6,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step17808 : Forces 16 158 14 [1,3,0,0,9,13,6,0,8,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step17809 : Forces 16 158 14 [1,3,0,0,9,0,6,13,8,12,10,0,11,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17810 : Forces 16 158 14 [1,3,0,0,9,0,6,0,8,12,10,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41ca92628f34618830c2),(4,p 0x5ca41c990628f34518828c2),(4,p 0x54941c88e628b24418820c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step12892 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step17805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17806⟩, step17807⟩, True.intro⟩, step17808⟩, True.intro⟩, step17809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12893 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 10003 [(14,p 0x3e7a925cb41ca9462913c718838c2),(158,p 0x3e7a925cb41ca92628f3c718838c2),(35,p 0x3e6a925cb41ca92628f3c518828c2),(443,p 0x365a925ca41c990628f2c518828c2),(20,p 0x365a9254a41c890628f2c518828c2),(371,p 0x2e5a9254941c88e628b24418820c2),(36,p 0x2e5a924c841c78e628b24318818c2),(21,p 0x2e52924c841c78e628b1c318818c2),(36,p 0x2e529244841c78e628b1c318818c2),(110,p 0x16a51121070e63091c318818c2)] ?_
  decide +kernel

theorem step7342 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step12887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12888⟩, step12889⟩, True.intro⟩, step12890⟩, True.intro⟩, step12891⟩, True.intro⟩, step12892⟩, True.intro⟩, step12893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3315 : Forces 16 158 11 [1,3,0,0,9,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step7335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7336⟩, step7337⟩, True.intro⟩, step7338⟩, True.intro⟩, step7339⟩, True.intro⟩, step7340⟩, True.intro⟩, step7341⟩, step7342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3316 : Forces 16 158 11 [1,3,0,0,9,0,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(141,p 0x7cf6b0fbe7a9264c41ca9462913c718838c2),(94,p 0x7cf6b0fb2629254a41c992628f2c518828c2),(375,p 0x7cf6b0fb2629254a41c990628f2c518828c2),(282,p 0x7cf6b0fb2629254a41c990628d2c518828c2),(188,p 0x7cf6b0cae52924c941c78e628b1c318818c2),(563,p 0xa52818c6)] ?_
  decide +kernel

theorem step7343 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,0,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7344 : Forces 16 158 12 [1,3,11,0,9,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7345 : Forces 16 158 12 [1,3,0,11,9,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine priced 10003 [(41,p 0x1f7db31492e5a0e54931441883c718838c2),(763,p 0x1f7db31492e520e4c8314398834518828c2),(122,p 0x1f6d72d492e520e4c831439882c518828c2),(28,p 0x1f6572d492a4a0e44731439882c518828c2),(41,p 0xfb2b96a495250722398a24418820c2),(27,p 0xdb2b96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step7346 : Forces 16 158 12 [1,3,0,0,9,11,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7347 : Forces 16 158 12 [1,3,0,0,9,0,6,11,8,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step12894 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,11,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12895 : Forces 16 158 13 [1,3,12,0,9,0,6,0,8,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12896 : Forces 16 158 13 [1,3,0,12,9,0,6,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12897 : Forces 16 158 13 [1,3,0,0,9,12,6,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d692e5a0e29061482913c718838c2),(159,p 0x1f64b5a8990838b1c318818c2),(794,p 0x6cb5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step12898 : Forces 16 158 13 [1,3,0,0,9,0,6,12,8,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(139,p 0xfbe7ad4356918b40b59ca94629134618830c2),(417,p 0x7df356a18b48b5a0990628f2c518828c2),(138,p 0x7db316a16b48b5a0890628d2c518828c2),(139,p 0x3ed98b50b5a4890628d2c518828c2),(695,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step17811 : Forces 16 158 14 [1,3,0,0,9,0,6,0,8,11,12,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17812 : Forces 16 158 14 [1,3,13,0,9,0,6,0,8,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17813 : Forces 16 158 14 [1,3,0,13,9,0,6,0,8,11,12,0,10,5,2] [] Required := by
  refine priced 9997 [(69,p 0x7cf62c7b1435892e5a0e54931441883c718838c2),(554,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(277,p 0x3e7316318a2e520e4c831439882c518828c2),(103,p 0x3e6b16318a2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17814 : Forces 16 158 14 [1,3,0,0,9,13,6,0,8,11,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17815 : Forces 16 158 14 [1,3,0,0,9,0,6,13,8,11,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17816 : Forces 16 158 14 [1,3,0,0,9,0,6,0,8,11,12,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step12899 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step17811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17812⟩, step17813⟩, True.intro⟩, step17814⟩, True.intro⟩, step17815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12900 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,11,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7348 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12895⟩, step12896⟩, True.intro⟩, step12897⟩, True.intro⟩, step12898⟩, True.intro⟩, True.intro⟩, step12899⟩, step12900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12901 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,0,11,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12902 : Forces 16 158 13 [1,3,12,0,9,0,6,0,8,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12903 : Forces 16 158 13 [1,3,0,12,9,0,6,0,8,0,11,0,10,5,2] [] Required := by
  refine priced 10003 [(57,p 0xf9ec59b31492e5a0e54931441883c618830c2),(772,p 0xf9ec59b31492e520e4c8314398834518828c2),(114,p 0xf9ac5992d492e520e4c831439882c518828c2),(86,p 0xc630b96a49325071e398a24418820c2)] ?_
  decide +kernel

theorem step12904 : Forces 16 158 13 [1,3,0,0,9,12,6,0,8,0,11,0,10,5,2] [] Required := by
  refine priced 9997 [(333,p 0xf9ec59f35492e5a0e29061282913c718838c2),(167,p 0xf9ec59b31492e520e250612828f2c518828c2),(83,p 0xf9ec5992d492a520e250610828f2c518828c2),(917,p 0x3663165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step12905 : Forces 16 158 13 [1,3,0,0,9,0,6,12,8,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step17817 : Forces 16 158 14 [1,3,0,0,9,0,6,0,8,12,11,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17818 : Forces 16 158 14 [1,3,13,0,9,0,6,0,8,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17819 : Forces 16 158 14 [1,3,0,13,9,0,6,0,8,12,11,0,10,5,2] [] Required := by
  refine priced 9997 [(69,p 0x7cf62c7b1435892e5a0e54931441883c718838c2),(554,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(277,p 0x3e7316318a2e520e4c831439882c518828c2),(103,p 0x3e6b16318a2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17820 : Forces 16 158 14 [1,3,0,0,9,13,6,0,8,12,11,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step17821 : Forces 16 158 14 [1,3,0,0,9,0,6,13,8,12,11,0,10,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17822 : Forces 16 158 14 [1,3,0,0,9,0,6,0,8,12,11,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step12906 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step17817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17818⟩, step17819⟩, True.intro⟩, step17820⟩, True.intro⟩, step17821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12907 : Forces 16 158 13 [1,3,0,0,9,0,6,0,8,0,11,12,10,5,2] [] Required := by
  refine priced 10003 [(14,p 0x3e7a925cb41ca9462913c718838c2),(158,p 0x3e7a925cb41ca92628f3c718838c2),(35,p 0x3e6a925cb41ca92628f3c518828c2),(443,p 0x365a925ca41c990628f2c518828c2),(20,p 0x365a9254a41c890628f2c518828c2),(371,p 0x2e5a9254941c88e628b24418820c2),(36,p 0x2e5a924c841c78e628b24318818c2),(21,p 0x2e52924c841c78e628b1c318818c2),(36,p 0x2e529244841c78e628b1c318818c2),(110,p 0x16a51121070e63091c318818c2)] ?_
  decide +kernel

theorem step7349 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step12901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12902⟩, step12903⟩, True.intro⟩, step12904⟩, True.intro⟩, step12905⟩, True.intro⟩, step12906⟩, True.intro⟩, step12907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7350 : Forces 16 158 12 [1,3,0,0,9,0,6,0,8,0,0,11,10,5,2] [] Required := by
  refine priced 10003 [(824,p 0xfb6629254a41c990628f2c518828c2),(235,p 0xcae5a9254941c88e628b24418820c2),(117,p 0xcae52924c841c78e628b24318818c2),(118,p 0xcae52924c841c78e62891c318818c2),(118,p 0xbaa529244841c78e62891c318818c2)] ?_
  decide +kernel

theorem step3317 : Forces 16 158 11 [1,3,0,0,9,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step7343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7344⟩, step7345⟩, True.intro⟩, step7346⟩, True.intro⟩, step7347⟩, True.intro⟩, step7348⟩, step7349⟩, step7350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3318 : Forces 16 158 11 [1,3,0,0,0,9,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41c520c4cf34618830c2),(4,p 0xfbefb662925ca41c4a0c44f34518828c2),(4,p 0xfbecae5a9254941c420c3cb24418820c2),(2,p 0x7d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step3319 : Forces 16 158 11 [1,3,10,0,0,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 9996 [(185,p 0x7df7df3d49325a0e2d062688e41872083902),(185,p 0x7df7df3549325a0e2d062688e41872083902),(741,p 0x7df6572d49264a0e21061e58841842082102),(370,p 0xdb2b94a508420294a)] ?_
  decide +kernel

theorem step3320 : Forces 16 158 11 [1,3,0,10,0,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 99 [(1,p 0x7df7df3d49325a0e2d062649483c718838c2),(2,p 0x7df7df3d49325a0e2d062641483c718838c2),(2,p 0x7df7d92d492a520e25061e39482c518828c2),(2,p 0x7df6572d492a4a0e21061e314824418820c2),(2,p 0x7df6572d492a4a0e21061e294824418820c2),(2,p 0x7df6572d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step3321 : Forces 16 158 11 [1,3,0,0,10,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(103,p 0x7df7df3d49325a0e2d061482933c718838c2),(34,p 0x7df7df3949325a0e2d061482933c718838c2),(104,p 0x7df7df3949325a0e29061482913c718838c2),(189,p 0x7df7df35492e5a0e290612828f3c718838c2),(223,p 0x7df7d92d492a520e250612828f2c518828c2),(155,p 0x1f6d954a52499083891c318818c2),(206,p 0x1f6d954a52489083891c318818c2),(154,p 0x1f6d754a52489083891c318818c2)] ?_
  decide +kernel

theorem step3322 : Forces 16 158 11 [1,3,0,0,0,9,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7df314916a40b51c528c4cf34618830c2),(4,p 0x3efbed98a48b520528e44f34518828c2),(4,p 0x1f7d95cb52452903cb24418820c2),(2,p 0x3ecae52942c91c318818c2)] ?_
  decide +kernel

theorem step3323 : Forces 16 158 11 [1,3,0,0,0,9,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 99 [(2,p 0x7df7cf5a87ad264c41c5a0c5513c718838c2),(2,p 0x7df7cf5a872d25cb41c520c4cf3c718838c2),(2,p 0x7df64c5a85ad254941c420c3cd24418820c2),(4,p 0x7df64b5a85ad254941c420c3cb24418820c2),(1,p 0x1f64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step7351 : Forces 16 158 12 [1,3,0,0,0,9,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step7352 : Forces 16 158 12 [1,3,11,0,0,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step7353 : Forces 16 158 12 [1,3,0,11,0,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(265,p 0x3ef9ec59f3d492e5a0e2d062641483c718838c2),(66,p 0x3ef9ec59f35492e5a0e2d062641483c718838c2),(66,p 0x3ef9ec59931492e520e25061e394834518828c2),(331,p 0x3ef9ac5992d492a4a0e25061e314824418820c2),(133,p 0x3ef9ac5972d49264a0e25061e314824418820c2),(265,p 0x3ee98c5972d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step7354 : Forces 16 158 12 [1,3,0,0,11,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x3ef9ec59f35492e5a0e290612828f3c718838c2),(371,p 0x3ef9ec59931492e520e250612828f2c518828c2),(370,p 0xfb663165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step7355 : Forces 16 158 12 [1,3,0,0,0,9,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x3ef9ec59f354918a40c51c5a8c4d13c718838c2),(98,p 0xfbe731664b524529044d24418820c2),(392,p 0xfbe6b165cb524529044d24418820c2),(392,p 0xfbe63165cb52452903cb24418820c2),(99,p 0x1f64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step7356 : Forces 16 158 12 [1,3,0,0,0,9,6,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 9999 [(267,p 0x3ef9ec58f6287b1264c41c5a0c4d13c718838c2),(266,p 0x3ef9ec58f62863125cb41c520c4cf34618830c2),(267,p 0xfbe631654941c420c3cb24418820c2),(400,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step7357 : Forces 16 158 12 [1,3,0,0,0,9,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 82 [(2,p 0x3e7b583dab3e7a9264c41c5a0c4d13c718838c2),(3,p 0x3e7b583dab32629254a41c4a0c44f2c518828c2),(1,p 0x3e7b583dab32629254941c4a0c44d2c418820c2),(1,p 0x3e7b583dab325a9254941c4a0c3cd24418820c2),(1,p 0x3e7b5835ab325a924c941c4a0c3cb24418820c2)] ?_
  decide +kernel

theorem step12908 : Forces 16 158 13 [1,3,0,0,0,9,6,0,8,0,10,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step12909 : Forces 16 158 13 [1,3,12,0,0,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12910 : Forces 16 158 13 [1,3,0,12,0,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 33 [(1,p 0xf9ec59f39492e5a0e2d062641483c718838c2),(3,p 0xf9ac5972d492a4a0e21061e314824418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step12911 : Forces 16 158 13 [1,3,0,0,12,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 10000 [(183,p 0xf9ec59f3d49325a0e2d061482933c718838c2),(184,p 0xf9ec59f3949325a0e2d061482913c718838c2),(367,p 0xf9ec5992d492a4a0e250610828f2c418820c2),(642,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step12912 : Forces 16 158 13 [1,3,0,0,0,9,6,12,8,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step12913 : Forces 16 158 13 [1,3,0,0,0,9,6,0,8,12,10,0,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xf9ec58f6287b1264b41c5a0c4d13c618830c2),(294,p 0xf9ec58f6286b125cb41c5a0c4d134618830c2),(883,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step12914 : Forces 16 158 13 [1,3,0,0,0,9,6,0,8,0,10,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step7358 : Forces 16 158 12 [1,3,0,0,0,9,6,0,8,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step12908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12909⟩, step12910⟩, step12911⟩, True.intro⟩, True.intro⟩, step12912⟩, True.intro⟩, step12913⟩, True.intro⟩, step12914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3324 : Forces 16 158 11 [1,3,0,0,0,9,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step7351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7352⟩, step7353⟩, step7354⟩, True.intro⟩, True.intro⟩, step7355⟩, True.intro⟩, step7356⟩, True.intro⟩, step7357⟩, step7358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3325 : Forces 16 158 11 [1,3,0,0,0,9,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(234,p 0x7cf6b0fbe7a9264c41c5a0c5513c718838c2),(39,p 0x7cf6b0fbe729264b41c520c4cf3c718838c2),(234,p 0x7cf6b0fb2629254a41c4a0c44f2c518828c2),(604,p 0x7cf6b0cae5a924c941c420c3cb24418820c2),(39,p 0x3e7358657294926420e3c91c318818c2),(20,p 0x6b5a5ca528294a1c318818c2)] ?_
  decide +kernel

theorem step3326 : Forces 16 158 11 [1,3,0,0,0,9,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 14 15 ?_
  decide +kernel

theorem step1393 : Forces 16 158 10 [1,3,0,0,0,9,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3319⟩, step3320⟩, step3321⟩, True.intro⟩, True.intro⟩, step3322⟩, True.intro⟩, step3323⟩, step3324⟩, step3325⟩, step3326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1394 : Forces 16 158 10 [1,3,0,0,0,0,6,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0xfbefb262922d4816a39344f2c518828c2),(666,p 0x7df6572d4914a4113cb24418820c2)] ?_
  decide +kernel

end Pure16L158
