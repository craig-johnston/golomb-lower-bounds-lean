import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7151 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12679 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,0,10,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step12680 : Forces 16 158 13 [1,3,11,12,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step12681 : Forces 16 158 13 [1,3,11,0,8,12,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12682 : Forces 16 158 13 [1,3,11,0,8,0,6,12,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x1f7cf62cc98a48b5205a8e4c931478c41862083102),(741,p 0x1f7cf62cc98a48b520528e4c931468a41852082902),(123,p 0x1f318c14a5063182108),(741,p 0xd6b45294)] ?_
  decide +kernel

theorem step17641 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,12,10,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17642 : Forces 16 158 14 [1,3,11,13,8,0,6,0,9,12,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step17643 : Forces 16 158 14 [1,3,11,0,8,13,6,0,9,12,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step17644 : Forces 16 158 14 [1,3,11,0,8,0,6,13,9,12,10,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17645 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,12,10,13,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23979 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,12,10,0,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23980 : Forces 16 158 17 [1,3,11,16,8,0,6,0,9,12,10,0,13,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step23981 : Forces 16 158 17 [1,3,11,0,8,16,6,0,9,12,10,0,13,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step23982 : Forces 16 158 17 [1,3,11,0,8,0,6,16,9,12,10,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step23983 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,12,10,16,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22124 : Forces 16 158 16 [1,3,11,0,8,0,6,0,9,12,10,0,13,5,2] [] Required := by
  refine splitGap ?_ step23979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23980⟩, True.intro⟩, step23981⟩, True.intro⟩, step23982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20130 : Forces 16 158 15 [1,3,11,0,8,0,6,0,9,12,10,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step22124
  decide +kernel

theorem step17646 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,12,10,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step20130
  decide +kernel

theorem step12683 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,12,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step17641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17642⟩, True.intro⟩, step17643⟩, True.intro⟩, step17644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17645⟩, step17646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12684 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,0,10,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step17647 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,0,10,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step17648 : Forces 16 158 14 [1,3,11,13,8,0,6,0,9,0,10,0,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x1f3d8b3662925ca41c99062873103186),(4,p 0x7cc62cb96a495250722398a),(2,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step17649 : Forces 16 158 14 [1,3,11,0,8,13,6,0,9,0,10,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step17650 : Forces 16 158 14 [1,3,11,0,8,0,6,13,9,0,10,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step23984 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,13,10,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23985 : Forces 16 158 17 [1,3,11,16,8,0,6,0,9,13,10,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0xf98c595250722398a),(1,p 0xf98c59325071e398a),(1,p 0x318c)] ?_
  decide +kernel

theorem step23986 : Forces 16 158 17 [1,3,11,0,8,16,6,0,9,13,10,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step23987 : Forces 16 158 17 [1,3,11,0,8,0,6,16,9,13,10,0,12,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step23988 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,13,10,16,12,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2e5a0e4c831478c41862083102),(435,p 0x2e520e4c831478a41852082902),(869,p 0x8420318c)] ?_
  decide +kernel

theorem step22125 : Forces 16 158 16 [1,3,11,0,8,0,6,0,9,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step23984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23985⟩, True.intro⟩, step23986⟩, True.intro⟩, step23987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20131 : Forces 16 158 15 [1,3,11,0,8,0,6,0,9,13,10,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step22125
  decide +kernel

theorem step17651 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,13,10,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step20131
  decide +kernel

theorem step17652 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,0,10,13,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c731468a41852082902),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step12685 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step17647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17648⟩, True.intro⟩, step17649⟩, True.intro⟩, step17650⟩, True.intro⟩, step17651⟩, True.intro⟩, step17652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7152 : Forces 16 158 12 [1,3,11,0,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12680⟩, True.intro⟩, step12681⟩, True.intro⟩, step12682⟩, True.intro⟩, step12683⟩, True.intro⟩, step12684⟩, step12685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7153 : Forces 16 158 12 [1,3,0,11,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(69,p 0x3ef9ec59b31492e5a0e54931441883c718838c2),(764,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(70,p 0x3ef9ec59931492e520e4c8314398834518828c2),(69,p 0x3ec98c5972d492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step7154 : Forces 16 158 12 [1,3,0,0,8,11,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x3ef9ec59f35492e5a0e290612828f3c718838c2),(371,p 0x3ef9ec59931492e520e250612828f2c518828c2),(370,p 0xfb663165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step7155 : Forces 16 158 12 [1,3,0,0,8,0,6,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3ef9ec599314916a40b51c992628f2c518828c2),(477,p 0x3e6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step7156 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,11,10,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(3,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step7157 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 9998 [(60,p 0x3e7b583dab3e7a9264c41cb9462913c718838c2),(27,p 0x3e7b583dab3662925ca41c992628f34518828c2),(752,p 0x3e7b583dab3662925ca41c990628f34518828c2),(27,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(68,p 0x3e7b5835ab325a9254941c88e62891c318818c2),(30,p 0x1f3dac2e52924c941c88e62891c318818c2),(68,p 0x1f3dac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step12686 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12687 : Forces 16 158 13 [1,3,12,0,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12688 : Forces 16 158 13 [1,3,0,12,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step12689 : Forces 16 158 13 [1,3,0,0,8,12,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12690 : Forces 16 158 13 [1,3,0,0,8,0,6,12,9,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step17653 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,12,10,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17654 : Forces 16 158 14 [1,3,13,0,8,0,6,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17655 : Forces 16 158 14 [1,3,0,13,8,0,6,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step17656 : Forces 16 158 14 [1,3,0,0,8,13,6,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step17657 : Forces 16 158 14 [1,3,0,0,8,0,6,13,9,12,10,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17658 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,12,10,13,11,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step12691 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step17653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17654⟩, step17655⟩, True.intro⟩, step17656⟩, True.intro⟩, step17657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12692 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 10003 [(14,p 0x3e7a925cb41ca9462913c718838c2),(158,p 0x3e7a925cb41ca92628f3c718838c2),(35,p 0x3e6a925cb41ca92628f3c518828c2),(443,p 0x365a925ca41c990628f2c518828c2),(20,p 0x365a9254a41c890628f2c518828c2),(371,p 0x2e5a9254941c88e628b24418820c2),(36,p 0x2e5a924c841c78e628b24318818c2),(21,p 0x2e52924c841c78e628b1c318818c2),(36,p 0x2e529244841c78e628b1c318818c2),(110,p 0x16a51121070e63091c318818c2)] ?_
  decide +kernel

theorem step7158 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step12686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12687⟩, step12688⟩, True.intro⟩, step12689⟩, True.intro⟩, step12690⟩, True.intro⟩, step12691⟩, True.intro⟩, step12692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3234 : Forces 16 158 11 [1,3,0,0,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step7151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7152⟩, step7153⟩, True.intro⟩, step7154⟩, True.intro⟩, step7155⟩, True.intro⟩, step7156⟩, True.intro⟩, step7157⟩, step7158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3235 : Forces 16 158 11 [1,3,0,0,8,0,6,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10002 [(141,p 0x7cf6b0fbe7a9264c41ca9462913c718838c2),(94,p 0x7cf6b0fb2629254a41c992628f2c518828c2),(375,p 0x7cf6b0fb2629254a41c990628f2c518828c2),(282,p 0x7cf6b0fb2629254a41c990628d2c518828c2),(188,p 0x7cf6b0cae52924c941c78e628b1c318818c2),(563,p 0xa52818c6)] ?_
  decide +kernel

theorem step7159 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7160 : Forces 16 158 12 [1,3,11,0,8,0,6,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7161 : Forces 16 158 12 [1,3,0,11,8,0,6,0,9,0,0,0,10,5,2] [] Required := by
  refine priced 10000 [(38,p 0x1f7db31492e5a0e54931441883c718838c2),(767,p 0x1f7db31492e520e4c8314398834518828c2),(38,p 0x1f7d92d492e520e4c8314398834518828c2),(115,p 0x1f6572d492e520e4c831439882c518828c2),(38,p 0xfb2b96a495250722398a24418820c2),(38,p 0x32b94a508420318c1c318818c2)] ?_
  decide +kernel

theorem step7162 : Forces 16 158 12 [1,3,0,0,8,11,6,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7163 : Forces 16 158 12 [1,3,0,0,8,0,6,11,9,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step12693 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,11,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12694 : Forces 16 158 13 [1,3,12,0,8,0,6,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12695 : Forces 16 158 13 [1,3,0,12,8,0,6,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step12696 : Forces 16 158 13 [1,3,0,0,8,12,6,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step12697 : Forces 16 158 13 [1,3,0,0,8,0,6,12,9,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(139,p 0xfbe7ad4356918b40b59ca94629134618830c2),(417,p 0x7df356a18b48b5a0990628f2c518828c2),(138,p 0x7db316a16b48b5a0890628d2c518828c2),(139,p 0x3ed98b50b5a4890628d2c518828c2),(695,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step17659 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,11,12,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17660 : Forces 16 158 14 [1,3,13,0,8,0,6,0,9,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17661 : Forces 16 158 14 [1,3,0,13,8,0,6,0,9,11,12,0,10,5,2] [] Required := by
  refine priced 9997 [(69,p 0x7cf62c7b1435892e5a0e54931441883c718838c2),(554,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(277,p 0x3e7316318a2e520e4c831439882c518828c2),(103,p 0x3e6b16318a2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17662 : Forces 16 158 14 [1,3,0,0,8,13,6,0,9,11,12,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step17663 : Forces 16 158 14 [1,3,0,0,8,0,6,13,9,11,12,0,10,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17664 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,11,12,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step12698 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step17659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17660⟩, step17661⟩, True.intro⟩, step17662⟩, True.intro⟩, step17663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12699 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,11,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7164 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12694⟩, step12695⟩, True.intro⟩, step12696⟩, True.intro⟩, step12697⟩, True.intro⟩, True.intro⟩, step12698⟩, step12699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12700 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,0,11,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12701 : Forces 16 158 13 [1,3,12,0,8,0,6,0,9,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12702 : Forces 16 158 13 [1,3,0,12,8,0,6,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step12703 : Forces 16 158 13 [1,3,0,0,8,12,6,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 9997 [(333,p 0xf9ec59f35492e5a0e29061282913c718838c2),(167,p 0xf9ec59b31492e520e250612828f2c518828c2),(83,p 0xf9ec5992d492a520e250610828f2c518828c2),(917,p 0x3663165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step12704 : Forces 16 158 13 [1,3,0,0,8,0,6,12,9,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step17665 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,12,11,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17666 : Forces 16 158 14 [1,3,13,0,8,0,6,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17667 : Forces 16 158 14 [1,3,0,13,8,0,6,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step17668 : Forces 16 158 14 [1,3,0,0,8,13,6,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step17669 : Forces 16 158 14 [1,3,0,0,8,0,6,13,9,12,11,0,10,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17670 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,12,11,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step12705 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step17665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17666⟩, step17667⟩, True.intro⟩, step17668⟩, True.intro⟩, step17669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12706 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,0,11,12,10,5,2] [] Required := by
  refine priced 10003 [(14,p 0x3e7a925cb41ca9462913c718838c2),(158,p 0x3e7a925cb41ca92628f3c718838c2),(35,p 0x3e6a925cb41ca92628f3c518828c2),(443,p 0x365a925ca41c990628f2c518828c2),(20,p 0x365a9254a41c890628f2c518828c2),(371,p 0x2e5a9254941c88e628b24418820c2),(36,p 0x2e5a924c841c78e628b24318818c2),(21,p 0x2e52924c841c78e628b1c318818c2),(36,p 0x2e529244841c78e628b1c318818c2),(110,p 0x16a51121070e63091c318818c2)] ?_
  decide +kernel

theorem step7165 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step12700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12701⟩, step12702⟩, True.intro⟩, step12703⟩, True.intro⟩, step12704⟩, True.intro⟩, step12705⟩, True.intro⟩, step12706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7166 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 9999 [(784,p 0xfb6629254a41c990628f2c518828c2),(392,p 0xcae5a9254941c88e628b24418820c2),(197,p 0xcae52924c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step3236 : Forces 16 158 11 [1,3,0,0,8,0,6,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step7159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7160⟩, step7161⟩, True.intro⟩, step7162⟩, True.intro⟩, step7163⟩, True.intro⟩, step7164⟩, step7165⟩, step7166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3237 : Forces 16 158 11 [1,3,0,0,8,0,6,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step7167 : Forces 16 158 12 [1,3,10,0,8,0,6,0,0,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step7168 : Forces 16 158 12 [1,3,10,11,8,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step7169 : Forces 16 158 12 [1,3,10,0,8,11,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10005 [(167,p 0x3efbe7ad46572d0714830a41488e41872083902),(500,p 0x3efbe7ad46572d0714830941478c41862083102),(333,p 0x3ec96b59544841c2108),(333,p 0xfb25ad64c84202108),(167,p 0xc6304a52)] ?_
  decide +kernel

theorem step7170 : Forces 16 158 12 [1,3,10,0,8,0,6,11,0,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3efb662d45ca4a0524e44831468a41852082902),(2,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step12707 : Forces 16 158 13 [1,3,10,0,8,0,6,0,11,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step12708 : Forces 16 158 13 [1,3,10,12,8,0,6,0,11,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step12709 : Forces 16 158 13 [1,3,10,0,8,12,6,0,11,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step12710 : Forces 16 158 13 [1,3,10,0,8,0,6,12,11,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step22126 : Forces 16 158 16 [1,3,10,0,8,0,6,0,11,9,12,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22127 : Forces 16 158 16 [1,3,10,15,8,0,6,0,11,9,12,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0x3ef9ec58d62863125ca41c99062873103186),(4,p 0x3ef98c595250722398a),(2,p 0xf98c608420318c)] ?_
  decide +kernel

theorem step22128 : Forces 16 158 16 [1,3,10,0,8,15,6,0,11,9,12,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step22129 : Forces 16 158 16 [1,3,10,0,8,0,6,15,11,9,12,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step22130 : Forces 16 158 16 [1,3,10,0,8,0,6,0,11,9,12,15,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step22131 : Forces 16 158 16 [1,3,10,0,8,0,6,0,11,9,12,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20132 : Forces 16 158 15 [1,3,10,0,8,0,6,0,11,9,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step22126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22127⟩, True.intro⟩, step22128⟩, True.intro⟩, step22129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22130⟩, step22131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17671 : Forces 16 158 14 [1,3,10,0,8,0,6,0,11,9,12,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20132
  decide +kernel

theorem step12711 : Forces 16 158 13 [1,3,10,0,8,0,6,0,11,9,12,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17671
  decide +kernel

theorem step22132 : Forces 16 158 16 [1,3,10,0,8,0,6,0,11,9,0,12,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step22133 : Forces 16 158 16 [1,3,10,15,8,0,6,0,11,9,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step23989 : Forces 16 158 17 [1,3,10,0,8,15,6,0,11,9,0,12,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step23990 : Forces 16 158 17 [1,3,10,16,8,15,6,0,11,9,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step23991 : Forces 16 158 17 [1,3,10,0,8,15,6,16,11,9,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1f3dac3e7ad4356918b40b59c88e41872083902)] ?_
  decide +kernel

theorem step23992 : Forces 16 158 17 [1,3,10,0,8,15,6,0,11,9,16,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b07b563daa1ad4992d0714830a41478e41872083902),(1,p 0xd6b44210)] ?_
  decide +kernel

theorem step23993 : Forces 16 158 17 [1,3,10,0,8,15,6,0,11,9,0,12,16,5,2] [] Required := by
  refine collision 4 6 12 15 23 ?_
  decide +kernel

theorem step22134 : Forces 16 158 16 [1,3,10,0,8,15,6,0,11,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step23989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23991⟩, True.intro⟩, True.intro⟩, step23992⟩, True.intro⟩, step23993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22135 : Forces 16 158 16 [1,3,10,0,8,0,6,15,11,9,0,12,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0xf9ed61f3d6a1eb48c5a062ce54a31488e41872083902),(976,p 0x3e7b5864c5a85ad244731458a41842082102),(487,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step22136 : Forces 16 158 16 [1,3,10,0,8,0,6,0,11,9,15,12,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(541,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22137 : Forces 16 158 16 [1,3,10,0,8,0,6,0,11,9,0,12,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20133 : Forces 16 158 15 [1,3,10,0,8,0,6,0,11,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step22132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22133⟩, True.intro⟩, step22134⟩, True.intro⟩, step22135⟩, True.intro⟩, True.intro⟩, step22136⟩, True.intro⟩, step22137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17672 : Forces 16 158 14 [1,3,10,0,8,0,6,0,11,9,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20133
  decide +kernel

theorem step12712 : Forces 16 158 13 [1,3,10,0,8,0,6,0,11,9,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17672
  decide +kernel

theorem step12713 : Forces 16 158 13 [1,3,10,0,8,0,6,0,11,9,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step7171 : Forces 16 158 12 [1,3,10,0,8,0,6,0,11,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12708⟩, True.intro⟩, step12709⟩, True.intro⟩, step12710⟩, True.intro⟩, True.intro⟩, step12711⟩, step12712⟩, step12713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12714 : Forces 16 158 13 [1,3,10,0,8,0,6,0,0,9,11,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(4,p 0x3ef9ec58d628cae520e4c831478c41852082902),(4,p 0x1f7cc62cbaa4a0e44731458841842082102),(2,p 0x7cc63099084063182108)] ?_
  decide +kernel

theorem step12715 : Forces 16 158 13 [1,3,10,12,8,0,6,0,0,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step12716 : Forces 16 158 13 [1,3,10,0,8,12,6,0,0,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step12717 : Forces 16 158 13 [1,3,10,0,8,0,6,12,0,9,11,0,0,5,2] [] Required := by
  refine priced 10000 [(500,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(167,p 0x1f7cf62c6b1464b4a05a4e4c831478a41852082902),(83,p 0x1f7cf62c63145cb4a0524e44831468a41852082902),(83,p 0x1f7cd62c63145cb4a0524e44831468a41852082902),(334,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step22138 : Forces 16 158 16 [1,3,10,0,8,0,6,0,12,9,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22139 : Forces 16 158 16 [1,3,10,15,8,0,6,0,12,9,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0x3ef9ec58d62863125ca41c99062873103186),(4,p 0x3ef98c595250722398a),(2,p 0xf98c608420318c)] ?_
  decide +kernel

theorem step22140 : Forces 16 158 16 [1,3,10,0,8,15,6,0,12,9,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step22141 : Forces 16 158 16 [1,3,10,0,8,0,6,15,12,9,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step22142 : Forces 16 158 16 [1,3,10,0,8,0,6,0,12,9,11,15,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(541,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22143 : Forces 16 158 16 [1,3,10,0,8,0,6,0,12,9,11,0,15,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step20134 : Forces 16 158 15 [1,3,10,0,8,0,6,0,12,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22139⟩, True.intro⟩, step22140⟩, True.intro⟩, step22141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22142⟩, step22143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17673 : Forces 16 158 14 [1,3,10,0,8,0,6,0,12,9,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20134
  decide +kernel

theorem step12718 : Forces 16 158 13 [1,3,10,0,8,0,6,0,12,9,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17673
  decide +kernel

theorem step12719 : Forces 16 158 13 [1,3,10,0,8,0,6,0,0,9,11,12,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(124,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(247,p 0x1f3dac1ed58d6a8cae520e4c831478c41852082902),(123,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902),(124,p 0x7b5a4c8420318c)] ?_
  decide +kernel

theorem step12720 : Forces 16 158 13 [1,3,10,0,8,0,6,0,0,9,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63099084063182108)] ?_
  decide +kernel

theorem step7172 : Forces 16 158 12 [1,3,10,0,8,0,6,0,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step12714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12715⟩, True.intro⟩, step12716⟩, True.intro⟩, step12717⟩, step12718⟩, True.intro⟩, True.intro⟩, step12719⟩, step12720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12721 : Forces 16 158 13 [1,3,10,0,8,0,6,0,0,9,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step12722 : Forces 16 158 13 [1,3,10,12,8,0,6,0,0,9,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step12723 : Forces 16 158 13 [1,3,10,0,8,12,6,0,0,9,0,11,0,5,2] [] Required := by
  refine priced 9998 [(220,p 0x1f3dac3e7ad46592d0714830a41488e41872083902),(439,p 0x1f3dac3e7ad46572d0714830941478c41862083102),(220,p 0x1f35ac16b59544841c2108),(330,p 0xf6b45ad64c84202108),(220,p 0xd6b44a52)] ?_
  decide +kernel

theorem step12724 : Forces 16 158 13 [1,3,10,0,8,0,6,12,0,9,0,11,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(1,p 0x1f3dac3e6ad464b4a0524e4c831468a41852082902),(1,p 0x1f3dac3e62d45ca4a0524e44831468a41852082902),(4,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(9,p 0x35ad16b5894a4318c)] ?_
  decide +kernel

theorem step22144 : Forces 16 158 16 [1,3,10,0,8,0,6,0,12,9,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step22145 : Forces 16 158 16 [1,3,10,15,8,0,6,0,12,9,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step22146 : Forces 16 158 16 [1,3,10,0,8,15,6,0,12,9,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step22147 : Forces 16 158 16 [1,3,10,0,8,0,6,15,12,9,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step22148 : Forces 16 158 16 [1,3,10,0,8,0,6,0,12,9,15,11,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(541,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23994 : Forces 16 158 17 [1,3,10,0,8,0,6,0,12,9,0,11,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step23995 : Forces 16 158 17 [1,3,10,16,8,0,6,0,12,9,0,11,15,5,2] [] Required := by
  refine collision 2 4 11 13 26 ?_
  decide +kernel

theorem step23996 : Forces 16 158 17 [1,3,10,0,8,16,6,0,12,9,0,11,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step23997 : Forces 16 158 17 [1,3,10,0,8,0,6,16,12,9,0,11,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step23998 : Forces 16 158 17 [1,3,10,0,8,0,6,0,12,9,16,11,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22149 : Forces 16 158 16 [1,3,10,0,8,0,6,0,12,9,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step23994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23995⟩, True.intro⟩, step23996⟩, True.intro⟩, step23997⟩, True.intro⟩, True.intro⟩, step23998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20135 : Forces 16 158 15 [1,3,10,0,8,0,6,0,12,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22145⟩, True.intro⟩, step22146⟩, True.intro⟩, step22147⟩, True.intro⟩, True.intro⟩, step22148⟩, True.intro⟩, step22149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17674 : Forces 16 158 14 [1,3,10,0,8,0,6,0,12,9,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20135
  decide +kernel

theorem step12725 : Forces 16 158 13 [1,3,10,0,8,0,6,0,12,9,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17674
  decide +kernel

theorem step12726 : Forces 16 158 13 [1,3,10,0,8,0,6,0,0,9,12,11,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(124,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(247,p 0x1f3dac1ed58d6a8cae520e4c831478c41852082902),(123,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902),(124,p 0x7b5a4c8420318c)] ?_
  decide +kernel

theorem step12727 : Forces 16 158 13 [1,3,10,0,8,0,6,0,0,9,0,11,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x7cd5a8baa520e44831468a41852082902),(1,p 0xb5acaa2420e3c63142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step7173 : Forces 16 158 12 [1,3,10,0,8,0,6,0,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step12721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12722⟩, True.intro⟩, step12723⟩, True.intro⟩, step12724⟩, step12725⟩, True.intro⟩, step12726⟩, True.intro⟩, step12727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7174 : Forces 16 158 12 [1,3,10,0,8,0,6,0,0,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac99084063182108)] ?_
  decide +kernel

theorem step3238 : Forces 16 158 11 [1,3,10,0,8,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7168⟩, True.intro⟩, step7169⟩, True.intro⟩, step7170⟩, step7171⟩, True.intro⟩, step7172⟩, step7173⟩, step7174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3239 : Forces 16 158 11 [1,3,0,10,8,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x7df7cd5a8cae520e4c8314398834518828c2),(1,p 0x7df64b5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step3240 : Forces 16 158 11 [1,3,0,0,8,10,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(34,p 0x7df7cf5a8fb2620e2d061482913c718838c2),(303,p 0x7df7cf5a8db25a0e29061482913c718838c2),(269,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(67,p 0x3efb25ad4555250710830b1c318818c2),(135,p 0x7df2d6b2a890838b1c318818c2),(370,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step7175 : Forces 16 158 12 [1,3,0,0,8,0,6,10,0,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step7176 : Forces 16 158 12 [1,3,11,0,8,0,6,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3efbe7ad464c4a05a4e54a31488e41872083902),(1,p 0x3efbe6ad45cb4a0524e4c831478a41852082902),(6,p 0x3efbe62d45cb4a0524e4c831468a41852082902),(2,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x7d95cb5a84a523c63142108),(7,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step7177 : Forces 16 158 12 [1,3,0,11,8,0,6,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x3efbe6ad464b4a0524e4c8314398834518828c2),(257,p 0x3efb262d45ca4a0524e4c831439882c518828c2),(256,p 0xd6b44a52)] ?_
  decide +kernel

theorem step7178 : Forces 16 158 12 [1,3,0,0,8,11,6,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x3efbe7ad464c4a05a4e292612929134618830c2),(322,p 0x1f7df356a325a50292712930f34518828c2),(323,p 0xfbec96b517292812938b24418820c2),(322,p 0x7d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step7179 : Forces 16 158 12 [1,3,0,0,8,0,6,10,11,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x3efbe62d4316916b40b59c992628f2c518828c2),(666,p 0xfbec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step7180 : Forces 16 158 12 [1,3,0,0,8,0,6,10,0,9,11,0,0,5,2] [] Required := by
  refine priced 10002 [(426,p 0x3ef9ec58f628c96940b49ca92628f34618830c2),(425,p 0x3ef9ec58d628b96940b49c990628f2c518828c2),(213,p 0x3e631825290c63091c318818c2)] ?_
  decide +kernel

theorem step7181 : Forces 16 158 12 [1,3,0,0,8,0,6,10,0,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(132,p 0x3e7b587cf5a8c98940b49ca9462913c718838c2),(22,p 0x3e7b587cf5a8c96940b49ca92628f2c518828c2),(65,p 0x3e7b587cd5a8c96940a49c990628f2c518828c2),(384,p 0x3e7b587cd5a8c96940a49c990628d2c518828c2),(66,p 0x3e7b587cc5a8b94940a49c990628d2c518828c2),(120,p 0x3e7b5874c5a8b94940a49c990628d2c518828c2),(351,p 0x3e7b5864c5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step7182 : Forces 16 158 12 [1,3,0,0,8,0,6,10,0,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 14 16 ?_
  decide +kernel

theorem step3241 : Forces 16 158 11 [1,3,0,0,8,0,6,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7176⟩, step7177⟩, True.intro⟩, step7178⟩, True.intro⟩, True.intro⟩, step7179⟩, True.intro⟩, step7180⟩, step7181⟩, step7182⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
