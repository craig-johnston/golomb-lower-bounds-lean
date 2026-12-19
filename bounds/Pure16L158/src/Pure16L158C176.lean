import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1729 : Forces 16 158 10 [1,3,0,0,8,0,0,0,0,0,0,0,6,5,2] [9] Required := by
  refine priced 118 [(4,p 0xfbefb2baea92628f34618830c2),(4,p 0xfbedb2baa990628f34518828c2),(4,p 0xfb2baeaa688e628b24418820c2),(2,p 0x32baa9a278c63091c318818c2)] ?_
  decide +kernel

theorem step1730 : Forces 16 158 10 [1,3,9,0,8,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 12 15 13 ?_
  decide +kernel

theorem step1731 : Forces 16 158 10 [1,3,0,9,8,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(789,p 0x7df6d95d54c8314398834518828c2),(264,p 0x7d95d755344731431882c418820c2),(263,p 0x5d54d13c631818c6),(263,p 0xaa689e318c)] ?_
  decide +kernel

theorem step1732 : Forces 16 158 10 [1,3,0,0,8,9,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x7df7d95d528e612729134618830c2),(172,p 0xcaeaa688e73891c318818c2),(345,p 0x65755344739c18c6)] ?_
  decide +kernel

theorem step1733 : Forces 16 158 10 [1,3,0,0,8,0,9,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7df6d754a41c990628f2c518828c2),(834,p 0x6d75d54c841c78c628b1c318818c2),(833,p 0xbaa4a52)] ?_
  decide +kernel

theorem step1734 : Forces 16 158 10 [1,3,0,0,8,0,0,9,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(278,p 0x7df7d92d282aa92629134618830c2),(555,p 0x7df6d72d282a990628d2c518828c2),(278,p 0x6d75d525282278c628b1c318818c2),(278,p 0x65755525282268c628b1c318818c2)] ?_
  decide +kernel

theorem step4569 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,0,0,0,6,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524baea92628f34618830c2),(4,p 0x7df6cc524baa990628f34518828c2),(4,p 0x7d95cb524aa688e628b24418820c2),(2,p 0x657294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step4570 : Forces 16 158 11 [1,3,10,0,8,0,0,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 12 15 13 ?_
  decide +kernel

theorem step4571 : Forces 16 158 11 [1,3,0,10,8,0,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(833,p 0x3efb662925d54c8314398834518828c2),(167,p 0x3ecae5a9255344731431882c518828c2),(167,p 0xb94a5113c631818c6),(500,p 0x14a508420318c)] ?_
  decide +kernel

theorem step4572 : Forces 16 158 11 [1,3,0,0,8,10,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3efbe62925d524e612728f34618830c2),(666,p 0x1b5d529492688e730b1c318818c2),(667,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step15987 : Forces 16 158 13 [1,3,0,0,8,0,10,0,9,0,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step15988 : Forces 16 158 13 [1,3,12,0,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step15989 : Forces 16 158 13 [1,3,0,12,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(645,p 0x1f7db31492e520e4c8314398834518828c2),(323,p 0x1f7d92d492a520e4c8314398834518828c2),(322,p 0x17294a10840631818c6)] ?_
  decide +kernel

theorem step15990 : Forces 16 158 13 [1,3,0,0,8,12,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7d92d492a520e250610828f2c518828c2),(834,p 0x7575ca524990838b1c318818c2),(1666,p 0x2e5294)] ?_
  decide +kernel

theorem step15991 : Forces 16 158 13 [1,3,0,0,8,0,10,12,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f7db2d4916a40a51c992628f2c518828c2),(477,p 0x657294a0c63091c318818c2),(952,p 0x5294)] ?_
  decide +kernel

theorem step21360 : Forces 16 158 15 [1,3,0,0,8,0,10,0,9,12,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21361 : Forces 16 158 15 [1,3,14,0,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step21362 : Forces 16 158 15 [1,3,0,14,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0xfbe62d42d692e520e4c831439882c518828c2),(370,p 0xfbe62d42d692a520e44731439882c518828c2),(370,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23150 : Forces 16 158 16 [1,3,0,0,8,14,10,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290612828f34618830c2),(4,p 0xfbe6ad431692e520e250610828f34518828c2),(4,p 0x7d92d6a16b495250710830b24418820c2),(2,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step23151 : Forces 16 158 16 [1,3,15,0,8,14,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step23152 : Forces 16 158 16 [1,3,0,15,8,14,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ef98b50b5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step23153 : Forces 16 158 16 [1,3,0,0,8,14,10,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step25058 : Forces 16 158 17 [1,3,0,0,8,14,10,0,9,12,15,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(4,p 0x7cf62c6b1431892e520e250610828f34518828c2),(4,p 0xf98c595250710830b24418820c2),(2,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step25059 : Forces 16 158 17 [1,3,16,0,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25060 : Forces 16 158 17 [1,3,0,16,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step25061 : Forces 16 158 17 [1,3,0,0,8,14,10,16,9,12,15,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x3e7b163d8a1ac49134618830c2),(1111,p 0x1ac60b1c318818c2)] ?_
  decide +kernel

theorem step25062 : Forces 16 158 17 [1,3,0,0,8,14,10,0,9,12,15,16,6,5,2] [] Required := by
  refine collision 9 11 11 14 27 ?_
  decide +kernel

theorem step23154 : Forces 16 158 16 [1,3,0,0,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step25058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25059⟩, step25060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23155 : Forces 16 158 16 [1,3,0,0,8,14,10,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step21363 : Forces 16 158 15 [1,3,0,0,8,14,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23151⟩, step23152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23153⟩, True.intro⟩, True.intro⟩, step23154⟩, step23155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21364 : Forces 16 158 15 [1,3,0,0,8,0,10,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(123,p 0x7df3d6a1ab48b5a0992628f2c518828c2),(124,p 0x7df356a16b48b5a0990628f2c518828c2),(494,p 0x7df316a16b48b5a0990628f2c518828c2),(123,p 0x7df316a16b48b5a0990628d2c518828c2),(741,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step23156 : Forces 16 158 16 [1,3,0,0,8,0,10,0,9,12,14,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step23157 : Forces 16 158 16 [1,3,15,0,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23158 : Forces 16 158 16 [1,3,0,15,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 4999 [(345,p 0x3e7b16358a2e520e4c831439882c518828c2),(172,p 0x3e7b16318a2a520e44731439882c518828c2),(345,p 0x10840631818c6)] ?_
  decide +kernel

theorem step25063 : Forces 16 158 17 [1,3,0,0,8,15,10,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(4,p 0x7cf62c6b1431892e520e250610828f34518828c2),(4,p 0xf98c595250710830b24418820c2),(2,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step25064 : Forces 16 158 17 [1,3,16,0,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25956 : Forces 16 158 18 [1,3,0,16,8,15,10,0,9,12,14,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25957 : Forces 16 158 18 [1,3,17,16,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step25958 : Forces 16 158 18 [1,3,0,16,8,15,10,17,9,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step25959 : Forces 16 158 18 [1,3,0,16,8,15,10,0,9,12,14,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step25065 : Forces 16 158 17 [1,3,0,16,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step25956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25066 : Forces 16 158 17 [1,3,0,0,8,15,10,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step25067 : Forces 16 158 17 [1,3,0,0,8,15,10,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290612828f34618830c2),(4,p 0x2e520e250610828f34518828c2),(4,p 0x15250710830b24418820c2),(2,p 0x1084091c318818c2)] ?_
  decide +kernel

theorem step23159 : Forces 16 158 16 [1,3,0,0,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step25063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25064⟩, step25065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23160 : Forces 16 158 16 [1,3,0,0,8,0,10,15,9,12,14,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f3d8b1cc50c624990628f2c518828c2),(555,p 0xf9ec58c628990628f2c518828c2),(834,p 0xd63078c628b1c318818c2)] ?_
  decide +kernel

theorem step23161 : Forces 16 158 16 [1,3,0,0,8,0,10,0,9,12,14,15,6,5,2] [] Required := by
  refine collision 9 11 11 14 26 ?_
  decide +kernel

theorem step21365 : Forces 16 158 15 [1,3,0,0,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step23156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23157⟩, step23158⟩, True.intro⟩, step23159⟩, True.intro⟩, step23160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21366 : Forces 16 158 15 [1,3,0,0,8,0,10,0,9,12,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41ca90628f34618830c2),(58,p 0x7ce5a862d25ca41c990628f34518828c2),(174,p 0x7cd5a862d25ca41c990628f34518828c2),(173,p 0x7cd5a85ad25ca41c990628f2c518828c2),(405,p 0x6cb5a85ad254941c88e628d24418820c2),(404,p 0x2e5ad44c841c78c628b1c318818c2),(87,p 0x5ad621080c63091c318818c2),(144,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step19567 : Forces 16 158 14 [1,3,0,0,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21361⟩, step21362⟩, True.intro⟩, step21363⟩, True.intro⟩, step21364⟩, True.intro⟩, True.intro⟩, step21365⟩, step21366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15992 : Forces 16 158 13 [1,3,0,0,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19567
  decide +kernel

theorem step15993 : Forces 16 158 13 [1,3,0,0,8,0,10,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1f3d8b365a925ca41c990628f2c518828c2),(222,p 0x1f3d8b325a9254941c88e628d2c518828c2),(667,p 0x358c2e52924c841c78c628b1c318818c2),(666,p 0xa528318c)] ?_
  decide +kernel

theorem step15994 : Forces 16 158 13 [1,3,0,0,8,0,10,0,9,0,0,12,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0xfbe6a925cb41ca90628f34618830c2),(58,p 0xfba62925ca41c990628f34518828c2),(174,p 0xfb662925ca41c990628f34518828c2),(173,p 0xfb65a925ca41c990628f2c518828c2),(405,p 0xdae5a9254941c88e628d24418820c2),(404,p 0xbae52924c841c78c628b1c318818c2),(87,p 0x2e529421080c63091c318818c2),(144,p 0x5ca528421018c61218c6)] ?_
  decide +kernel

theorem step9954 : Forces 16 158 12 [1,3,0,0,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step15987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15988⟩, step15989⟩, True.intro⟩, step15990⟩, True.intro⟩, step15991⟩, True.intro⟩, step15992⟩, step15993⟩, step15994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4573 : Forces 16 158 11 [1,3,0,0,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9954
  decide +kernel

theorem step4574 : Forces 16 158 11 [1,3,0,0,8,0,0,10,9,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x3efb25a922d482a990628d2c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step15995 : Forces 16 158 13 [1,3,0,0,8,0,0,0,9,10,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4baea92628f34618830c2),(4,p 0x3ef9ab50c5a4baa990628f34518828c2),(4,p 0x3ec96b50b5a4aa688e628b24418820c2),(2,p 0x192d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step15996 : Forces 16 158 13 [1,3,12,0,8,0,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5913c63182108)] ?_
  decide +kernel

theorem step15997 : Forces 16 158 13 [1,3,0,12,8,0,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 80 [(1,p 0x1f7cf5a862d25d7549314398834618830c2),(5,p 0x1f7cd5a862d25d54c8314398834518828c2),(2,p 0x1f6cb5a85ad25533c731431882c518828c2),(1,p 0xb5ac89e318c),(5,p 0x89e318c),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step15998 : Forces 16 158 13 [1,3,0,0,8,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1f7cf5a86ad25d528e612728f34618830c2),(1111,p 0x6d72d6a2678e730b1c318818c2),(555,p 0x44739c2108)] ?_
  decide +kernel

theorem step21367 : Forces 16 158 15 [1,3,0,0,8,0,12,0,9,10,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21368 : Forces 16 158 15 [1,3,14,0,8,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step23162 : Forces 16 158 16 [1,3,0,14,8,0,12,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step23163 : Forces 16 158 16 [1,3,15,14,8,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step25068 : Forces 16 158 17 [1,3,0,14,8,15,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25069 : Forces 16 158 17 [1,3,16,14,8,15,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step25070 : Forces 16 158 17 [1,3,0,14,8,15,12,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step25071 : Forces 16 158 17 [1,3,0,14,8,15,12,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step25072 : Forces 16 158 17 [1,3,0,14,8,15,12,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 11 14 27 ?_
  decide +kernel

theorem step23164 : Forces 16 158 16 [1,3,0,14,8,15,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25070⟩, True.intro⟩, True.intro⟩, step25071⟩, step25072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23165 : Forces 16 158 16 [1,3,0,14,8,0,12,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ab50b5a45ad04c831439882c518828c2),(834,p 0x6d72d6a1e318a1c318818c2)] ?_
  decide +kernel

theorem step25073 : Forces 16 158 17 [1,3,0,14,8,0,12,0,9,10,15,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step25074 : Forces 16 158 17 [1,3,16,14,8,0,12,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step25960 : Forces 16 158 18 [1,3,0,14,8,16,12,0,9,10,15,0,6,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25961 : Forces 16 158 18 [1,3,17,14,8,16,12,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step25962 : Forces 16 158 18 [1,3,0,14,8,16,12,17,9,10,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step25963 : Forces 16 158 18 [1,3,0,14,8,16,12,0,9,10,15,17,6,5,2] [] Required := by
  refine collision 5 7 11 14 28 ?_
  decide +kernel

theorem step25075 : Forces 16 158 17 [1,3,0,14,8,16,12,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step25960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25076 : Forces 16 158 17 [1,3,0,14,8,0,12,16,9,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step25077 : Forces 16 158 17 [1,3,0,14,8,0,12,0,9,10,15,16,6,5,2] [] Required := by
  refine collision 3 5 11 13 22 ?_
  decide +kernel

theorem step23166 : Forces 16 158 16 [1,3,0,14,8,0,12,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step25073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25074⟩, True.intro⟩, True.intro⟩, step25075⟩, True.intro⟩, step25076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23167 : Forces 16 158 16 [1,3,0,14,8,0,12,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad435692e5a0e548314398834618830c2),(58,p 0x3e72d431692e520e4c8314398834518828c2),(174,p 0x3e6ad431692e520e4c8314398834518828c2),(173,p 0x3e6ad42d692e520e4c831439882c518828c2),(405,p 0x365ad42d692a4a0e447314318824418820c2),(404,p 0xb96b51321071e318a1c318818c2),(87,p 0x16b588420318c1c318818c2),(144,p 0x2d6b10840631818c6)] ?_
  decide +kernel

theorem step21369 : Forces 16 158 15 [1,3,0,14,8,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23163⟩, True.intro⟩, True.intro⟩, step23164⟩, True.intro⟩, step23165⟩, True.intro⟩, True.intro⟩, step23166⟩, step23167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21370 : Forces 16 158 15 [1,3,0,0,8,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0xfbe7ad435692e520e290612828f34618830c2),(1111,p 0x1b5cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step21371 : Forces 16 158 15 [1,3,0,0,8,0,12,14,9,10,0,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x7df396a18b48b5a0990628f2c518828c2),(833,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step23168 : Forces 16 158 16 [1,3,0,0,8,0,12,0,9,10,14,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step23169 : Forces 16 158 16 [1,3,15,0,8,0,12,0,9,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step25078 : Forces 16 158 17 [1,3,0,15,8,0,12,0,9,10,14,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step25079 : Forces 16 158 17 [1,3,16,15,8,0,12,0,9,10,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step25080 : Forces 16 158 17 [1,3,0,15,8,16,12,0,9,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step25081 : Forces 16 158 17 [1,3,0,15,8,0,12,16,9,10,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ec58d62863124c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step25082 : Forces 16 158 17 [1,3,0,15,8,0,12,0,9,10,14,16,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e549314398834618830c2),(4,p 0x2e520e4c8314398834518828c2),(4,p 0x15250722398a24418820c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step23170 : Forces 16 158 16 [1,3,0,15,8,0,12,0,9,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step25078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25079⟩, True.intro⟩, True.intro⟩, step25080⟩, True.intro⟩, step25081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23171 : Forces 16 158 16 [1,3,0,0,8,15,12,0,9,10,14,0,6,5,2] [] Required := by
  refine priced 10002 [(513,p 0x7cf62c7b1431892e520e250610828f2c518828c2),(1538,p 0xd630990838b1c318818c2),(257,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step23172 : Forces 16 158 16 [1,3,0,0,8,0,12,15,9,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step23173 : Forces 16 158 16 [1,3,0,0,8,0,12,0,9,10,14,15,6,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41ca92628f34618830c2),(4,p 0x5ca41c990628f34518828c2),(4,p 0x54941c88e628b24418820c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step21372 : Forces 16 158 15 [1,3,0,0,8,0,12,0,9,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step23168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23169⟩, step23170⟩, True.intro⟩, step23171⟩, True.intro⟩, step23172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21373 : Forces 16 158 15 [1,3,0,0,8,0,12,0,9,10,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41ca90628f34618830c2),(58,p 0x7ce5a862d25ca41c990628f34518828c2),(174,p 0x7cd5a862d25ca41c990628f34518828c2),(173,p 0x7cd5a85ad25ca41c990628f2c518828c2),(405,p 0x6cb5a85ad254941c88e628d24418820c2),(404,p 0x2e5ad44c841c78c628b1c318818c2),(87,p 0x5ad621080c63091c318818c2),(144,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step19568 : Forces 16 158 14 [1,3,0,0,8,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21368⟩, step21369⟩, True.intro⟩, step21370⟩, True.intro⟩, step21371⟩, True.intro⟩, True.intro⟩, step21372⟩, step21373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15999 : Forces 16 158 13 [1,3,0,0,8,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19568
  decide +kernel

theorem step16000 : Forces 16 158 13 [1,3,0,0,8,0,0,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(64,p 0x1f7cf5a86ad22d682ea92628f34618830c2),(641,p 0x1f7cd5a862d22d682a990628f2c518828c2),(577,p 0x6d72d6a2278c628b1c318818c2),(256,p 0x6d72d6a1e68c628b1c318818c2),(65,p 0x1b2d6b1e68c628b1c318818c2),(256,p 0x192d6b1e68c628b1c318818c2),(449,p 0x3c63182108)] ?_
  decide +kernel

theorem step16001 : Forces 16 158 13 [1,3,0,0,8,0,0,0,9,10,12,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x1f3d8b1ec50e624baea92628f34618830c2),(334,p 0x1f3d8b1cc50c624baa990628f2c518828c2),(1000,p 0xc63099e68c628b1c318818c2),(333,p 0x113c63182108),(1000,p 0x39ce)] ?_
  decide +kernel

theorem step16002 : Forces 16 158 13 [1,3,0,0,8,0,0,0,9,10,0,12,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0xf9eb50d5a4baea90628f34618830c2),(58,p 0xf9cb50c5a4baa990628f34518828c2),(174,p 0xf9ab50c5a4baa990628f34518828c2),(173,p 0xf9ab50b5a4baa990628f2c518828c2),(405,p 0xd96b50b5a4aa688e628d24418820c2),(404,p 0x5cb5a89a278c628b1c318818c2),(87,p 0x2d6b2278c63091c318818c2),(144,p 0x5ad644f18c61218c6)] ?_
  decide +kernel

theorem step9955 : Forces 16 158 12 [1,3,0,0,8,0,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step15995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15996⟩, step15997⟩, True.intro⟩, step15998⟩, step15999⟩, step16000⟩, True.intro⟩, True.intro⟩, step16001⟩, step16002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4575 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,10,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9955
  decide +kernel

theorem step4576 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(270,p 0x3e7b167cd524bae992628f34618830c2),(271,p 0x3e7b166cb524baa990628f34518828c2),(270,p 0x3e7b166cb524baa990628f2c518828c2),(90,p 0x3e7b1664b524aa688e628d2c518828c2),(811,p 0x14a5113c631818c6)] ?_
  decide +kernel

theorem step4577 : Forces 16 158 11 [1,3,0,0,8,0,0,0,9,0,0,10,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0x1f7cb524baa990628f34518828c2),(155,p 0x1f6cb524baa990628f34518828c2),(56,p 0x1f5cb524ba698e628d2c418820c2),(84,p 0x1f5cb524aa688e628d24418820c2),(113,p 0x195cb524aa688e628b24418820c2),(84,p 0x195cb5249a688e628b24418820c2),(168,p 0x175ca5249a278e628b24318818c2),(29,p 0x175ca52499e78c628b24318818c2),(168,p 0x175ca52499e78c628b1c318818c2),(225,p 0xbaa52924cf1cc61218c6),(140,p 0xbaa52924cf18c61218c6),(56,p 0x2e52944cf18c61218c6),(590,p 0x2e529444f18c61218c6)] ?_
  decide +kernel

theorem step1735 : Forces 16 158 10 [1,3,0,0,8,0,0,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step4569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4570⟩, step4571⟩, True.intro⟩, step4572⟩, step4573⟩, step4574⟩, True.intro⟩, step4575⟩, step4576⟩, step4577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4578 : Forces 16 158 11 [1,3,0,0,8,0,0,0,0,9,0,0,6,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a32baea92628f34618830c2),(4,p 0x7df356a32baa990628f34518828c2),(4,p 0x7d92d6a2eaa688e628b24418820c2),(2,p 0x64b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step4579 : Forces 16 158 11 [1,3,10,0,8,0,0,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 12 15 13 ?_
  decide +kernel

theorem step4580 : Forces 16 158 11 [1,3,0,10,8,0,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(310,p 0x3ef9eb51b5d7549314418834618830c2),(233,p 0x3ef9ab5195d54c8314398834518828c2),(77,p 0x3ef9ab5175d54c831439882c518828c2),(78,p 0x3ed98b5175d544731439882c518828c2),(77,p 0x3ec98b51755544731439882c518828c2),(78,p 0x3ec98b51755544731431882c518828c2),(77,p 0x3ec98b51755344731431882c518828c2),(78,p 0x3ec96b5175533c6314318824418820c2)] ?_
  decide +kernel

theorem step4581 : Forces 16 158 11 [1,3,0,0,8,10,0,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3ef9eb5195d528e612728f34618830c2),(370,p 0x64b5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4582 : Forces 16 158 11 [1,3,0,0,8,0,10,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 9998 [(192,p 0x3ef9eb51b5cb41ca92628f34618830c2),(193,p 0x3ef9ab5175ca41c990628f2c518828c2),(384,p 0x3ef9ab51754a41c890628f2c518828c2),(769,p 0x36b96b5154c841c78c628b1c318818c2),(193,p 0x2d6b26421018c61218c6),(384,p 0x4a52)] ?_
  decide +kernel

theorem step4583 : Forces 16 158 11 [1,3,0,0,8,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(81,p 0x3ef9eb5192d282a990628f34618830c2),(163,p 0x3ef9eb5192d282a990628f34518828c2),(81,p 0x3ef9ab5172d282a990628f34518828c2),(407,p 0x3ef9ab5172d282a990628f2c518828c2),(731,p 0x36b96b51525282278c628b1c318818c2),(244,p 0x36b96b51525282268c628b1c318818c2),(244,p 0x1294863182108)] ?_
  decide +kernel

theorem step16003 : Forces 16 158 13 [1,3,0,0,8,0,0,0,10,9,0,0,6,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4baea92628f34618830c2),(4,p 0x3ef9ab50c5a4baa990628f34518828c2),(4,p 0x3ec96b50b5a4aa688e628b24418820c2),(2,p 0x192d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step16004 : Forces 16 158 13 [1,3,12,0,8,0,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5913c63182108)] ?_
  decide +kernel

theorem step16005 : Forces 16 158 13 [1,3,0,12,8,0,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 80 [(1,p 0x1f7cf5a862d25d7549314398834618830c2),(5,p 0x1f7cd5a862d25d54c8314398834518828c2),(2,p 0x1f6cb5a85ad25533c731431882c518828c2),(1,p 0xb5ac89e318c),(5,p 0x89e318c),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step16006 : Forces 16 158 13 [1,3,0,0,8,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1f7cf5a86ad25d528e612728f34618830c2),(1111,p 0x6d72d6a2678e730b1c318818c2),(555,p 0x44739c2108)] ?_
  decide +kernel

theorem step21374 : Forces 16 158 15 [1,3,0,0,8,0,12,0,10,9,0,0,6,5,2] [14] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21375 : Forces 16 158 15 [1,3,14,0,8,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step23174 : Forces 16 158 16 [1,3,0,14,8,0,12,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step23175 : Forces 16 158 16 [1,3,15,14,8,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step25083 : Forces 16 158 17 [1,3,0,14,8,15,12,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b96838a4184a0a34618830c2),(4,p 0x3ef9ab50c5a4b948389418420a34518828c2),(4,p 0x1f64b5a85ad254941c420c24418820c2),(2,p 0x64b5ac42101c318818c2)] ?_
  decide +kernel

theorem step25084 : Forces 16 158 17 [1,3,16,14,8,15,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step25085 : Forces 16 158 17 [1,3,0,14,8,15,12,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step25086 : Forces 16 158 17 [1,3,0,14,8,15,12,0,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step25087 : Forces 16 158 17 [1,3,0,14,8,15,12,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 11 14 27 ?_
  decide +kernel

theorem step23176 : Forces 16 158 16 [1,3,0,14,8,15,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step25083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25085⟩, True.intro⟩, True.intro⟩, step25086⟩, step25087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23177 : Forces 16 158 16 [1,3,0,14,8,0,12,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ab50b5a45ad04c831439882c518828c2),(834,p 0x6d72d6a1e318a1c318818c2)] ?_
  decide +kernel

theorem step23178 : Forces 16 158 16 [1,3,0,14,8,0,12,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(294,p 0x7cf62c731431892e520e4c8314398834518828c2),(588,p 0x3e7b16358a2e520e44831439882c518828c2),(589,p 0x631821081a318a1c318818c2),(1176,p 0x8420318c)] ?_
  decide +kernel

theorem step23179 : Forces 16 158 16 [1,3,0,14,8,0,12,0,10,9,0,15,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad435692e5a0e548314398834618830c2),(58,p 0x3e72d431692e520e4c8314398834518828c2),(174,p 0x3e6ad431692e520e4c8314398834518828c2),(173,p 0x3e6ad42d692e520e4c831439882c518828c2),(405,p 0x365ad42d692a4a0e447314318824418820c2),(404,p 0xb96b51321071e318a1c318818c2),(87,p 0x16b588420318c1c318818c2),(144,p 0x2d6b10840631818c6)] ?_
  decide +kernel

theorem step21376 : Forces 16 158 15 [1,3,0,14,8,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step23174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23175⟩, True.intro⟩, True.intro⟩, step23176⟩, True.intro⟩, step23177⟩, True.intro⟩, True.intro⟩, step23178⟩, step23179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21377 : Forces 16 158 15 [1,3,0,0,8,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0xfbe7ad435692e520e290612828f34618830c2),(1111,p 0x1b5cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step21378 : Forces 16 158 15 [1,3,0,0,8,0,12,14,10,9,0,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x7df396a18b48b5a0990628f2c518828c2),(833,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step21379 : Forces 16 158 15 [1,3,0,0,8,0,12,0,10,9,14,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0xf9ec58e62863125ca41c990628f34518828c2),(715,p 0x6b184c841c78c628b1c318818c2),(714,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step21380 : Forces 16 158 15 [1,3,0,0,8,0,12,0,10,9,0,14,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41ca90628f34618830c2),(58,p 0x7ce5a862d25ca41c990628f34518828c2),(174,p 0x7cd5a862d25ca41c990628f34518828c2),(173,p 0x7cd5a85ad25ca41c990628f2c518828c2),(405,p 0x6cb5a85ad254941c88e628d24418820c2),(404,p 0x2e5ad44c841c78c628b1c318818c2),(87,p 0x5ad621080c63091c318818c2),(144,p 0xb5ac421018c61218c6)] ?_
  decide +kernel

theorem step19569 : Forces 16 158 14 [1,3,0,0,8,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step21374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21375⟩, step21376⟩, True.intro⟩, step21377⟩, True.intro⟩, step21378⟩, True.intro⟩, True.intro⟩, step21379⟩, step21380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16007 : Forces 16 158 13 [1,3,0,0,8,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine advance 12 15 ?_ step19569
  decide +kernel

theorem step16008 : Forces 16 158 13 [1,3,0,0,8,0,0,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(64,p 0x1f7cf5a86ad22d682ea92628f34618830c2),(641,p 0x1f7cd5a862d22d682a990628f2c518828c2),(577,p 0x6d72d6a2278c628b1c318818c2),(256,p 0x6d72d6a1e68c628b1c318818c2),(65,p 0x1b2d6b1e68c628b1c318818c2),(256,p 0x192d6b1e68c628b1c318818c2),(449,p 0x3c63182108)] ?_
  decide +kernel

theorem step16009 : Forces 16 158 13 [1,3,0,0,8,0,0,0,10,9,12,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x1f3d8b1ec50e624baea92628f34618830c2),(334,p 0x1f3d8b1cc50c624baa990628f2c518828c2),(1000,p 0xc63099e68c628b1c318818c2),(333,p 0x113c63182108),(1000,p 0x39ce)] ?_
  decide +kernel

theorem step16010 : Forces 16 158 13 [1,3,0,0,8,0,0,0,10,9,0,12,6,5,2] [] Required := by
  refine priced 10000 [(173,p 0xf9eb50d5a4baea90628f34618830c2),(58,p 0xf9cb50c5a4baa990628f34518828c2),(174,p 0xf9ab50c5a4baa990628f34518828c2),(173,p 0xf9ab50b5a4baa990628f2c518828c2),(405,p 0xd96b50b5a4aa688e628d24418820c2),(404,p 0x5cb5a89a278c628b1c318818c2),(87,p 0x2d6b2278c63091c318818c2),(144,p 0x5ad644f18c61218c6)] ?_
  decide +kernel

theorem step9956 : Forces 16 158 12 [1,3,0,0,8,0,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step16003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16004⟩, step16005⟩, True.intro⟩, step16006⟩, step16007⟩, step16008⟩, True.intro⟩, True.intro⟩, step16009⟩, step16010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4584 : Forces 16 158 11 [1,3,0,0,8,0,0,0,10,9,0,0,6,5,2] [] Required := by
  refine advance 12 14 ?_ step9956
  decide +kernel

theorem step4585 : Forces 16 158 11 [1,3,0,0,8,0,0,0,0,9,10,0,6,5,2] [] Required := by
  refine priced 101 [(5,p 0x3e7b163d8a32baea92628f34618830c2),(1,p 0x3e7b16358a32bae990628f34518828c2),(1,p 0x3e7b16358a32bae990628f2c518828c2),(1,p 0x3e7b16358a2ebaa890628f2c518828c2),(1,p 0xc630aa278c63091c318818c2),(3,p 0xc6309a278c63091c318818c2),(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step4586 : Forces 16 158 11 [1,3,0,0,8,0,0,0,0,9,0,10,6,5,2] [] Required := by
  refine priced 40 [(3,p 0x1f356a32baa990628f34518828c2),(1,p 0x192d6a2aaa278e628b24318818c2),(1,p 0x192d6a2aaa278c628b1c318818c2),(1,p 0x2d6b2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step1736 : Forces 16 158 10 [1,3,0,0,8,0,0,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step4578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4579⟩, step4580⟩, True.intro⟩, step4581⟩, step4582⟩, step4583⟩, step4584⟩, True.intro⟩, step4585⟩, step4586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1737 : Forces 16 158 10 [1,3,0,0,8,0,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62cdb2baa990628f34518828c2),(1,p 0x154d13c631818c6)] ?_
  decide +kernel

theorem step1738 : Forces 16 158 10 [1,3,0,0,8,0,0,0,0,0,0,9,6,5,2] [] Required := by
  refine priced 10001 [(407,p 0x3efaebaa990628f34518828c2),(155,p 0x3edaebaa990628f34518828c2),(56,p 0x3ebaeba698e628d2c418820c2),(84,p 0x3ebaeaa688e628d24418820c2),(113,p 0x32baeaa688e628b24418820c2),(84,p 0x32bae9a688e628b24418820c2),(168,p 0x2ebaa9a278e628b24318818c2),(29,p 0x2ebaa99e78c628b24318818c2),(168,p 0x2ebaa99e78c628b1c318818c2),(225,p 0x175554cf1cc61218c6),(140,p 0x175554cf18c61218c6),(56,p 0x175534cf18c61218c6),(590,p 0x1755344f18c61218c6)] ?_
  decide +kernel

theorem step825 : Forces 16 158 9 [1,3,0,0,8,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step1729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1730⟩, step1731⟩, True.intro⟩, step1732⟩, step1733⟩, step1734⟩, step1735⟩, step1736⟩, step1737⟩, step1738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
