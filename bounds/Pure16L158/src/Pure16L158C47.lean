import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2904 : Forces 16 158 11 [1,3,0,0,6,0,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a32baea92628f34618830c2),(4,p 0x7df356a32baa990628f34518828c2),(4,p 0x7d92d6a2eaa688e628b24418820c2),(2,p 0x64b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step2905 : Forces 16 158 11 [1,3,10,0,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step2906 : Forces 16 158 11 [1,3,0,10,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(135,p 0x3ef9eb5195d7549314398834618830c2),(676,p 0x3ef9ab5195d54c8314398834518828c2),(135,p 0x3ec96b51755544831439882c518828c2),(135,p 0x64b5acaa689a318a1c318818c2)] ?_
  decide +kernel

theorem step2907 : Forces 16 158 11 [1,3,0,0,6,10,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3ef9eb51b5d528e614729134618830c2),(666,p 0x192d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step6578 : Forces 16 158 12 [1,3,0,0,6,0,10,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step6579 : Forces 16 158 12 [1,3,11,0,6,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step6580 : Forces 16 158 12 [1,3,0,11,6,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x1f7cf5a8dae5a0e549314418834618830c2),(417,p 0x1f7cd5a8cae520e4c8314398834518828c2),(69,p 0x1f6cc5a8bae520e44831439882c518828c2),(209,p 0x1f6cc5a8baa520e44831439882c518828c2),(69,p 0x1f6cc5a8baa520e44731431882c518828c2),(70,p 0x32b96b51544841c318c1c318818c2)] ?_
  decide +kernel

theorem step6581 : Forces 16 158 12 [1,3,0,0,6,11,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(165,p 0x1f7cf5a8fb25a0e29061482913c718838c2),(236,p 0x1f7cf5a8cae5a0e29061482913c718838c2),(189,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(94,p 0xfae5ad4555210710830b24318818c2),(200,p 0x7d72d6a2a89083891c318818c2),(248,p 0x6d72d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step6582 : Forces 16 158 12 [1,3,0,0,6,0,10,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step12070 : Forces 16 158 13 [1,3,0,0,6,0,10,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12071 : Forces 16 158 13 [1,3,12,0,6,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step12072 : Forces 16 158 13 [1,3,0,12,6,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12073 : Forces 16 158 13 [1,3,0,0,6,12,10,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xfbe7ad431692e5a0e290612828f34618830c2),(666,p 0x1b2d6b12840b1c318818c2)] ?_
  decide +kernel

theorem step12074 : Forces 16 158 13 [1,3,0,0,6,0,10,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(139,p 0xfbe7ad4356918b40b59ca94629134618830c2),(417,p 0x7df356a18b48b5a0990628f2c518828c2),(138,p 0x7db316a16b48b5a0890628d2c518828c2),(139,p 0x3ed98b50b5a4890628d2c518828c2),(695,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step12075 : Forces 16 158 13 [1,3,0,0,6,0,10,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 9997 [(256,p 0xf9ec58f6286b125cb41c992628f34618830c2),(513,p 0xf9ec58d62863125ca41c990628f2c518828c2),(513,p 0x63184c841c78c628b1c318818c2),(256,p 0x18c60842068c628b1c318818c2)] ?_
  decide +kernel

theorem step12076 : Forces 16 158 13 [1,3,0,0,6,0,10,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step6583 : Forces 16 158 12 [1,3,0,0,6,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step12070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12071⟩, step12072⟩, True.intro⟩, step12073⟩, True.intro⟩, step12074⟩, True.intro⟩, True.intro⟩, step12075⟩, step12076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6584 : Forces 16 158 12 [1,3,0,0,6,0,10,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f3d8b1ec5195cb41c992628f34618830c2),(357,p 0x1f3d8b1ec5195cb41c990628f34518828c2),(357,p 0x18c6154c841c78c628b1c318818c2),(358,p 0x18c61544841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step6585 : Forces 16 158 12 [1,3,0,0,6,0,10,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 10001 [(526,p 0xf9cb51954a41c990628f2c518828c2),(527,p 0xd98b51754a41c88e628d2c418820c2),(526,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2908 : Forces 16 158 11 [1,3,0,0,6,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step6578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6579⟩, step6580⟩, True.intro⟩, step6581⟩, True.intro⟩, step6582⟩, step6583⟩, True.intro⟩, step6584⟩, step6585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2909 : Forces 16 158 11 [1,3,0,0,6,0,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(147,p 0x3ef9eb5192d282aa92629134618830c2),(74,p 0x3ef9eb5192d282a992628f34618830c2),(73,p 0x3ef9eb5192d282a992628f34518828c2),(441,p 0x3ef9ab5172d282a990628f2c518828c2),(294,p 0x36b96b51525282278c628b1c318818c2),(589,p 0x36b96b51525282268c628b1c318818c2)] ?_
  decide +kernel

theorem step6586 : Forces 16 158 12 [1,3,0,0,6,0,0,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4baea92628f34618830c2),(4,p 0x3ef9ab50c5a4baa990628f34518828c2),(4,p 0x3ec96b50b5a4aa688e628b24418820c2),(2,p 0x192d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step6587 : Forces 16 158 12 [1,3,11,0,6,0,0,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step6588 : Forces 16 158 12 [1,3,0,11,6,0,0,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(117,p 0x1f7cf5a862d25d7549314398834618830c2),(702,p 0x1f7cd5a862d25d54c8314398834518828c2),(117,p 0x1f64b5a85ad25554c831439882c518828c2),(117,p 0x192d6b2689a318a1c318818c2),(58,p 0x64b5ac89e318c1c318818c2)] ?_
  decide +kernel

theorem step6589 : Forces 16 158 12 [1,3,0,0,6,11,0,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1f7cf5a862d25d728e612728f34618830c2),(666,p 0x1b2d6b2678e730b1c318818c2)] ?_
  decide +kernel

theorem step12077 : Forces 16 158 13 [1,3,0,0,6,0,11,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12078 : Forces 16 158 13 [1,3,12,0,6,0,11,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step12079 : Forces 16 158 13 [1,3,0,12,6,0,11,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12080 : Forces 16 158 13 [1,3,0,0,6,12,11,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xfbe7ad431692e5a0e290612828f34618830c2),(666,p 0x1b2d6b12840b1c318818c2)] ?_
  decide +kernel

theorem step12081 : Forces 16 158 13 [1,3,0,0,6,0,11,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(139,p 0xfbe7ad4356918b40b59ca94629134618830c2),(417,p 0x7df356a18b48b5a0990628f2c518828c2),(138,p 0x7db316a16b48b5a0890628d2c518828c2),(139,p 0x3ed98b50b5a4890628d2c518828c2),(695,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step12082 : Forces 16 158 13 [1,3,0,0,6,0,11,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 9997 [(256,p 0xf9ec58f6286b125cb41c992628f34618830c2),(513,p 0xf9ec58d62863125ca41c990628f2c518828c2),(513,p 0x63184c841c78c628b1c318818c2),(256,p 0x18c60842068c628b1c318818c2)] ?_
  decide +kernel

theorem step12083 : Forces 16 158 13 [1,3,0,0,6,0,11,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6590 : Forces 16 158 12 [1,3,0,0,6,0,11,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step12077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12078⟩, step12079⟩, True.intro⟩, step12080⟩, True.intro⟩, step12081⟩, True.intro⟩, True.intro⟩, step12082⟩, step12083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6591 : Forces 16 158 12 [1,3,0,0,6,0,0,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(175,p 0x1f7cf5a86ad231682ea94629134618830c2),(176,p 0x1f7cf5a86ad231682ea92629134618830c2),(175,p 0x1f7cd5a85ad22d682a990628f2c518828c2),(176,p 0xfb662d42d692a890628d2c518828c2),(702,p 0x6d72d6a2268c628b1c318818c2),(175,p 0x1b2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6592 : Forces 16 158 12 [1,3,0,0,6,0,0,0,10,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(76,p 0x1f3d8b1ec50f624caea92628f34618830c2),(306,p 0x1f3d8b1ec50c624baea92628f34618830c2),(381,p 0x1f3d8b1ac50c624baa990628f34518828c2),(306,p 0xc6309a268c628b1c318818c2),(229,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step6593 : Forces 16 158 12 [1,3,0,0,6,0,0,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step2910 : Forces 16 158 11 [1,3,0,0,6,0,0,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step6586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6587⟩, step6588⟩, True.intro⟩, step6589⟩, step6590⟩, step6591⟩, True.intro⟩, True.intro⟩, step6592⟩, step6593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2911 : Forces 16 158 11 [1,3,0,0,6,0,0,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x3e7b163d8a32baea92628f34618830c2),(277,p 0x3e7b16358a2ebaa890628d2c518828c2),(278,p 0xaa278c63091c318818c2)] ?_
  decide +kernel

theorem step2912 : Forces 16 158 11 [1,3,0,0,6,0,0,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 9999 [(795,p 0x1f356a32baa990628f34518828c2),(57,p 0x1b316a2aaa6890628d2c518828c2),(228,p 0x192d6a2aaa278e628b1c318818c2),(227,p 0x2d6b2a9a278c62891c318818c2),(57,p 0xb5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step1276 : Forces 16 158 10 [1,3,0,0,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step2904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2905⟩, step2906⟩, True.intro⟩, step2907⟩, step2908⟩, step2909⟩, step2910⟩, True.intro⟩, step2911⟩, step2912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1277 : Forces 16 158 10 [1,3,0,0,6,0,0,0,0,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(532,p 0x7cf62cfb2bae992628f34618830c2),(106,p 0x7cf62cdb2bae992628f34518828c2),(213,p 0x7cf62ccaebaa990628d2c518828c2),(213,p 0xaa689e318c1c318818c2),(213,p 0x94a439ce)] ?_
  decide +kernel

theorem step1278 : Forces 16 158 10 [1,3,0,0,6,0,0,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 9999 [(588,p 0x3eeb2baa992628f34518828c2),(196,p 0x3ecaeaaa890628f2c518828c2),(66,p 0x2ebaa9a278e628b1c318818c2),(261,p 0x2ebaa9a278c628b1c318818c2),(262,p 0x2ebaa9a268c628b1c318818c2),(196,p 0x2eaaa89e68c628b1c318818c2)] ?_
  decide +kernel

theorem step756 : Forces 16 158 9 [1,3,0,0,0,6,0,0,0,0,0,0,0,5,2] [8] Required := by
  refine priced 118 [(4,p 0x3efbefb2bae51cc4cf34618830c2),(4,p 0x3efbedb2baa49cc44f34518828c2),(4,p 0x3efb2baeaa641cc3cb24418820c2),(2,p 0xfb2baa9a239ce2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
