import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1999 : Forces 16 158 10 [1,6,0,0,8,0,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a32baea92628f34618830c2),(4,p 0x1f7df356a32baa990628f34518828c2),(4,p 0x1f7d92d6a2eaa688e628b24418820c2),(2,p 0x1f64b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step5226 : Forces 16 158 11 [1,6,9,0,8,0,0,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195d754931478c41862083102),(4,p 0xfbef9ab5195d54c831478c41852082902),(4,p 0xfbec96b51755344731458841842082102),(2,p 0xfb25ad64d13c63182108)] ?_
  decide +kernel

theorem step5227 : Forces 16 158 11 [1,6,9,10,8,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8caebaa498a1cc40c61863083182),(4,p 0x1f7df356a32baa99062873103186),(4,p 0x7df64b5a8baa9a2398a),(2,p 0x7d92d6b2689e318c)] ?_
  decide +kernel

theorem step5228 : Forces 16 158 11 [1,6,9,0,8,10,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(247,p 0x7df7cf5a8caeb94730939478c41862083102),(494,p 0x7df7cf5a8caea94730939478c41862083102),(123,p 0x3ec96b5954c739c2108),(124,p 0xf98c6154c739c2108),(123,p 0xf98c61344739c2108)] ?_
  decide +kernel

theorem step10759 : Forces 16 158 12 [1,6,9,0,8,0,10,0,0,4,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10760 : Forces 16 158 12 [1,6,9,11,8,0,10,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10761 : Forces 16 158 12 [1,6,9,0,8,11,10,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(18018,p 0x3efbe7ad46572d0714830941478c41862083102),(13514,p 0x3efbe7ad4657290714830841478c41862083102),(22522,p 0x3efbe7ad4657290714830841478c41852082902),(45045,p 0x1f7d9316a2ea94838841868a41842082102),(27027,p 0xfb2b96b51544841c2108)] ?_
  decide +kernel

theorem step10762 : Forces 16 158 12 [1,6,9,0,8,0,10,11,0,4,0,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(1,p 0x3efbe7ad464b4a0524e54831478c41852082902),(1,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x3efb262d45ca4a0524e44731458a41842082102),(1,p 0x7d95cb5a852523c63142108)] ?_
  decide +kernel

theorem step10763 : Forces 16 158 12 [1,6,9,0,8,0,10,0,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step10764 : Forces 16 158 12 [1,6,9,0,8,0,10,0,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step10765 : Forces 16 158 12 [1,6,9,0,8,0,10,0,0,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(400,p 0x3e7b587cf5a8cae520e54931478c41862083102),(133,p 0x3e7b587cf5a8cae520e54831478c41852082902),(67,p 0x3e7b587cf5a8cae520e4c831478c41852082902),(400,p 0x3e7b5864c5a8baa520e44731458a41842082102),(67,p 0xf9ed6192d6a2aa90838f1cc5162106)] ?_
  decide +kernel

theorem step10766 : Forces 16 158 12 [1,6,9,0,8,0,10,0,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step5229 : Forces 16 158 11 [1,6,9,0,8,0,10,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10760⟩, True.intro⟩, step10761⟩, True.intro⟩, step10762⟩, step10763⟩, True.intro⟩, step10764⟩, step10765⟩, step10766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10767 : Forces 16 158 12 [1,6,9,0,8,0,0,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step10768 : Forces 16 158 12 [1,6,9,11,8,0,0,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step10769 : Forces 16 158 12 [1,6,9,0,8,11,0,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(247,p 0x3efbe7ad464b4a0b94730939478c41862083102),(494,p 0x3efbe7ad464b4a0a94730939478c41862083102),(123,p 0x1f64b5aca92940739c2108),(124,p 0x7cc630a92940739c2108),(123,p 0x1f318c12948739c2108)] ?_
  decide +kernel

theorem step10770 : Forces 16 158 12 [1,6,9,0,8,0,11,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(1,p 0x3efbe7ad464b4a0524e54831478c41852082902),(1,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x3efb262d45ca4a0524e44731458a41842082102),(1,p 0x7d95cb5a852523c63142108)] ?_
  decide +kernel

theorem step10771 : Forces 16 158 12 [1,6,9,0,8,0,0,10,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step10772 : Forces 16 158 12 [1,6,9,0,8,0,0,10,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step10773 : Forces 16 158 12 [1,6,9,0,8,0,0,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 9998 [(439,p 0x3e7b587cf5a8c98941754931478c41862083102),(87,p 0x3e7b587cf5a8c96941554831478c41862083102),(439,p 0x3e7b5864c5a8a94941344731458a41842082102),(175,p 0xf9ed6192d6a2a525044f18c5162106)] ?_
  decide +kernel

theorem step10774 : Forces 16 158 12 [1,6,9,0,8,0,0,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step5230 : Forces 16 158 11 [1,6,9,0,8,0,0,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10768⟩, True.intro⟩, step10769⟩, step10770⟩, True.intro⟩, step10771⟩, True.intro⟩, step10772⟩, step10773⟩, step10774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5231 : Forces 16 158 11 [1,6,9,0,8,0,0,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(163,p 0x7df7cf5a862d265754a31478c41862083102),(244,p 0x7df7cf5a862d25d754931478c41862083102),(162,p 0x7df7cf5a862d25d554931478c41862083102),(81,p 0x7df64c5a85ad255544731468a41852082902),(244,p 0x7df64c5a85ad25553c731458a41842082102),(407,p 0x3ec96b5913c63182108)] ?_
  decide +kernel

theorem step5232 : Forces 16 158 11 [1,6,9,0,8,0,0,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x7df3d8b1ec5195d754931478c41862083102),(416,p 0x7df3d8b1ac5195d54c831478c41852082902),(417,p 0xe6b49a239ce)] ?_
  decide +kernel

theorem step5233 : Forces 16 158 11 [1,6,9,0,8,0,0,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x7cf6b0f9eb5195d754931478c41862083102),(119,p 0x7cf6b0f9eb5195d554931478c41862083102),(40,p 0x7cf6b0f9eb5195d544831468a41852082902),(516,p 0x7cf6b0c98b51755344731458a41842082102),(119,p 0x1f3dac325ad455544f1cc5162106)] ?_
  decide +kernel

theorem step5234 : Forces 16 158 11 [1,6,9,0,8,0,0,0,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step2000 : Forces 16 158 10 [1,6,9,0,8,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step5226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5227⟩, True.intro⟩, step5228⟩, step5229⟩, step5230⟩, step5231⟩, True.intro⟩, step5232⟩, step5233⟩, step5234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2001 : Forces 16 158 10 [1,6,0,9,8,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(141,p 0xfbef9ab5195d7549314418834618830c2),(704,p 0xfbef9ab5195d54c8314398834518828c2),(141,p 0xfbec96b51755544731431882c518828c2)] ?_
  decide +kernel

theorem step2002 : Forces 16 158 10 [1,6,0,0,8,9,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0xfbef9eb5195d528e614728f34618830c2),(370,p 0x7d92d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step5235 : Forces 16 158 11 [1,6,0,0,8,0,9,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10775 : Forces 16 158 12 [1,6,10,0,8,0,9,0,0,4,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10776 : Forces 16 158 12 [1,6,10,11,8,0,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10777 : Forces 16 158 12 [1,6,10,0,8,11,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(18018,p 0x3efbe7ad46572d0714830941478c41862083102),(13514,p 0x3efbe7ad4657290714830841478c41862083102),(22522,p 0x3efbe7ad4657290714830841478c41852082902),(45045,p 0x1f7d9316a2ea94838841868a41842082102),(27027,p 0xfb2b96b51544841c2108)] ?_
  decide +kernel

theorem step10778 : Forces 16 158 12 [1,6,10,0,8,0,9,11,0,4,0,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(1,p 0x3efbe7ad464b4a0524e54831478c41852082902),(1,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x3efb262d45ca4a0524e44731458a41842082102),(1,p 0x7d95cb5a852523c63142108)] ?_
  decide +kernel

theorem step10779 : Forces 16 158 12 [1,6,10,0,8,0,9,0,11,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x3efbe7ad43d69325a0e54a31478e41862083102),(334,p 0x3efb262d42d692a520e44731468a41852082902),(333,p 0x3efb262d42d692a520e44731458a41842082102),(333,p 0x7d95cb5a842103c63142108)] ?_
  decide +kernel

theorem step10780 : Forces 16 158 12 [1,6,10,0,8,0,9,0,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10781 : Forces 16 158 12 [1,6,10,0,8,0,9,0,0,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(400,p 0x3e7b587cf5a8cae520e54931478c41862083102),(133,p 0x3e7b587cf5a8cae520e54831478c41852082902),(67,p 0x3e7b587cf5a8cae520e4c831478c41852082902),(400,p 0x3e7b5864c5a8baa520e44731458a41842082102),(67,p 0xf9ed6192d6a2aa90838f1cc5162106)] ?_
  decide +kernel

theorem step10782 : Forces 16 158 12 [1,6,10,0,8,0,9,0,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step5236 : Forces 16 158 11 [1,6,10,0,8,0,9,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10776⟩, True.intro⟩, step10777⟩, True.intro⟩, step10778⟩, step10779⟩, True.intro⟩, step10780⟩, step10781⟩, step10782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5237 : Forces 16 158 11 [1,6,0,10,8,0,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 204 [(1,p 0x7df7cf5a8cae5a0e54a31449883c718838c2),(16,p 0x7df7cd5a8cae520e4c8314398834518828c2),(3,p 0x7df64b5a8baa520e44831439882c518828c2),(2,p 0x3dad16b59344841c18c6)] ?_
  decide +kernel

theorem step5238 : Forces 16 158 11 [1,6,0,0,8,10,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 5002 [(29,p 0x7df7cf5a8cae5a0e29061482913c718838c2),(261,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(29,p 0x7df7cf5a8caa520e290612828f34618830c2),(116,p 0x3efb25ad45d5250710830b24418820c2),(29,p 0x7df2d6b2a890838b1c318818c2),(101,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step5239 : Forces 16 158 11 [1,6,0,0,8,0,9,10,0,4,0,0,0,3,2] [] Required := by
  refine priced 9997 [(152,p 0x7df7cf5a8c96940b49ca9262913c618830c2),(315,p 0x7df7cf5a8c96940b49ca90628f34518828c2),(30,p 0x7df7cf5a8b96940a49c990628f34518828c2),(295,p 0x7df6cc5a8b94940a49c890628d2c518828c2),(172,p 0x7df64c5a8b94940a49c890628b2c418820c2),(234,p 0x3edae5ad45494a078c62891c318818c2)] ?_
  decide +kernel

theorem step5240 : Forces 16 158 11 [1,6,0,0,8,0,9,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 10006 [(299,p 0x7df7cf5a87ad264b41ca9462913c718838c2),(149,p 0x7df7cf5a87ad264b41ca94628f3c618830c2),(448,p 0x7df64b5a85ad254a41c78e628b2c418820c2),(149,p 0xfb25ad625080c63091c318818c2)] ?_
  decide +kernel

theorem step5241 : Forces 16 158 11 [1,6,0,0,8,0,9,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(260,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(32,p 0x7df3d8b1ec5195cb41c990628f34518828c2),(98,p 0x7df3d8b1ac5195cb41c990628f34518828c2),(324,p 0x7df3d8b1ac5195ca41c990628f34518828c2),(33,p 0x7df3d8b1ac5195ca41c990628f2c518828c2),(97,p 0x7df3d8b18c5175ca41c990628f2c518828c2),(325,p 0x3e631855121070e63091c318818c2),(97,p 0x1ad6894a418c6)] ?_
  decide +kernel

theorem step5242 : Forces 16 158 11 [1,6,0,0,8,0,9,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(118,p 0x7cf6b0f9eb51b64b41ca9462913c618830c2),(211,p 0x7cf6b0f9eb5195ca41ca90628f3c618830c2),(236,p 0x7cf6b0f9eb5195ca41ca90628f34518828c2),(376,p 0x7cf6b0c98b51754a41c88e628b2c418820c2),(141,p 0x7cf6b0c96b51554841c78e628b24318818c2)] ?_
  decide +kernel

theorem step5243 : Forces 16 158 11 [1,6,0,0,8,0,9,0,0,4,0,0,10,3,2] [] Required := by
  refine priced 10002 [(164,p 0x3ef9eb5195cb41ca92628f34618830c2),(410,p 0x3ef9eb5195ca41ca90628f34518828c2),(246,p 0x3ec98b51754a41c88e628d2c518828c2),(491,p 0x36b96b5154c841c78c628b1c318818c2),(82,p 0x32b96b51544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2003 : Forces 16 158 10 [1,6,0,0,8,0,9,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step5235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5236⟩, step5237⟩, True.intro⟩, step5238⟩, True.intro⟩, step5239⟩, step5240⟩, True.intro⟩, step5241⟩, step5242⟩, step5243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5244 : Forces 16 158 11 [1,6,0,0,8,0,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282ea92628f34618830c2),(4,p 0xfbef9ab5192d282a990628f34518828c2),(4,p 0xfbec96b51729282688e628b24418820c2),(2,p 0x3ec96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step10783 : Forces 16 158 12 [1,6,10,0,8,0,0,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step10784 : Forces 16 158 12 [1,6,10,11,8,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step10785 : Forces 16 158 12 [1,6,10,0,8,11,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(247,p 0x3efbe7ad464b4a0b94730939478c41862083102),(494,p 0x3efbe7ad464b4a0a94730939478c41862083102),(123,p 0x1f64b5aca92940739c2108),(124,p 0x7cc630a92940739c2108),(123,p 0x1f318c12948739c2108)] ?_
  decide +kernel

theorem step10786 : Forces 16 158 12 [1,6,10,0,8,0,11,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(1,p 0x3efbe7ad464b4a0524e54831478c41852082902),(1,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x3efb262d45ca4a0524e44731458a41842082102),(1,p 0x7d95cb5a852523c63142108)] ?_
  decide +kernel

theorem step10787 : Forces 16 158 12 [1,6,10,0,8,0,0,9,11,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(392,p 0x3efbe7ad4356918b41754a31478c41862083102),(79,p 0x3efbe6ad4316916b4154c831478c41852082902),(78,p 0x3efbe62d4316916b4154c831468a41852082902),(314,p 0x1f7d9316a16b49544831468a41852082902),(510,p 0xfb25ad63c63182108)] ?_
  decide +kernel

theorem step10788 : Forces 16 158 12 [1,6,10,0,8,0,0,9,0,4,11,0,0,3,2] [] Required := by
  refine priced 9999 [(45,p 0x3ef9ec58f628d98941754931478c41862083102),(449,p 0x3ef9ec58f628c96941754931478c41862083102),(45,p 0x3ef9ec58f628c9694174c831478c41852082902),(90,p 0x3ef9ec58d628c9694174c831478c41852082902),(45,p 0x3ef9ec58d628c9694154c831478c41852082902),(45,p 0x3ef9ec58d628c9694154c831468a41852082902),(90,p 0x3ef98c58c628b96941544731468a41852082902),(382,p 0x7cc6304a523c63182108)] ?_
  decide +kernel

theorem step10789 : Forces 16 158 12 [1,6,10,0,8,0,0,9,0,4,0,11,0,3,2] [] Required := by
  refine priced 9998 [(439,p 0x3e7b587cf5a8c98941754931478c41862083102),(87,p 0x3e7b587cf5a8c96941554831478c41862083102),(439,p 0x3e7b5864c5a8a94941344731458a41842082102),(175,p 0xf9ed6192d6a2a525044f18c5162106)] ?_
  decide +kernel

theorem step10790 : Forces 16 158 12 [1,6,10,0,8,0,0,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step5245 : Forces 16 158 11 [1,6,10,0,8,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10784⟩, True.intro⟩, step10785⟩, step10786⟩, True.intro⟩, step10787⟩, True.intro⟩, step10788⟩, step10789⟩, step10790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5246 : Forces 16 158 11 [1,6,0,10,8,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(18018,p 0x7df7cf5a8c969417549314398834618830c2),(13514,p 0x7df7cf5a8c969415548314398834618830c2),(22522,p 0x7df7cf5a8c969415548314398834518828c2),(45045,p 0x7df64c5a8b94941544731431882c418820c2),(27027,p 0xfb2b96b50a4a489a318a1c318818c2)] ?_
  decide +kernel

theorem step5247 : Forces 16 158 11 [1,6,0,0,8,10,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(57,p 0x7df7cf5a8c96941728e61272913c618830c2),(518,p 0x7df7cf5a8c96941728e612728f34618830c2),(57,p 0x7df7cf5a8c96941528e612728f34618830c2),(115,p 0x7df64c5a8b94941520e60e728d2c418820c2),(58,p 0x7df64b5a8a94941120e60e728d2c418820c2),(172,p 0x3efae5ad454a4a088e730b1c318818c2),(115,p 0xfb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step5248 : Forces 16 158 11 [1,6,0,0,8,0,10,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 9997 [(152,p 0x7df7cf5a8c96940b49ca9262913c618830c2),(315,p 0x7df7cf5a8c96940b49ca90628f34518828c2),(30,p 0x7df7cf5a8b96940a49c990628f34518828c2),(295,p 0x7df6cc5a8b94940a49c890628d2c518828c2),(172,p 0x7df64c5a8b94940a49c890628b2c418820c2),(234,p 0x3edae5ad45494a078c62891c318818c2)] ?_
  decide +kernel

theorem step5249 : Forces 16 158 11 [1,6,0,0,8,0,0,9,10,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(87,p 0x7df7cf5a872d231682ea9462913c618830c2),(87,p 0x7df7cf5a872d231682ea94628f34618830c2),(87,p 0x7df7cf5a862d231682ea94628f34618830c2),(261,p 0x7df7cd5a862d22d682a990628f34518828c2),(174,p 0x7df7cc5a862d22d682a990628d2c518828c2),(87,p 0x7df64c5a85ad22d682a990628d2c518828c2),(608,p 0x7d92d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step5250 : Forces 16 158 11 [1,6,0,0,8,0,0,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 9997 [(15,p 0x7df3d8b1ec51b31282ea92628f34618830c2),(424,p 0x7df3d8b1ec5192d282ea92628f34618830c2),(15,p 0x7df3d8b1ec5192d282e990628f34518828c2),(318,p 0x7df3d8b1ac5192d282a990628f34518828c2),(15,p 0x7df3d8b1ac5192d282a990628d2c518828c2),(91,p 0x3e63185ca4a088c630b1c318818c2),(310,p 0xf98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step5251 : Forces 16 158 11 [1,6,0,0,8,0,0,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(23,p 0x7cf6b0f9eb51931282aa9262913c618830c2),(337,p 0x7cf6b0f9eb51931282aa92628f34618830c2),(23,p 0x7cf6b0f9eb5192d282aa92628f34618830c2),(225,p 0x7cf6b0f9eb5192d282aa90628f34518828c2),(383,p 0x7cf6b0c98b51529282a88e628b2c418820c2),(68,p 0x7cf6b0c96b51529282278c628b24318818c2)] ?_
  decide +kernel

theorem step5252 : Forces 16 158 11 [1,6,0,0,8,0,0,9,0,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(149,p 0x3ef9eb5192d282ea92629134618830c2),(448,p 0x3ef9eb5172d282a990628f34518828c2),(149,p 0x3ed98b5172d282a890628d2c518828c2),(150,p 0x3ab96b51529282278c628b24318818c2),(447,p 0x36b96b51529282278c628b1c318818c2),(150,p 0x36b96b51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step2004 : Forces 16 158 10 [1,6,0,0,8,0,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step5244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5245⟩, step5246⟩, True.intro⟩, step5247⟩, step5248⟩, True.intro⟩, step5249⟩, True.intro⟩, step5250⟩, step5251⟩, step5252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2005 : Forces 16 158 10 [1,6,0,0,8,0,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(85,p 0xfbef9eb50f5a4caea94628f3c618830c2),(255,p 0xfbef9eb50e5a4caea94628f3c618830c2),(86,p 0xfbef9eb50e5a4caea94628f34618830c2),(68,p 0xfbed98b50c5a4baa98e628d2c518828c2),(170,p 0xfbec96b50b5a4aaa88e628d2c418820c2),(289,p 0xfbec96b50b5a4aa678e628d2c418820c2),(34,p 0xfb6b96b50b5a4aa678e628b24318818c2),(196,p 0x7d92d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step2006 : Forces 16 158 10 [1,6,0,0,8,0,0,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 9999 [(527,p 0xfbe7b163d8a32baea92628f34618830c2),(109,p 0xfbe7b16358a32bae990628f34518828c2),(54,p 0xfbe7b16358a32baa990628f34518828c2),(73,p 0xfbe7b16358a32baa890628d2c518828c2),(36,p 0xfbe6b16318a2ebaa88e628b2c518828c2),(55,p 0x7cc630aa688c630b1c318818c2),(245,p 0x7cc6309a278c63091c318818c2),(54,p 0x3dad2688e73891c318818c2)] ?_
  decide +kernel

theorem step2007 : Forces 16 158 10 [1,6,0,0,8,0,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(321,p 0xf9ed61f3d6a32baea92628f34618830c2),(256,p 0xf9ed61f3d6a32baaa90628f34618830c2),(320,p 0xf9ed619316a2eaaa88e628b2c418820c2),(193,p 0xf9ed6192d6a2aaa278c628b24318818c2)] ?_
  decide +kernel

theorem step2008 : Forces 16 158 10 [1,6,0,0,8,0,0,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(278,p 0x7df3d6a32baea92628f34618830c2),(278,p 0x7df3d6a32baa990628f34518828c2),(138,p 0x7d9316a2eaaa88e628d2c518828c2),(139,p 0x7d9316a2eaaa88e628d2c418820c2),(556,p 0x6d72d6a2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step881 : Forces 16 158 9 [1,6,0,0,8,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2000⟩, step2001⟩, True.intro⟩, step2002⟩, step2003⟩, step2004⟩, step2005⟩, True.intro⟩, step2006⟩, step2007⟩, step2008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step882 : Forces 16 158 9 [1,6,0,0,0,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(330,p 0x1f7df3d6a32bae51cc4cf34618830c2),(271,p 0x1f7df3d6a32baa51cc44f34618830c2),(420,p 0x1f7d92d6a2eaa641cc3cb24418820c2),(30,p 0x1f6572d6a2a9a239cc3491c318818c2),(30,p 0x1f6572d6a2a99e39cc3491c318818c2),(30,p 0x1f6572d6a2689e39cc3491c318818c2)] ?_
  decide +kernel

theorem step883 : Forces 16 158 9 [1,6,0,0,0,0,8,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(133,p 0x1f7df3d6a32b9683954cf3c618830c2),(67,p 0x1f7df3d6a32b96839544f34518828c2),(333,p 0x1f7df3d6a32b94839544f34518828c2),(100,p 0x1f7d9316a2ea9483913cd2c518828c2),(367,p 0x1f7d9316a2ea9483913cd2c418820c2),(267,p 0x1f6572d6a2a890838f3491c318818c2)] ?_
  decide +kernel

theorem step2009 : Forces 16 158 10 [1,6,0,0,0,0,0,8,0,4,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a505d54cf34618830c2),(4,p 0x1f7df356a325a5055344f34518828c2),(4,p 0x1f7d92d6a2e52504d13cb24418820c2),(2,p 0x1f64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step5253 : Forces 16 158 11 [1,6,9,0,0,0,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282eaa678c41862083102),(4,p 0xfbef9ab5192d282a9a278c41852082902),(4,p 0xfbec96b51729282689e58841842082102),(2,p 0xfb25ad625291e6962108)] ?_
  decide +kernel

theorem step5254 : Forces 16 158 11 [1,6,9,10,0,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(18018,p 0x7df7cf5a8c9694175531ca40c51862883142),(13514,p 0x7df7cf5a8c9694155511ca40c51862883142),(22522,p 0x7df7cf5a8c9694155511ca40c51852882942),(45045,p 0x1f7d9316a2e52505513c62902946),(27027,p 0xfb2b96b50a4a489a314a)] ?_
  decide +kernel

theorem step10791 : Forces 16 158 12 [1,6,9,0,10,0,0,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step10792 : Forces 16 158 12 [1,6,9,11,10,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step10793 : Forces 16 158 12 [1,6,9,0,10,11,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(677,p 0x3efbe7ad464b4a0a94730939478c41862083102),(100,p 0x3efb262d45ca4a0a90730839468a41842082102),(75,p 0x7df5cb5a8a94941120e6162106),(50,p 0x1f6572d6a2a52504473982108),(176,p 0x1f6572d6a2a4a504473982108),(50,p 0x7d95cb5a8a92940839c2108)] ?_
  decide +kernel

theorem step10794 : Forces 16 158 12 [1,6,9,0,10,0,11,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(1,p 0x3efbe7ad464b4a0524e54831478c41852082902),(1,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x3efb262d45ca4a0524e44731458a41842082102),(1,p 0x7d95cb5a852523c63142108)] ?_
  decide +kernel

theorem step10795 : Forces 16 158 12 [1,6,9,0,10,0,0,8,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step10796 : Forces 16 158 12 [1,6,9,0,10,0,0,8,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step10797 : Forces 16 158 12 [1,6,9,0,10,0,0,8,0,4,0,11,0,3,2] [] Required := by
  refine priced 9998 [(439,p 0x3e7b587cf5a8c98941754931478c41862083102),(87,p 0x3e7b587cf5a8c96941554831478c41862083102),(439,p 0x3e7b5864c5a8a94941344731458a41842082102),(175,p 0xf9ed6192d6a2a525044f18c5162106)] ?_
  decide +kernel

theorem step10798 : Forces 16 158 12 [1,6,9,0,10,0,0,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step5255 : Forces 16 158 11 [1,6,9,0,10,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10792⟩, True.intro⟩, step10793⟩, step10794⟩, True.intro⟩, step10795⟩, True.intro⟩, step10796⟩, step10797⟩, step10798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5256 : Forces 16 158 11 [1,6,9,0,0,10,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x7df7cf5a8c96941728e62a88e41862083102),(223,p 0x7df7cf5a8c96941728e62678c41862083102),(318,p 0x7df7cf5a8c96941528e62278c41862083102),(78,p 0x7df64c5a8b94941520e62268a41852082902),(335,p 0x7df64c5a8b94941320e61e58841842082102),(95,p 0x1f6d72d6a2a52504473986922106),(86,p 0x1f6572d6a2a4a504473986922106),(94,p 0x7d95cb5a8a9294111ce61a2108)] ?_
  decide +kernel

theorem step5257 : Forces 16 158 11 [1,6,9,0,0,0,10,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(212,p 0x7df7cf5a8c96940b49caa688e41862083102),(105,p 0x7df7cf5a8c96940b49caa278c41862083102),(212,p 0x7df7cf5a8c96940a49caa278c41852082902),(370,p 0x7df64c5a8b94940a49c89e58a41842082102),(106,p 0x7df64c5a8a94940949c89e58a41842082102),(265,p 0xfb2b96b50a4a47962108)] ?_
  decide +kernel

theorem step5258 : Forces 16 158 11 [1,6,9,0,0,0,0,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(18018,p 0x7df7cf5a862d22d682eaa678c41862083102),(13514,p 0x7df7cf5a862d22d682aaa278c41862083102),(22522,p 0x7df7cf5a862d22d682aaa278c41852082902),(45045,p 0x3efb262d42d692a89e68a41842082102),(27027,p 0x1f6572d6a2269a2108)] ?_
  decide +kernel

theorem step5259 : Forces 16 158 11 [1,6,9,0,0,0,0,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 10004 [(180,p 0x7df3d8b1ec51931282eaa678c41862083102),(361,p 0x7df3d8b1ec5192d282eaa678c41862083102),(180,p 0x7df3d8b1ec5192d282eaa278c41852082902),(180,p 0xf98c60a4a489a5922106),(270,p 0x3e631825291e6962108),(180,p 0x739c2108)] ?_
  decide +kernel

theorem step5260 : Forces 16 158 11 [1,6,9,0,0,0,0,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x7cf6b0f9eb5192d282eaa678c41862083102),(298,p 0x7cf6b0f9eb5192d282aaa278c41862083102),(416,p 0x7cf6b0c98b51729282a89e58a41842082102),(179,p 0x1f3dac3262d454a4a089e6962106),(179,p 0x739c294a)] ?_
  decide +kernel

theorem step5261 : Forces 16 158 11 [1,6,9,0,0,0,0,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step2010 : Forces 16 158 10 [1,6,9,0,0,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step5253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5254⟩, step5255⟩, step5256⟩, step5257⟩, True.intro⟩, step5258⟩, True.intro⟩, step5259⟩, step5260⟩, step5261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2011 : Forces 16 158 10 [1,6,0,9,0,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(370,p 0xfbef9eb5192d282eaa2414834618830c2),(62,p 0xfbef9eb5192d282eaa2394834518828c2),(124,p 0xfbef9ab5192d282a9a2394834518828c2),(123,p 0xfbed98b5172d282a89e31482c518828c2),(432,p 0xfbec96b51729282689a314824418820c2)] ?_
  decide +kernel

theorem step5262 : Forces 16 158 11 [1,6,0,0,9,0,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d282ea92628f34618830c2),(4,p 0xfbef9ab5192d282a990628f34518828c2),(4,p 0xfbec96b51729282688e628b24418820c2),(2,p 0x3ec96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step10799 : Forces 16 158 12 [1,6,10,0,9,0,0,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96941754931478c41862083102),(4,p 0x7df7cd5a8c9694154c831478c41852082902),(4,p 0x7df64b5a8b94941344731458841842082102),(2,p 0x1f64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step10800 : Forces 16 158 12 [1,6,10,11,9,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a0baa498a1cc40c61863083182),(4,p 0xfbef9ab5192d282a99062873103186),(4,p 0x3efb25ad45ca4a09a2398a),(2,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step10801 : Forces 16 158 12 [1,6,10,0,9,11,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(677,p 0x3efbe7ad464b4a0a94730939478c41862083102),(100,p 0x3efb262d45ca4a0a90730839468a41842082102),(75,p 0x7df5cb5a8a94941120e6162106),(50,p 0x1f6572d6a2a52504473982108),(176,p 0x1f6572d6a2a4a504473982108),(50,p 0x7d95cb5a8a92940839c2108)] ?_
  decide +kernel

theorem step10802 : Forces 16 158 12 [1,6,10,0,9,0,11,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(1,p 0x3efbe7ad464b4a0524e54831478c41852082902),(1,p 0x3efb662d45ca4a0524e44831468a41852082902),(1,p 0x3efb262d45ca4a0524e44731458a41842082102),(1,p 0x7d95cb5a852523c63142108)] ?_
  decide +kernel

theorem step10803 : Forces 16 158 12 [1,6,10,0,9,0,0,8,11,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(392,p 0x3efbe7ad4356918b41754a31478c41862083102),(79,p 0x3efbe6ad4316916b4154c831478c41852082902),(78,p 0x3efbe62d4316916b4154c831468a41852082902),(314,p 0x1f7d9316a16b49544831468a41852082902),(510,p 0xfb25ad63c63182108)] ?_
  decide +kernel

theorem step10804 : Forces 16 158 12 [1,6,10,0,9,0,0,8,0,4,11,0,0,3,2] [] Required := by
  refine priced 9999 [(45,p 0x3ef9ec58f628d98941754931478c41862083102),(449,p 0x3ef9ec58f628c96941754931478c41862083102),(45,p 0x3ef9ec58f628c9694174c831478c41852082902),(90,p 0x3ef9ec58d628c9694174c831478c41852082902),(45,p 0x3ef9ec58d628c9694154c831478c41852082902),(45,p 0x3ef9ec58d628c9694154c831468a41852082902),(90,p 0x3ef98c58c628b96941544731468a41852082902),(382,p 0x7cc6304a523c63182108)] ?_
  decide +kernel

theorem step10805 : Forces 16 158 12 [1,6,10,0,9,0,0,8,0,4,0,11,0,3,2] [] Required := by
  refine priced 9998 [(439,p 0x3e7b587cf5a8c98941754931478c41862083102),(87,p 0x3e7b587cf5a8c96941554831478c41862083102),(439,p 0x3e7b5864c5a8a94941344731458a41842082102),(175,p 0xf9ed6192d6a2a525044f18c5162106)] ?_
  decide +kernel

theorem step10806 : Forces 16 158 12 [1,6,10,0,9,0,0,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step5263 : Forces 16 158 11 [1,6,10,0,9,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10800⟩, True.intro⟩, step10801⟩, step10802⟩, True.intro⟩, step10803⟩, True.intro⟩, step10804⟩, step10805⟩, step10806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5264 : Forces 16 158 11 [1,6,0,10,9,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(18018,p 0x7df7cf5a8c969417549314398834618830c2),(13514,p 0x7df7cf5a8c969415548314398834618830c2),(22522,p 0x7df7cf5a8c969415548314398834518828c2),(45045,p 0x7df64c5a8b94941544731431882c418820c2),(27027,p 0xfb2b96b50a4a489a318a1c318818c2)] ?_
  decide +kernel

theorem step5265 : Forces 16 158 11 [1,6,0,0,9,10,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(57,p 0x7df7cf5a8c96941728e61272913c618830c2),(518,p 0x7df7cf5a8c96941728e612728f34618830c2),(57,p 0x7df7cf5a8c96941528e612728f34618830c2),(115,p 0x7df64c5a8b94941520e60e728d2c418820c2),(58,p 0x7df64b5a8a94941120e60e728d2c418820c2),(172,p 0x3efae5ad454a4a088e730b1c318818c2),(115,p 0xfb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step5266 : Forces 16 158 11 [1,6,0,0,9,0,10,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 9997 [(152,p 0x7df7cf5a8c96940b49ca9262913c618830c2),(315,p 0x7df7cf5a8c96940b49ca90628f34518828c2),(30,p 0x7df7cf5a8b96940a49c990628f34518828c2),(295,p 0x7df6cc5a8b94940a49c890628d2c518828c2),(172,p 0x7df64c5a8b94940a49c890628b2c418820c2),(234,p 0x3edae5ad45494a078c62891c318818c2)] ?_
  decide +kernel

theorem step5267 : Forces 16 158 11 [1,6,0,0,9,0,0,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(87,p 0x7df7cf5a872d231682ea9462913c618830c2),(87,p 0x7df7cf5a872d231682ea94628f34618830c2),(87,p 0x7df7cf5a862d231682ea94628f34618830c2),(261,p 0x7df7cd5a862d22d682a990628f34518828c2),(174,p 0x7df7cc5a862d22d682a990628d2c518828c2),(87,p 0x7df64c5a85ad22d682a990628d2c518828c2),(608,p 0x7d92d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step5268 : Forces 16 158 11 [1,6,0,0,9,0,0,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 9997 [(15,p 0x7df3d8b1ec51b31282ea92628f34618830c2),(424,p 0x7df3d8b1ec5192d282ea92628f34618830c2),(15,p 0x7df3d8b1ec5192d282e990628f34518828c2),(318,p 0x7df3d8b1ac5192d282a990628f34518828c2),(15,p 0x7df3d8b1ac5192d282a990628d2c518828c2),(91,p 0x3e63185ca4a088c630b1c318818c2),(310,p 0xf98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step5269 : Forces 16 158 11 [1,6,0,0,9,0,0,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(23,p 0x7cf6b0f9eb51931282aa9262913c618830c2),(337,p 0x7cf6b0f9eb51931282aa92628f34618830c2),(23,p 0x7cf6b0f9eb5192d282aa92628f34618830c2),(225,p 0x7cf6b0f9eb5192d282aa90628f34518828c2),(383,p 0x7cf6b0c98b51529282a88e628b2c418820c2),(68,p 0x7cf6b0c96b51529282278c628b24318818c2)] ?_
  decide +kernel

theorem step5270 : Forces 16 158 11 [1,6,0,0,9,0,0,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(149,p 0x3ef9eb5192d282ea92629134618830c2),(448,p 0x3ef9eb5172d282a990628f34518828c2),(149,p 0x3ed98b5172d282a890628d2c518828c2),(150,p 0x3ab96b51529282278c628b24318818c2),(447,p 0x36b96b51529282278c628b1c318818c2),(150,p 0x36b96b51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step2012 : Forces 16 158 10 [1,6,0,0,9,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step5262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5263⟩, step5264⟩, True.intro⟩, step5265⟩, step5266⟩, True.intro⟩, step5267⟩, True.intro⟩, step5268⟩, step5269⟩, step5270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2013 : Forces 16 158 10 [1,6,0,0,0,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(256,p 0xfbef9eb5192d282e51cc4cf34618830c2),(257,p 0xfbef9eb5192d282a51cc44f34618830c2),(513,p 0xfbec98b51729282641cc3cd24418820c2),(256,p 0xfb2b96b51525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step2014 : Forces 16 158 10 [1,6,0,0,0,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(74,p 0xfbef9eb5192d281693954513c618830c2),(318,p 0xfbef9eb5192d2816939544f34518828c2),(98,p 0xfbef9eb5172d2814939544f34518828c2),(588,p 0xfbec98b517292814939144d2c418820c2),(197,p 0x1f6572d6a12948d2c91c318818c2)] ?_
  decide +kernel

theorem step2015 : Forces 16 158 10 [1,6,0,0,0,0,0,8,9,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0xfbef9eb50d5a462d05d555134618830c2),(208,p 0xfbed98b50b5a45ad055344d2c518828c2),(417,p 0x7df64b5a85ad24cf34b24418820c2),(208,p 0xfb25ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step2016 : Forces 16 158 10 [1,6,0,0,0,0,0,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(62,p 0xfbe7b163d8a3262505d54d134618830c2),(82,p 0xfbe7b163d8a3262505d545134618830c2),(206,p 0xfbe7b163d8a325a505d545134618830c2),(62,p 0xfbe7b163d8a325a505d544f34618830c2),(144,p 0xfbe7b163d8a325a505d544d34618830c2),(185,p 0xfbe7b16358a2e5a5055344d2c518828c2),(61,p 0xfbe6b16318a2e5a505513cd2c518828c2),(309,p 0x1f318c2a4a5044f2c91c318818c2),(41,p 0x7cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step2017 : Forces 16 158 10 [1,6,0,0,0,0,0,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xf9ed61f3d6a3262505554d134618830c2),(38,p 0xf9ed61f3d6a3262505554cf34618830c2),(95,p 0xf9ed61f3d6a3262505554cd34618830c2),(38,p 0xf9ed61f356a3262505554cd34618830c2),(227,p 0xf9ed61f356a325a5055344d2c518828c2),(76,p 0xf9ed61b316a2e525055144d2c518828c2),(454,p 0xf9ed619316a2a52504d13cb24418820c2)] ?_
  decide +kernel

theorem step2018 : Forces 16 158 10 [1,6,0,0,0,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0x7df3d6a2e5a5055544f34518828c2),(715,p 0x6d72d6a2a525044f34b24318818c2)] ?_
  decide +kernel

theorem step884 : Forces 16 158 9 [1,6,0,0,0,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2010⟩, step2011⟩, step2012⟩, step2013⟩, step2014⟩, True.intro⟩, step2015⟩, True.intro⟩, step2016⟩, step2017⟩, step2018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step885 : Forces 16 158 9 [1,6,0,0,0,0,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(245,p 0x1f7df3d6a1eb4995d55513c618830c2),(82,p 0x1f7df3d6a1ab4975d54cf3c618830c2),(41,p 0x1f7df3d6a1ab4975d544f3c618830c2),(82,p 0x1f7df3d6a18b4975d544f34618830c2),(82,p 0x1f7d9316a18b4975513cd2c518828c2),(81,p 0x1f7d9316a16b4955513cd2c518828c2),(41,p 0x1f7d92d6a16b4954d13cd24418820c2),(287,p 0x1f7d92d6a16b4954d13cb24418820c2),(41,p 0x1f7d72d6a16b49544f34b24418820c2),(184,p 0x3ec96b5913cd2c91c318818c2)] ?_
  decide +kernel

theorem step886 : Forces 16 158 9 [1,6,0,0,0,0,0,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1f7cf62c7b146575d544f34618830c2),(185,p 0x3e63185d544d2c91c318818c2),(185,p 0x3e63184d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step887 : Forces 16 158 9 [1,6,0,0,0,0,0,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(192,p 0x1f3dac3e7ad46d95d554f3c618830c2),(289,p 0x1f3dac3e7ad465755544f34518828c2),(96,p 0x1f3dac3262d45d55513cd2c418820c2),(288,p 0x1f3dac3262d45d54d13cd2c418820c2),(97,p 0x1f3dac3262d45d54d13cb2c418820c2),(144,p 0x1f3dac3262d45554513cb24418820c2),(48,p 0x1f3dac3262d45554513cb24318818c2)] ?_
  decide +kernel

theorem step888 : Forces 16 158 9 [1,6,0,0,0,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10000 [(196,p 0xfbe7ad46575d54cf34618830c2),(392,p 0xfbe7ad465755544f34518828c2),(196,p 0xfb262d45d55513cd2c418820c2),(589,p 0xdae5ad455344f34b24318818c2)] ?_
  decide +kernel

theorem step346 : Forces 16 158 7 [1,0,6,0,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(100,p 0x3efbe7ad46575d54cf1c831a3082),(233,p 0x3efbe7ad46575d54cf18831a3082),(100,p 0x3efbe7ad465755544f18831a3082),(67,p 0x3efbe7ad465755344d1883162882),(533,p 0x3efb262d45d54d13cb1483122082),(167,p 0x3ecae5ad455344f34910830e1882),(33,p 0x3ecae5ad455344d34910830e1882),(100,p 0xeb25ad64d13cd14a50e1882)] ?_
  decide +kernel

theorem step347 : Forces 16 158 7 [1,0,0,6,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(18018,p 0x3efbe7ad46575d54c729069a3082),(13514,p 0x3efbe7ad465755544729069a3082),(22522,p 0x3efbe7ad46575554472906962882),(45045,p 0x3efb262d45d55513c62905922082),(27027,p 0xfb2b96b51545134629438e1882),(63063,p 0xa1082)] ?_
  decide +kernel

end Pure16L158
