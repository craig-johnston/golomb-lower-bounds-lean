import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3150 : Forces 15 137 10 [1,6,0,0,8,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa990628f34518828c2),(2,p 0x75d2d6a2eaa688e628d24418820c2),(2,p 0x1d2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step7722 : Forces 15 137 11 [1,6,9,0,8,0,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d54c831478c41852082902),(2,p 0x3ae96b51755344731468841842082102),(2,p 0xe96b5954d13c63142108)] ?_
  decide +kernel

theorem step7723 : Forces 15 137 11 [1,6,9,10,8,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d396a32baa99062873103186),(2,p 0x3ae96b5175534473143188),(2,p 0x74b5acaa689e318a)] ?_
  decide +kernel

theorem step7724 : Forces 15 137 11 [1,6,9,0,8,10,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x1d74e5a8daea94730839478c41862083102),(715,p 0xeae5ad45514473982108)] ?_
  decide +kernel

theorem step16813 : Forces 15 137 12 [1,6,9,0,8,0,10,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16814 : Forces 15 137 12 [1,6,9,11,8,0,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16815 : Forces 15 137 12 [1,6,9,0,8,11,10,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(43,p 0xeba72d47572d0714830a41478e41862083102),(86,p 0xeba72d4757290714830841478e41862083102),(431,p 0xeba72d4657290712830841478c41852082902),(259,p 0xeba72d45d5290712830841478c41852082902),(603,p 0x3ab96b5154c841c2108)] ?_
  decide +kernel

theorem step16816 : Forces 15 137 12 [1,6,9,0,8,0,10,11,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xeba72d45cb4a0524e4c831468c41852082902),(417,p 0x1d5cb5a8a92940f18c5162106),(417,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step16817 : Forces 15 137 12 [1,6,9,0,8,0,10,0,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step16818 : Forces 15 137 12 [1,6,9,0,8,0,10,0,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step16819 : Forces 15 137 12 [1,6,9,0,8,0,10,0,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7725 : Forces 15 137 11 [1,6,9,0,8,0,10,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16814⟩, True.intro⟩, step16815⟩, True.intro⟩, step16816⟩, step16817⟩, True.intro⟩, step16818⟩, step16819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7726 : Forces 15 137 11 [1,6,9,0,8,0,0,10,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(725,p 0x1d74e5a8b9694154c831468c41852082902),(145,p 0x1d74e5a8b94941544831468c41852082902),(289,p 0x7572d6a2a525044f18c5162106),(435,p 0x1d5cb5a8a9294113c63142108),(145,p 0x1e318c)] ?_
  decide +kernel

theorem step7727 : Forces 15 137 11 [1,6,9,0,8,0,0,0,10,4,0,0,3,2] [] Required := by
  refine priced 10005 [(131,p 0x1d74e5a872d25d754931478c41862083102),(392,p 0x1d74e5a872d25d554831478c41862083102),(131,p 0x1d74e5a872d25d54c831468a41852082902),(653,p 0x3ab96b51544f18c5162106),(66,p 0xe96b5913c63182108)] ?_
  decide +kernel

theorem step7728 : Forces 15 137 11 [1,6,9,0,8,0,0,0,0,4,10,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195d54c831478c41852082902),(434,p 0x1cc6154d13c63142108)] ?_
  decide +kernel

theorem step7729 : Forces 15 137 11 [1,6,9,0,8,0,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step3151 : Forces 15 137 10 [1,6,9,0,8,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7723⟩, True.intro⟩, step7724⟩, step7725⟩, step7726⟩, step7727⟩, True.intro⟩, step7728⟩, step7729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3152 : Forces 15 137 10 [1,6,0,9,8,0,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x3ae9cb5195d54c8314398834518828c2),(434,p 0x74b5acaa689e318a1c318818c2)] ?_
  decide +kernel

theorem step3153 : Forces 15 137 10 [1,6,0,0,8,9,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 80 [(2,p 0x3ae9cb51d5d528e612729134618830c2),(2,p 0x3ae9cb51d5d528e610728f34618830c2),(1,p 0x3ae9cb5195d524e610728f34518828c2),(1,p 0x3ae9cb51755524e610728f34518828c2),(4,p 0x1d5cb5a8aa288e73091c318818c2),(1,p 0xc6304210)] ?_
  decide +kernel

theorem step7730 : Forces 15 137 11 [1,6,0,0,8,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16820 : Forces 15 137 12 [1,6,10,0,8,0,9,0,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step16821 : Forces 15 137 12 [1,6,10,11,8,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step16822 : Forces 15 137 12 [1,6,10,0,8,11,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(43,p 0xeba72d47572d0714830a41478e41862083102),(86,p 0xeba72d4757290714830841478e41862083102),(431,p 0xeba72d4657290712830841478c41852082902),(259,p 0xeba72d45d5290712830841478c41852082902),(603,p 0x3ab96b5154c841c2108)] ?_
  decide +kernel

theorem step16823 : Forces 15 137 12 [1,6,10,0,8,0,9,11,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(40,p 0xeba72d474b4a05a4e54831478c41852082902),(321,p 0xeba72d45cb4a0524e54831478c41852082902),(603,p 0xeba72d45ca4a0524e4c831468a41852082902),(201,p 0x7572d6a2a52503c63142908),(200,p 0x7572d6a2a4a503c63142108)] ?_
  decide +kernel

theorem step16824 : Forces 15 137 12 [1,6,10,0,8,0,9,0,11,4,0,0,3,2] [] Required := by
  refine priced 9999 [(96,p 0xeba72d439692e5a0e54a31478e41862083102),(385,p 0xeba72d439692e520e54831478c41852082902),(192,p 0xeba72d431692e520e4c831478c41852082902),(192,p 0x1d5cb5a8a90838f18c5162106),(577,p 0x1d5cb5a8990838f18c5162106)] ?_
  decide +kernel

theorem step16825 : Forces 15 137 12 [1,6,10,0,8,0,9,0,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0xe9cc58e628eae5a0e54931478e41862083102),(225,p 0xe9cc58e628cae520e4c831478c41852082902),(337,p 0xe9cc58e628cae520e4c831478a41852082902),(225,p 0xe9cc58e628bae520e4c831478a41852082902),(337,p 0xe630aa2420e3c63142108)] ?_
  decide +kernel

theorem step16826 : Forces 15 137 12 [1,6,10,0,8,0,9,0,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7731 : Forces 15 137 11 [1,6,10,0,8,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16821⟩, True.intro⟩, step16822⟩, True.intro⟩, step16823⟩, step16824⟩, True.intro⟩, step16825⟩, step16826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7732 : Forces 15 137 11 [1,6,0,10,8,0,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1d74e5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7733 : Forces 15 137 11 [1,6,0,0,8,10,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(65,p 0x1d74e5a8eb65a0e29061482913c618830c2),(65,p 0x1d74e5a8eae520e29061482913c618830c2),(65,p 0x1d74e5a8eae520e290614829134618830c2),(519,p 0x1d74e5a8cae520e250610828f34518828c2),(130,p 0x7572d6a2a990838b1c318818c2),(520,p 0x7572d6a2a890838b1c318818c2),(130,p 0x7572d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step7734 : Forces 15 137 11 [1,6,0,0,8,0,9,10,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x1d74e5a8c96940a49ca92628f34518828c2),(454,p 0x1d74e5a8b94940a49c890628d2c518828c2),(455,p 0xeae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step7735 : Forces 15 137 11 [1,6,0,0,8,0,9,0,10,4,0,0,3,2] [] Required := by
  refine priced 10004 [(171,p 0x1d74e5a872d25ca41ca92628f3c618830c2),(375,p 0x1d74e5a872d25ca41ca90628f34518828c2),(171,p 0x1d74e5a862d25ca41c990628f34518828c2),(512,p 0xeae5ad454841c78c628b24318818c2),(68,p 0x731821080c63091c318818c2)] ?_
  decide +kernel

theorem step7736 : Forces 15 137 11 [1,6,0,0,8,0,9,0,0,4,10,0,3,2] [] Required := by
  refine priced 10001 [(90,p 0x1d398b1cc51d5cb41ca92628f34518828c2),(770,p 0x1d398b1cc5195ca41c990628f34518828c2),(135,p 0xe9cc5974c941c88e628b24318818c2),(136,p 0x1cc61544841c78e62891c318818c2)] ?_
  decide +kernel

theorem step7737 : Forces 15 137 11 [1,6,0,0,8,0,9,0,0,4,0,10,3,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3154 : Forces 15 137 10 [1,6,0,0,8,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7731⟩, step7732⟩, True.intro⟩, step7733⟩, True.intro⟩, step7734⟩, step7735⟩, True.intro⟩, step7736⟩, step7737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7738 : Forces 15 137 11 [1,6,0,0,8,0,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step7739 : Forces 15 137 11 [1,6,10,0,8,0,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(725,p 0x1d74e5a8b9694154c831468c41852082902),(145,p 0x1d74e5a8b94941544831468c41852082902),(289,p 0x7572d6a2a525044f18c5162106),(435,p 0x1d5cb5a8a9294113c63142108),(145,p 0x1e318c)] ?_
  decide +kernel

theorem step7740 : Forces 15 137 11 [1,6,0,10,8,0,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(60,p 0x1d74e5a8e989415549314418834618830c2),(329,p 0x1d74e5a8c9694154c8314398834518828c2),(539,p 0x1d74e5a8b9694154c8314398834518828c2),(150,p 0x3a5ad654a4a089a318a24318818c2),(120,p 0x1cc615252822318c)] ?_
  decide +kernel

theorem step16827 : Forces 15 137 12 [1,6,0,0,8,10,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16828 : Forces 15 137 12 [1,6,11,0,8,10,0,9,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step16829 : Forces 15 137 12 [1,6,0,11,8,10,0,9,0,4,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d464b4a0a92730839439c834518828c2),(434,p 0xe96b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step16830 : Forces 15 137 12 [1,6,0,0,8,10,11,9,0,4,0,0,3,2] [] Required := by
  refine priced 10004 [(552,p 0x75d396a325a50292714930f34518828c2),(276,p 0x75d396a2e5250292712930f34518828c2),(69,p 0x3ae9cb517292814938d2c418820c2),(413,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step16831 : Forces 15 137 12 [1,6,0,0,8,10,0,9,11,4,0,0,3,2] [] Required := by
  refine priced 137 [(2,p 0xeba72d4396918b41528e612729134618830c2),(6,p 0xeba72d4396918b41528e612728f34618830c2),(2,p 0xeba72d42d6916b41528e612728f34618830c2),(5,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step16832 : Forces 15 137 12 [1,6,0,0,8,10,0,9,0,4,11,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0xe9cc58e628c96941524e610728f34518828c2),(172,p 0xe9cc58e628b96941524e610728d2c418820c2)] ?_
  decide +kernel

theorem step28456 : Forces 15 137 13 [1,6,0,0,8,10,0,9,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28457 : Forces 15 137 13 [1,6,12,0,8,10,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step28458 : Forces 15 137 13 [1,6,0,12,8,10,0,9,0,4,0,11,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step28459 : Forces 15 137 13 [1,6,0,0,8,10,12,9,0,4,0,11,3,2] [] Required := by
  refine priced 10004 [(435,p 0x1d396a325a50292714930f34518828c2),(217,p 0x1d396a2e5250292712930f34518828c2),(218,p 0xe9cb517292814938d2c418820c2),(652,p 0x5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step28460 : Forces 15 137 13 [1,6,0,0,8,10,0,9,12,4,0,11,3,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step28461 : Forces 15 137 13 [1,6,0,0,8,10,0,9,0,4,12,11,3,2] [] Required := by
  refine collision 9 11 11 14 16 ?_
  decide +kernel

theorem step16833 : Forces 15 137 12 [1,6,0,0,8,10,0,9,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step28456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28457⟩, step28458⟩, True.intro⟩, True.intro⟩, step28459⟩, True.intro⟩, step28460⟩, True.intro⟩, step28461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7741 : Forces 15 137 11 [1,6,0,0,8,10,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step16827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16828⟩, step16829⟩, True.intro⟩, True.intro⟩, step16830⟩, True.intro⟩, step16831⟩, True.intro⟩, step16832⟩, step16833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7742 : Forces 15 137 11 [1,6,0,0,8,0,10,9,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x1d74e5a8c96940a49ca92628f34518828c2),(454,p 0x1d74e5a8b94940a49c890628d2c518828c2),(455,p 0xeae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step7743 : Forces 15 137 11 [1,6,0,0,8,0,0,9,10,4,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a862d22d682a990628f34518828c2),(434,p 0x1d2d6b2278c62891c318818c2)] ?_
  decide +kernel

theorem step7744 : Forces 15 137 11 [1,6,0,0,8,0,0,9,0,4,10,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x1d398b1cc5192d282a990628f34518828c2),(344,p 0x1d398b1cc5172d282a990628d2c418820c2),(345,p 0x631818c6)] ?_
  decide +kernel

theorem step16834 : Forces 15 137 12 [1,6,0,0,8,0,0,9,0,4,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step16835 : Forces 15 137 12 [1,6,11,0,8,0,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 9999 [(159,p 0x74e5a8d96941544831468a41852082902),(793,p 0x74e5a8b94941544831468a41852082902),(953,p 0x2d6b1494913463142108),(476,p 0x52523c63182108)] ?_
  decide +kernel

theorem step16836 : Forces 15 137 12 [1,6,0,11,8,0,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 9998 [(476,p 0x74e5a8c9694154c8314398834518828c2),(476,p 0x74e5a8b9694154c8314398834518828c2),(477,p 0x264a503c631818c6)] ?_
  decide +kernel

theorem step28462 : Forces 15 137 13 [1,6,0,0,8,11,0,9,0,4,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28463 : Forces 15 137 13 [1,6,12,0,8,11,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step28464 : Forces 15 137 13 [1,6,0,12,8,11,0,9,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step28465 : Forces 15 137 13 [1,6,0,0,8,11,12,9,0,4,0,10,3,2] [] Required := by
  refine priced 10004 [(435,p 0x1d396a325a50292714930f34518828c2),(217,p 0x1d396a2e5250292712930f34518828c2),(218,p 0xe9cb517292814938d2c418820c2),(652,p 0x5cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step28466 : Forces 15 137 13 [1,6,0,0,8,11,0,9,12,4,0,10,3,2] [] Required := by
  refine priced 10007 [(270,p 0x3a72d439691cb41728e61472933c618830c2),(271,p 0x3a72d439691cb41528e612728f34618830c2),(1081,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step28467 : Forces 15 137 13 [1,6,0,0,8,11,0,9,0,4,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16837 : Forces 15 137 12 [1,6,0,0,8,11,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step28462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28463⟩, step28464⟩, True.intro⟩, True.intro⟩, step28465⟩, True.intro⟩, step28466⟩, True.intro⟩, step28467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16838 : Forces 15 137 12 [1,6,0,0,8,0,11,9,0,4,0,10,3,2] [] Required := by
  refine priced 10002 [(645,p 0x74e5a8b94940a49c990628f2c518828c2),(323,p 0x74e5a8b94940a49c890628d2c418820c2),(645,p 0x2e5ad454a4a078c628b1c318818c2)] ?_
  decide +kernel

theorem step16839 : Forces 15 137 12 [1,6,0,0,8,0,0,9,11,4,0,10,3,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step16840 : Forces 15 137 12 [1,6,0,0,8,0,0,9,0,4,11,10,3,2] [] Required := by
  refine collision 9 11 11 14 15 ?_
  decide +kernel

theorem step7745 : Forces 15 137 11 [1,6,0,0,8,0,0,9,0,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step16834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16835⟩, step16836⟩, True.intro⟩, step16837⟩, step16838⟩, True.intro⟩, step16839⟩, True.intro⟩, step16840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3155 : Forces 15 137 10 [1,6,0,0,8,0,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step7738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7739⟩, step7740⟩, True.intro⟩, step7741⟩, step7742⟩, True.intro⟩, step7743⟩, True.intro⟩, step7744⟩, step7745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3156 : Forces 15 137 10 [1,6,0,0,8,0,0,0,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(333,p 0x3ae9cb50e5a4baaa90628f34618830c2),(334,p 0x3ae9cb50e5a4baaa90628f34518828c2),(666,p 0x1d5cb5a8aa278c628b24318818c2)] ?_
  decide +kernel

theorem step3157 : Forces 15 137 10 [1,6,0,0,8,0,0,0,0,4,9,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a32baa990628f34518828c2),(434,p 0x398c2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step3158 : Forces 15 137 10 [1,6,0,0,8,0,0,0,0,4,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x1d396a32baa990628f34518828c2),(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step1683 : Forces 15 137 9 [1,6,0,0,8,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step3150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3151⟩, step3152⟩, True.intro⟩, step3153⟩, step3154⟩, step3155⟩, step3156⟩, True.intro⟩, step3157⟩, step3158⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
