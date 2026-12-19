import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41172 : Forces 13 101 9 [1,5,0,0,4,0,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step85428 : Forces 13 101 10 [1,5,8,0,4,0,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85429 : Forces 13 101 10 [1,5,8,9,4,0,0,7,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step85430 : Forces 13 101 10 [1,5,8,0,4,9,0,7,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step146719 : Forces 13 101 11 [1,5,8,0,4,0,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146720 : Forces 13 101 11 [1,5,8,10,4,0,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step146721 : Forces 13 101 11 [1,5,8,0,4,10,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step146722 : Forces 13 101 11 [1,5,8,0,4,0,9,7,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146723 : Forces 13 101 11 [1,5,8,0,4,0,9,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step85431 : Forces 13 101 10 [1,5,8,0,4,0,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146720⟩, True.intro⟩, step146721⟩, True.intro⟩, True.intro⟩, step146722⟩, True.intro⟩, step146723⟩, True.intro⟩
  decide +kernel

theorem step85432 : Forces 13 101 10 [1,5,8,0,4,0,0,7,9,3,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316918b41554a31478c41852082902),(625,p 0x3262d4316918b41544831468c41852082902),(892,p 0xc98b5113c63142908)] ?_
  decide +kernel

theorem step85433 : Forces 13 101 10 [1,5,8,0,4,0,0,7,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41173 : Forces 13 101 9 [1,5,8,0,4,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85429⟩, True.intro⟩, step85430⟩, step85431⟩, True.intro⟩, step85432⟩, True.intro⟩, step85433⟩, True.intro⟩
  decide +kernel

theorem step41174 : Forces 13 101 9 [1,5,0,8,4,0,0,7,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step85434 : Forces 13 101 10 [1,5,0,0,4,8,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146724 : Forces 13 101 11 [1,5,9,0,4,8,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146725 : Forces 13 101 11 [1,5,9,10,4,8,0,7,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step225075 : Forces 13 101 12 [1,5,9,0,4,8,10,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step225076 : Forces 13 101 12 [1,5,9,11,4,8,10,7,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step225077 : Forces 13 101 12 [1,5,9,0,4,8,10,7,11,3,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step225078 : Forces 13 101 12 [1,5,9,0,4,8,10,7,0,3,11,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step146726 : Forces 13 101 11 [1,5,9,0,4,8,10,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step225075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225077⟩, True.intro⟩, step225078⟩, True.intro⟩
  decide +kernel

theorem step146727 : Forces 13 101 11 [1,5,9,0,4,8,0,7,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146728 : Forces 13 101 11 [1,5,9,0,4,8,0,7,0,3,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step85435 : Forces 13 101 10 [1,5,9,0,4,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146725⟩, True.intro⟩, True.intro⟩, step146726⟩, True.intro⟩, step146727⟩, True.intro⟩, step146728⟩, True.intro⟩
  decide +kernel

theorem step85436 : Forces 13 101 10 [1,5,0,9,4,8,0,7,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(278,p 0x3262d45494a039ce),(556,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step85437 : Forces 13 101 10 [1,5,0,0,4,8,9,7,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85438 : Forces 13 101 10 [1,5,0,0,4,8,0,7,9,3,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step85439 : Forces 13 101 10 [1,5,0,0,4,8,0,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step41175 : Forces 13 101 9 [1,5,0,0,4,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85435⟩, step85436⟩, True.intro⟩, True.intro⟩, step85437⟩, True.intro⟩, step85438⟩, True.intro⟩, step85439⟩, True.intro⟩
  decide +kernel

theorem step85440 : Forces 13 101 10 [1,5,0,0,4,0,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step85441 : Forces 13 101 10 [1,5,9,0,4,0,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step85442 : Forces 13 101 10 [1,5,0,9,4,0,8,7,0,3,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e448314418834518828c2),(1,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x3262d464a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step85443 : Forces 13 101 10 [1,5,0,0,4,9,8,7,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85444 : Forces 13 101 10 [1,5,0,0,4,0,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step146729 : Forces 13 101 11 [1,5,0,0,4,0,8,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146730 : Forces 13 101 11 [1,5,10,0,4,0,8,7,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146731 : Forces 13 101 11 [1,5,0,10,4,0,8,7,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step146732 : Forces 13 101 11 [1,5,0,0,4,10,8,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146733 : Forces 13 101 11 [1,5,0,0,4,0,8,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step85445 : Forces 13 101 10 [1,5,0,0,4,0,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step146729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146730⟩, step146731⟩, True.intro⟩, step146732⟩, True.intro⟩, True.intro⟩, step146733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41176 : Forces 13 101 9 [1,5,0,0,4,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85441⟩, step85442⟩, True.intro⟩, step85443⟩, True.intro⟩, True.intro⟩, step85444⟩, True.intro⟩, step85445⟩, True.intro⟩
  decide +kernel

theorem step41177 : Forces 13 101 9 [1,5,0,0,4,0,0,7,8,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step85446 : Forces 13 101 10 [1,5,0,0,4,0,0,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step85447 : Forces 13 101 10 [1,5,9,0,4,0,0,7,0,3,8,2] [] Required := by
  refine priced 9999 [(769,p 0xc98941544831468a41852082902),(2308,p 0x12948f3463142108),(769,p 0x739c2108)] ?_
  decide +kernel

theorem step85448 : Forces 13 101 10 [1,5,0,9,4,0,0,7,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step85449 : Forces 13 101 10 [1,5,0,0,4,9,0,7,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step318368 : Forces 13 101 13 [1,5,0,0,4,0,9,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step318369 : Forces 13 101 13 [1,5,12,0,4,0,9,7,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x52523463142908)] ?_
  decide +kernel

theorem step318370 : Forces 13 101 13 [1,5,0,12,4,0,9,7,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step318371 : Forces 13 101 13 [1,5,0,0,4,12,9,7,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step318372 : Forces 13 101 13 [1,5,0,0,4,0,9,7,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step225079 : Forces 13 101 12 [1,5,0,0,4,0,9,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318369⟩, step318370⟩, True.intro⟩, step318371⟩, True.intro⟩, True.intro⟩, step318372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146734 : Forces 13 101 11 [1,5,0,0,4,0,9,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225079
  decide +kernel

theorem step85450 : Forces 13 101 10 [1,5,0,0,4,0,9,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146734
  decide +kernel

theorem step85451 : Forces 13 101 10 [1,5,0,0,4,0,0,7,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step41178 : Forces 13 101 9 [1,5,0,0,4,0,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step85446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85447⟩, step85448⟩, True.intro⟩, step85449⟩, step85450⟩, True.intro⟩, step85451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18586 : Forces 13 101 8 [1,5,0,0,4,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41173⟩, step41174⟩, True.intro⟩, step41175⟩, step41176⟩, True.intro⟩, step41177⟩, True.intro⟩, step41178⟩, True.intro⟩
  decide +kernel

theorem step41179 : Forces 13 101 9 [1,5,0,0,4,0,0,0,7,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step41180 : Forces 13 101 9 [1,5,8,0,4,0,0,0,7,3,0,2] [] Required := by
  refine priced 10003 [(174,p 0x64c5a862d265554931478c41862083102),(69,p 0x64c5a862d255544831468c41852082902),(451,p 0x64c5a862d255544831468a41852082902),(70,p 0x64c5a862d255544731468a41852082902),(729,p 0x19316a18b49544f1cc5162106),(174,p 0x3262d444f3c63142108)] ?_
  decide +kernel

theorem step41181 : Forces 13 101 9 [1,5,0,8,4,0,0,0,7,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d265544731439882c518828c2),(1,p 0x64c5a862d255544731439882c418820c2),(1,p 0x64c5a862d25513c7314318824318818c2)] ?_
  decide +kernel

theorem step41182 : Forces 13 101 9 [1,5,0,0,4,8,0,0,7,3,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d254f1ce60e728d24318818c2),(294,p 0x64c5a862d254f1ce60e728b1c318818c2),(295,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step85452 : Forces 13 101 10 [1,5,0,0,4,0,8,0,7,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85453 : Forces 13 101 10 [1,5,9,0,4,0,8,0,7,3,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4316932620e54a31478e41862083102),(575,p 0x3262d431692a520e44731468a41852082902),(805,p 0xc98b50c5a4a90838f1cc5162106),(574,p 0x318c)] ?_
  decide +kernel

theorem step85454 : Forces 13 101 10 [1,5,0,9,4,0,8,0,7,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step85455 : Forces 13 101 10 [1,5,0,0,4,9,8,0,7,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0x3262d43169325a0e290614828f3c618830c2),(681,p 0xc98b50c5a4a90838d24318818c2),(455,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step85456 : Forces 13 101 10 [1,5,0,0,4,0,8,9,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85457 : Forces 13 101 10 [1,5,0,0,4,0,8,0,7,3,9,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step41183 : Forces 13 101 9 [1,5,0,0,4,0,8,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step85452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85453⟩, step85454⟩, True.intro⟩, step85455⟩, True.intro⟩, step85456⟩, True.intro⟩, True.intro⟩, step85457⟩, True.intro⟩
  decide +kernel

theorem step41184 : Forces 13 101 9 [1,5,0,0,4,0,0,8,7,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step41185 : Forces 13 101 9 [1,5,0,0,4,0,0,0,7,3,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18587 : Forces 13 101 8 [1,5,0,0,4,0,0,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step41179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41180⟩, step41181⟩, True.intro⟩, step41182⟩, step41183⟩, step41184⟩, True.intro⟩, True.intro⟩, step41185⟩, True.intro⟩
  decide +kernel

theorem step41186 : Forces 13 101 9 [1,5,0,0,4,0,0,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step41187 : Forces 13 101 9 [1,5,8,0,4,0,0,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x154513463142908)] ?_
  decide +kernel

theorem step41188 : Forces 13 101 9 [1,5,0,8,4,0,0,0,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41189 : Forces 13 101 9 [1,5,0,0,4,8,0,0,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step225080 : Forces 13 101 12 [1,5,0,0,4,0,8,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step225081 : Forces 13 101 12 [1,5,11,0,4,0,8,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142908)] ?_
  decide +kernel

theorem step225082 : Forces 13 101 12 [1,5,0,11,4,0,8,0,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x55121071e318a1c318818c2),(1,p 0xa90840631818c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step225083 : Forces 13 101 12 [1,5,0,0,4,11,8,0,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0x32990838b1c318818c2),(2,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step387397 : Forces 13 101 14 [1,5,0,0,4,0,8,11,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step387398 : Forces 13 101 14 [1,5,13,0,4,0,8,11,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step424123 : Forces 13 101 15 [1,5,0,13,4,0,8,11,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424124 : Forces 13 101 15 [1,5,14,13,4,0,8,11,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step424125 : Forces 13 101 15 [1,5,0,13,4,14,8,11,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x52521c318818c2),(1,p 0xa4a418c6)] ?_
  decide +kernel

theorem step424126 : Forces 13 101 15 [1,5,0,13,4,0,8,11,14,3,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387399 : Forces 13 101 14 [1,5,0,13,4,0,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step424123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424124⟩, True.intro⟩, True.intro⟩, step424125⟩, True.intro⟩, True.intro⟩, step424126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387400 : Forces 13 101 14 [1,5,0,0,4,13,8,11,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0xc92940b1c318818c2),(2,p 0x14948b1c318818c2)] ?_
  decide +kernel

theorem step387401 : Forces 13 101 14 [1,5,0,0,4,0,8,11,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step318373 : Forces 13 101 13 [1,5,0,0,4,0,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step387397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387398⟩, step387399⟩, True.intro⟩, step387400⟩, True.intro⟩, True.intro⟩, step387401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225084 : Forces 13 101 12 [1,5,0,0,4,0,8,11,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318373
  decide +kernel

theorem step225085 : Forces 13 101 12 [1,5,0,0,4,0,8,0,11,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step146735 : Forces 13 101 11 [1,5,0,0,4,0,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step225080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225081⟩, step225082⟩, True.intro⟩, step225083⟩, True.intro⟩, step225084⟩, step225085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85458 : Forces 13 101 10 [1,5,0,0,4,0,8,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146735
  decide +kernel

theorem step41190 : Forces 13 101 9 [1,5,0,0,4,0,8,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85458
  decide +kernel

theorem step225086 : Forces 13 101 12 [1,5,0,0,4,0,0,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step225087 : Forces 13 101 12 [1,5,11,0,4,0,0,8,0,3,7,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a5044d18c5162106),(1,p 0x14948f3463142108),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step225088 : Forces 13 101 12 [1,5,0,11,4,0,0,8,0,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step225089 : Forces 13 101 12 [1,5,0,0,4,11,0,8,0,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step387402 : Forces 13 101 14 [1,5,0,0,4,0,11,8,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step387403 : Forces 13 101 14 [1,5,13,0,4,0,11,8,0,3,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step424127 : Forces 13 101 15 [1,5,0,13,4,0,11,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step424128 : Forces 13 101 15 [1,5,14,13,4,0,11,8,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441238 : Forces 13 101 16 [1,5,0,13,4,14,11,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441239 : Forces 13 101 16 [1,5,15,13,4,14,11,8,0,3,7,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step441240 : Forces 13 101 16 [1,5,0,13,4,14,11,8,15,3,7,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step424129 : Forces 13 101 15 [1,5,0,13,4,14,11,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step441238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424130 : Forces 13 101 15 [1,5,0,13,4,0,11,8,14,3,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387404 : Forces 13 101 14 [1,5,0,13,4,0,11,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step424127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424128⟩, True.intro⟩, True.intro⟩, step424129⟩, True.intro⟩, True.intro⟩, step424130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424131 : Forces 13 101 15 [1,5,0,0,4,13,11,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step424132 : Forces 13 101 15 [1,5,14,0,4,13,11,8,0,3,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441241 : Forces 13 101 16 [1,5,0,14,4,13,11,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441242 : Forces 13 101 16 [1,5,15,14,4,13,11,8,0,3,7,2] [] Required := by
  refine priced 10000 [(5000,p 0x5252)] ?_
  decide +kernel

theorem step441243 : Forces 13 101 16 [1,5,0,14,4,13,11,8,15,3,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step424133 : Forces 13 101 15 [1,5,0,14,4,13,11,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step441241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424134 : Forces 13 101 15 [1,5,0,0,4,13,11,8,14,3,7,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step387405 : Forces 13 101 14 [1,5,0,0,4,13,11,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step424131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424132⟩, step424133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387406 : Forces 13 101 14 [1,5,0,0,4,0,11,8,13,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step318374 : Forces 13 101 13 [1,5,0,0,4,0,11,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step387402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387403⟩, step387404⟩, True.intro⟩, step387405⟩, True.intro⟩, True.intro⟩, step387406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225090 : Forces 13 101 12 [1,5,0,0,4,0,11,8,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318374
  decide +kernel

theorem step225091 : Forces 13 101 12 [1,5,0,0,4,0,0,8,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step146736 : Forces 13 101 11 [1,5,0,0,4,0,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step225086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225087⟩, step225088⟩, True.intro⟩, step225089⟩, step225090⟩, True.intro⟩, step225091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85459 : Forces 13 101 10 [1,5,0,0,4,0,0,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146736
  decide +kernel

theorem step41191 : Forces 13 101 9 [1,5,0,0,4,0,0,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85459
  decide +kernel

theorem step41192 : Forces 13 101 9 [1,5,0,0,4,0,0,0,8,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step18588 : Forces 13 101 8 [1,5,0,0,4,0,0,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41187⟩, step41188⟩, True.intro⟩, step41189⟩, step41190⟩, step41191⟩, step41192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
