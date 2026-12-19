import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8132 : Forces 14 118 9 [1,3,0,0,6,0,7,0,0,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c990628f34518828c2),(2,p 0x366b166d554941c88e628d24418820c2),(2,p 0x366b165534c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16717 : Forces 14 118 10 [1,3,8,0,6,0,7,0,0,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36dae520e4c831478c41852082902),(2,p 0x1b358b36aaa4a0e44731468841842082102),(2,p 0x1b358b2a9a6420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16718 : Forces 14 118 10 [1,3,8,9,6,0,7,0,0,0,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c99062873103186),(2,p 0x1b358b36aaa4a0e4473143188),(2,p 0xd9ac5954d321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16719 : Forces 14 118 10 [1,3,8,0,6,9,7,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(769,p 0xd9ac59b6d7290712830841478c41852082902),(385,p 0x366b165d34c841c2908),(192,p 0x366b165d344841c2908),(385,p 0x366b1655344841c2108)] ?_
  decide +kernel

theorem step16720 : Forces 14 118 10 [1,3,8,0,6,0,7,9,0,0,5,0,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ac59b6cb4a05a4e4c931478c41852082902),(790,p 0xd9ac59b5ca4a04a4e44831458a41852082902),(526,p 0x6cd62cba64a503c63142108),(263,p 0x6cd62caa64a503c63142108)] ?_
  decide +kernel

theorem step30865 : Forces 14 118 11 [1,3,8,0,6,0,7,0,9,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30866 : Forces 14 118 11 [1,3,8,10,6,0,7,0,9,0,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30867 : Forces 14 118 11 [1,3,8,0,6,10,7,0,9,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x6cd62cd9aa497290712830941478e41862083102),(968,p 0x1b358b2e52924c841c2108),(484,p 0x6b18)] ?_
  decide +kernel

theorem step30868 : Forces 14 118 11 [1,3,8,0,6,0,7,10,9,0,5,0,2] [] Required := by
  refine priced 11 [(1,p 0x6cd62cd9aa48b520528e4c931478c41852082902),(3,p 0x6318)] ?_
  decide +kernel

theorem step30869 : Forces 14 118 11 [1,3,8,0,6,0,7,0,9,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30870 : Forces 14 118 11 [1,3,8,0,6,0,7,0,9,0,5,10,2] [] Required := by
  refine collision 0 3 11 13 12 ?_
  decide +kernel

theorem step16721 : Forces 14 118 10 [1,3,8,0,6,0,7,0,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step30865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30866⟩, True.intro⟩, step30867⟩, True.intro⟩, step30868⟩, True.intro⟩, step30869⟩, True.intro⟩, step30870⟩, True.intro⟩
  decide +kernel

theorem step16722 : Forces 14 118 10 [1,3,8,0,6,0,7,0,0,9,5,0,2] [] Required := by
  refine priced 10003 [(500,p 0xd9ac58d628dae520e4c831478c41852082902),(250,p 0xd9ac58d628dae520e44831468a41852082902),(167,p 0xd9ac58d628ba6420e44731468a41852082902),(583,p 0x6cd62c9a6420e3c63142108),(167,p 0x6cd62c9a2420e3c63142108)] ?_
  decide +kernel

theorem step16723 : Forces 14 118 10 [1,3,8,0,6,0,7,0,0,0,5,9,2] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step8133 : Forces 14 118 9 [1,3,8,0,6,0,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16718⟩, True.intro⟩, step16719⟩, True.intro⟩, step16720⟩, step16721⟩, step16722⟩, True.intro⟩, step16723⟩, True.intro⟩
  decide +kernel

theorem step8134 : Forces 14 118 9 [1,3,0,8,6,0,7,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(213,p 0x1b358b36dae520e4c9314418834518828c2),(213,p 0x1b358b36dae520e4c8314398834518828c2),(212,p 0x1b358b36dae520e4c831439882c518828c2),(426,p 0x1b358b36baa4a0e44831439882c518828c2),(213,p 0x358c264210)] ?_
  decide +kernel

theorem step8135 : Forces 14 118 9 [1,3,0,0,6,8,7,0,0,0,5,0,2] [] Required := by
  refine priced 4999 [(225,p 0x1b358b36dae520e25061282913c618830c2),(16,p 0x1b358b36daa4a0e210610828f34618830c2),(161,p 0xd9ac59b5d3250710830d1c318818c2),(16,p 0x6cd62cdaa990838b1c318818c2),(434,p 0x6cd62cbaa990838b1c318818c2),(16,p 0x6cd62cba6890838b1c318818c2)] ?_
  decide +kernel

theorem step16724 : Forces 14 118 10 [1,3,0,0,6,0,7,8,0,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16725 : Forces 14 118 10 [1,3,9,0,6,0,7,8,0,0,5,0,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ac59b6cb4a05a4e4c931478c41852082902),(790,p 0xd9ac59b5ca4a04a4e44831458a41852082902),(526,p 0x6cd62cba64a503c63142108),(263,p 0x6cd62caa64a503c63142108)] ?_
  decide +kernel

theorem step16726 : Forces 14 118 10 [1,3,0,9,6,0,7,8,0,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step16727 : Forces 14 118 10 [1,3,0,0,6,9,7,8,0,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step16728 : Forces 14 118 10 [1,3,0,0,6,0,7,8,9,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step16729 : Forces 14 118 10 [1,3,0,0,6,0,7,8,0,9,5,0,2] [] Required := by
  refine priced 9999 [(114,p 0xd9ac58d628d96940b49c990628f34518828c2),(341,p 0xd9ac58d628d96940b49c890628f2c518828c2),(113,p 0xd9ac58d628d96940a49c890628f2c518828c2),(341,p 0xd9ac58d628b94940949c890628d2c518828c2),(568,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step30871 : Forces 14 118 11 [1,3,0,0,6,0,7,8,0,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step30872 : Forces 14 118 11 [1,3,10,0,6,0,7,8,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step30873 : Forces 14 118 11 [1,3,0,10,6,0,7,8,0,0,5,9,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step30874 : Forces 14 118 11 [1,3,0,0,6,10,7,8,0,0,5,9,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step30875 : Forces 14 118 11 [1,3,0,0,6,0,7,8,10,0,5,9,2] [] Required := by
  refine priced 10003 [(667,p 0x1b354916a40a51c990628f2c518828c2),(1333,p 0xb52878c628b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step30876 : Forces 14 118 11 [1,3,0,0,6,0,7,8,0,10,5,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step16730 : Forces 14 118 10 [1,3,0,0,6,0,7,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step30871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30872⟩, step30873⟩, True.intro⟩, step30874⟩, True.intro⟩, True.intro⟩, step30875⟩, step30876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8136 : Forces 14 118 9 [1,3,0,0,6,0,7,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16725⟩, step16726⟩, True.intro⟩, step16727⟩, True.intro⟩, True.intro⟩, step16728⟩, step16729⟩, True.intro⟩, step16730⟩, True.intro⟩
  decide +kernel

theorem step16731 : Forces 14 118 10 [1,3,0,0,6,0,7,0,8,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30877 : Forces 14 118 11 [1,3,9,0,6,0,7,0,8,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30878 : Forces 14 118 11 [1,3,9,10,6,0,7,0,8,0,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30879 : Forces 14 118 11 [1,3,9,0,6,10,7,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x6cd62cd9aa497290712830941478e41862083102),(968,p 0x1b358b2e52924c841c2108),(484,p 0x6b18)] ?_
  decide +kernel

theorem step30880 : Forces 14 118 11 [1,3,9,0,6,0,7,10,8,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x6cd62cd9aa48b520528e4c931478c41852082902),(3,p 0x6cd62cb94a48f18c5162106)] ?_
  decide +kernel

theorem step30881 : Forces 14 118 11 [1,3,9,0,6,0,7,0,8,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30882 : Forces 14 118 11 [1,3,9,0,6,0,7,0,8,0,5,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step16732 : Forces 14 118 10 [1,3,9,0,6,0,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step30877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30878⟩, True.intro⟩, step30879⟩, True.intro⟩, step30880⟩, True.intro⟩, step30881⟩, True.intro⟩, step30882⟩, True.intro⟩
  decide +kernel

theorem step16733 : Forces 14 118 10 [1,3,0,9,6,0,7,0,8,0,5,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step16734 : Forces 14 118 10 [1,3,0,0,6,9,7,0,8,0,5,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16735 : Forces 14 118 10 [1,3,0,0,6,0,7,9,8,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step16736 : Forces 14 118 10 [1,3,0,0,6,0,7,0,8,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30883 : Forces 14 118 11 [1,3,0,0,6,0,7,0,8,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30884 : Forces 14 118 11 [1,3,10,0,6,0,7,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step30885 : Forces 14 118 11 [1,3,0,10,6,0,7,0,8,0,5,9,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step30886 : Forces 14 118 11 [1,3,0,0,6,10,7,0,8,0,5,9,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step98077 : Forces 14 118 13 [1,3,0,0,6,0,7,10,8,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98078 : Forces 14 118 13 [1,3,12,0,6,0,7,10,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98079 : Forces 14 118 13 [1,3,0,12,6,0,7,10,8,0,5,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step98080 : Forces 14 118 13 [1,3,0,0,6,12,7,10,8,0,5,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step98081 : Forces 14 118 13 [1,3,0,0,6,0,7,10,8,12,5,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step57126 : Forces 14 118 12 [1,3,0,0,6,0,7,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step98077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98078⟩, step98079⟩, True.intro⟩, step98080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30887 : Forces 14 118 11 [1,3,0,0,6,0,7,10,8,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57126
  decide +kernel

theorem step30888 : Forces 14 118 11 [1,3,0,0,6,0,7,0,8,10,5,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16737 : Forces 14 118 10 [1,3,0,0,6,0,7,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step30883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30884⟩, step30885⟩, True.intro⟩, step30886⟩, True.intro⟩, step30887⟩, True.intro⟩, step30888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8137 : Forces 14 118 9 [1,3,0,0,6,0,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step16731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16732⟩, step16733⟩, True.intro⟩, step16734⟩, True.intro⟩, step16735⟩, True.intro⟩, step16736⟩, True.intro⟩, step16737⟩, True.intro⟩
  decide +kernel

theorem step8138 : Forces 14 118 9 [1,3,0,0,6,0,7,0,0,8,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x1b358b1ac51b5ca41c990628f34518828c2),(510,p 0x1b358b1ac51b5ca41c890628f2c518828c2),(306,p 0x1b358b1ac51754941c890628b2c418820c2),(409,p 0x1b358b1ac51544841c88e628b1c318818c2)] ?_
  decide +kernel

theorem step16738 : Forces 14 118 10 [1,3,0,0,6,0,7,0,0,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16739 : Forces 14 118 10 [1,3,9,0,6,0,7,0,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step16740 : Forces 14 118 10 [1,3,0,9,6,0,7,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step16741 : Forces 14 118 10 [1,3,0,0,6,9,7,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step57127 : Forces 14 118 12 [1,3,0,0,6,0,7,9,0,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step57128 : Forces 14 118 12 [1,3,11,0,6,0,7,9,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98082 : Forces 14 118 13 [1,3,0,11,6,0,7,9,0,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98083 : Forces 14 118 13 [1,3,12,11,6,0,7,9,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98084 : Forces 14 118 13 [1,3,0,11,6,12,7,9,0,0,5,8,2] [] Required := by
  refine priced 4 [(1,p 0xba64a501c318818c2),(1,p 0x174c94a018c6)] ?_
  decide +kernel

theorem step164633 : Forces 14 118 15 [1,3,0,11,6,0,7,9,12,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164634 : Forces 14 118 15 [1,3,14,11,6,0,7,9,12,0,5,8,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step164635 : Forces 14 118 15 [1,3,0,11,6,14,7,9,12,0,5,8,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step164636 : Forces 14 118 15 [1,3,0,11,6,0,7,9,12,14,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step139131 : Forces 14 118 14 [1,3,0,11,6,0,7,9,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step164633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164634⟩, True.intro⟩, True.intro⟩, step164635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98085 : Forces 14 118 13 [1,3,0,11,6,0,7,9,12,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139131
  decide +kernel

theorem step98086 : Forces 14 118 13 [1,3,0,11,6,0,7,9,0,12,5,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step57129 : Forces 14 118 12 [1,3,0,11,6,0,7,9,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step98082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98083⟩, True.intro⟩, True.intro⟩, step98084⟩, True.intro⟩, True.intro⟩, step98085⟩, step98086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57130 : Forces 14 118 12 [1,3,0,0,6,11,7,9,0,0,5,8,2] [] Required := by
  refine priced 10004 [(455,p 0x1b6cb4a0524e25261292912c518828c2),(454,p 0x6d5252812938d24318818c2),(1364,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step98087 : Forces 14 118 13 [1,3,0,0,6,0,7,9,11,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98088 : Forces 14 118 13 [1,3,12,0,6,0,7,9,11,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164637 : Forces 14 118 15 [1,3,0,12,6,0,7,9,11,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164638 : Forces 14 118 15 [1,3,14,12,6,0,7,9,11,0,5,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step164639 : Forces 14 118 15 [1,3,0,12,6,14,7,9,11,0,5,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step164640 : Forces 14 118 15 [1,3,0,12,6,0,7,9,11,14,5,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step139132 : Forces 14 118 14 [1,3,0,12,6,0,7,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step164637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164638⟩, True.intro⟩, True.intro⟩, step164639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98089 : Forces 14 118 13 [1,3,0,12,6,0,7,9,11,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139132
  decide +kernel

theorem step98090 : Forces 14 118 13 [1,3,0,0,6,12,7,9,11,0,5,8,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step98091 : Forces 14 118 13 [1,3,0,0,6,0,7,9,11,12,5,8,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step57131 : Forces 14 118 12 [1,3,0,0,6,0,7,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step98087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98088⟩, step98089⟩, True.intro⟩, step98090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57132 : Forces 14 118 12 [1,3,0,0,6,0,7,9,0,11,5,8,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30889 : Forces 14 118 11 [1,3,0,0,6,0,7,9,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step57127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57128⟩, step57129⟩, True.intro⟩, step57130⟩, True.intro⟩, True.intro⟩, step57131⟩, step57132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16742 : Forces 14 118 10 [1,3,0,0,6,0,7,9,0,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30889
  decide +kernel

theorem step57133 : Forces 14 118 12 [1,3,0,0,6,0,7,0,9,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57134 : Forces 14 118 12 [1,3,11,0,6,0,7,0,9,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98092 : Forces 14 118 13 [1,3,0,11,6,0,7,0,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98093 : Forces 14 118 13 [1,3,12,11,6,0,7,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98094 : Forces 14 118 13 [1,3,0,11,6,12,7,0,9,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step164641 : Forces 14 118 15 [1,3,0,11,6,0,7,12,9,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164642 : Forces 14 118 15 [1,3,14,11,6,0,7,12,9,0,5,8,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step164643 : Forces 14 118 15 [1,3,0,11,6,14,7,12,9,0,5,8,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step164644 : Forces 14 118 15 [1,3,0,11,6,0,7,12,9,14,5,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step139133 : Forces 14 118 14 [1,3,0,11,6,0,7,12,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step164641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164642⟩, True.intro⟩, True.intro⟩, step164643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98095 : Forces 14 118 13 [1,3,0,11,6,0,7,12,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139133
  decide +kernel

theorem step98096 : Forces 14 118 13 [1,3,0,11,6,0,7,0,9,12,5,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step57135 : Forces 14 118 12 [1,3,0,11,6,0,7,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98093⟩, True.intro⟩, True.intro⟩, step98094⟩, True.intro⟩, step98095⟩, True.intro⟩, step98096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98097 : Forces 14 118 13 [1,3,0,0,6,11,7,0,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step98098 : Forces 14 118 13 [1,3,12,0,6,11,7,0,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98099 : Forces 14 118 13 [1,3,0,12,6,11,7,0,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step98100 : Forces 14 118 13 [1,3,0,0,6,11,7,12,9,0,5,8,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step98101 : Forces 14 118 13 [1,3,0,0,6,11,7,0,9,12,5,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step57136 : Forces 14 118 12 [1,3,0,0,6,11,7,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98098⟩, step98099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98100⟩, True.intro⟩, step98101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98102 : Forces 14 118 13 [1,3,0,0,6,0,7,11,9,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98103 : Forces 14 118 13 [1,3,12,0,6,0,7,11,9,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98104 : Forces 14 118 13 [1,3,0,12,6,0,7,11,9,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step98105 : Forces 14 118 13 [1,3,0,0,6,12,7,11,9,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step98106 : Forces 14 118 13 [1,3,0,0,6,0,7,11,9,12,5,8,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step57137 : Forces 14 118 12 [1,3,0,0,6,0,7,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step98102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98103⟩, step98104⟩, True.intro⟩, step98105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57138 : Forces 14 118 12 [1,3,0,0,6,0,7,0,9,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30890 : Forces 14 118 11 [1,3,0,0,6,0,7,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step57133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57134⟩, step57135⟩, True.intro⟩, step57136⟩, True.intro⟩, step57137⟩, True.intro⟩, step57138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16743 : Forces 14 118 10 [1,3,0,0,6,0,7,0,9,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30890
  decide +kernel

theorem step16744 : Forces 14 118 10 [1,3,0,0,6,0,7,0,0,9,5,8,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5ca41c890628f2c518828c2),(834,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step8139 : Forces 14 118 9 [1,3,0,0,6,0,7,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step16738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16739⟩, step16740⟩, True.intro⟩, step16741⟩, True.intro⟩, step16742⟩, step16743⟩, step16744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3421 : Forces 14 118 8 [1,3,0,0,6,0,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step8132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8133⟩, step8134⟩, True.intro⟩, step8135⟩, True.intro⟩, step8136⟩, step8137⟩, step8138⟩, True.intro⟩, step8139⟩, True.intro⟩
  decide +kernel

theorem step8140 : Forces 14 118 9 [1,3,0,0,6,0,0,7,0,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a990628f34518828c2),(2,p 0x366b166d529282688e628d24418820c2),(2,p 0x366b1655325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8141 : Forces 14 118 9 [1,3,8,0,6,0,0,7,0,0,5,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36d9a94174c931478c41862083102),(160,p 0x1b358b36d9694154c831468a41852082902),(663,p 0x1b358b36b94941344831468a41852082902),(281,p 0x1b358b2ea9294113c63142108),(141,p 0x1b358b2a99294113c63142108),(80,p 0x1b358b2a99294113463142108),(281,p 0xd9ac5954c94a089a318a)] ?_
  decide +kernel

theorem step8142 : Forces 14 118 9 [1,3,0,8,6,0,0,7,0,0,5,0,2] [] Required := by
  refine priced 9999 [(333,p 0x1b358b36d9a94174c9314418834618830c2),(667,p 0x1b358b36b96941344831439882c518828c2),(333,p 0x1ac6094a439ce)] ?_
  decide +kernel

theorem step16745 : Forces 14 118 10 [1,3,0,0,6,8,0,7,0,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16746 : Forces 14 118 10 [1,3,9,0,6,8,0,7,0,0,5,0,2] [] Required := by
  refine priced 10001 [(49,p 0xd9ac59b6cd4a0b94730939488c41862083102),(194,p 0xd9ac59b6cd4a0a92730939468c41862083102),(679,p 0xd9ac59b5cb4a0990730839468a41852082902),(437,p 0x6cd62cba64a504473982108),(437,p 0x6cd62caa64a504473982108)] ?_
  decide +kernel

theorem step16747 : Forces 14 118 10 [1,3,0,9,6,8,0,7,0,0,5,0,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ac59b6cb4a0a92730939441c834618830c2),(454,p 0xd9ac59b64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step16748 : Forces 14 118 10 [1,3,0,0,6,8,9,7,0,0,5,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cdb65a50252712930f2c518828c2),(85,p 0x6cd62cdae5a50252712930d2c418820c2),(169,p 0x6cd62cdae5250252712930d24418820c2),(170,p 0x366b166d7252812938d24418820c2),(169,p 0x1b358b2e992940b24318818c2),(424,p 0x1b358b2e992940b1c318818c2),(85,p 0xd9ac59325281218c6)] ?_
  decide +kernel

theorem step16749 : Forces 14 118 10 [1,3,0,0,6,8,0,7,9,0,5,0,2] [] Required := by
  refine priced 5002 [(230,p 0xd9ac59b35491aa41728e612729134618830c2),(115,p 0xd9ac59b354918a41324e612728f34618830c2),(172,p 0xd9ac58a52888e73091c318818c2),(115,p 0x366b16294a0e73891c318818c2)] ?_
  decide +kernel

theorem step16750 : Forces 14 118 10 [1,3,0,0,6,8,0,7,0,9,5,0,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step16751 : Forces 14 118 10 [1,3,0,0,6,8,0,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step8143 : Forces 14 118 9 [1,3,0,0,6,8,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16746⟩, step16747⟩, True.intro⟩, True.intro⟩, step16748⟩, True.intro⟩, step16749⟩, step16750⟩, True.intro⟩, step16751⟩, True.intro⟩
  decide +kernel

theorem step16752 : Forces 14 118 10 [1,3,0,0,6,0,8,7,0,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16753 : Forces 14 118 10 [1,3,9,0,6,0,8,7,0,0,5,0,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ac59b6cb4a05a4e4c931478c41852082902),(790,p 0xd9ac59b5ca4a04a4e44831458a41852082902),(526,p 0x6cd62cba64a503c63142108),(263,p 0x6cd62caa64a503c63142108)] ?_
  decide +kernel

theorem step16754 : Forces 14 118 10 [1,3,0,9,6,0,8,7,0,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step16755 : Forces 14 118 10 [1,3,0,0,6,9,8,7,0,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step16756 : Forces 14 118 10 [1,3,0,0,6,0,8,7,9,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0xd9ac59b354916a40a51c990628f2c518828c2),(834,p 0xd9ac58a52878c628b1c318818c2)] ?_
  decide +kernel

theorem step16757 : Forces 14 118 10 [1,3,0,0,6,0,8,7,0,9,5,0,2] [] Required := by
  refine priced 9999 [(114,p 0xd9ac58d628d96940b49c990628f34518828c2),(341,p 0xd9ac58d628d96940b49c890628f2c518828c2),(113,p 0xd9ac58d628d96940a49c890628f2c518828c2),(341,p 0xd9ac58d628b94940949c890628d2c518828c2),(568,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step30891 : Forces 14 118 11 [1,3,0,0,6,0,8,7,0,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step30892 : Forces 14 118 11 [1,3,10,0,6,0,8,7,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step30893 : Forces 14 118 11 [1,3,0,10,6,0,8,7,0,0,5,9,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step30894 : Forces 14 118 11 [1,3,0,0,6,10,8,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step30895 : Forces 14 118 11 [1,3,0,0,6,0,8,7,10,0,5,9,2] [] Required := by
  refine priced 10003 [(667,p 0x1b354916a40a51c990628f2c518828c2),(1333,p 0xb52878c628b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step30896 : Forces 14 118 11 [1,3,0,0,6,0,8,7,0,10,5,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step16758 : Forces 14 118 10 [1,3,0,0,6,0,8,7,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step30891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30892⟩, step30893⟩, True.intro⟩, step30894⟩, True.intro⟩, True.intro⟩, step30895⟩, step30896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8144 : Forces 14 118 9 [1,3,0,0,6,0,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16753⟩, step16754⟩, True.intro⟩, step16755⟩, True.intro⟩, True.intro⟩, step16756⟩, step16757⟩, True.intro⟩, step16758⟩, True.intro⟩
  decide +kernel

theorem step8145 : Forces 14 118 9 [1,3,0,0,6,0,0,7,8,0,5,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8146 : Forces 14 118 9 [1,3,0,0,6,0,0,7,0,8,5,0,2] [] Required := by
  refine priced 10001 [(150,p 0x1b358b1ac51b35282ea92629134618830c2),(226,p 0x1b358b1ac51b2d282a890628d2c518828c2),(677,p 0x1b358b1ac517292826890628d2c418820c2),(75,p 0x1b358b1ac517292822890628d2c418820c2),(301,p 0x1b358b1ac51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step16759 : Forces 14 118 10 [1,3,0,0,6,0,0,7,0,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step16760 : Forces 14 118 10 [1,3,9,0,6,0,0,7,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step16761 : Forces 14 118 10 [1,3,0,9,6,0,0,7,0,0,5,8,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step16762 : Forces 14 118 10 [1,3,0,0,6,9,0,7,0,0,5,8,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step57139 : Forces 14 118 12 [1,3,0,0,6,0,9,7,0,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step57140 : Forces 14 118 12 [1,3,11,0,6,0,9,7,0,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98107 : Forces 14 118 13 [1,3,0,11,6,0,9,7,0,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98108 : Forces 14 118 13 [1,3,12,11,6,0,9,7,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98109 : Forces 14 118 13 [1,3,0,11,6,12,9,7,0,0,5,8,2] [] Required := by
  refine priced 4 [(1,p 0xba64a501c318818c2),(1,p 0x174c94a018c6)] ?_
  decide +kernel

theorem step164645 : Forces 14 118 15 [1,3,0,11,6,0,9,7,12,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164646 : Forces 14 118 15 [1,3,14,11,6,0,9,7,12,0,5,8,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step186527 : Forces 14 118 19 [1,3,0,11,6,14,9,7,12,0,5,8,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186528 : Forces 14 118 19 [1,3,18,11,6,14,9,7,12,0,5,8,2] [] Required := by
  refine collision 2 4 4 7 29 ?_
  decide +kernel

theorem step186529 : Forces 14 118 19 [1,3,0,11,6,14,9,7,12,18,5,8,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step185346 : Forces 14 118 18 [1,3,0,11,6,14,9,7,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step186527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181790 : Forces 14 118 17 [1,3,0,11,6,14,9,7,12,0,5,8,2] [] Required := by
  refine advance 3 5 ?_ step185346
  decide +kernel

theorem step175322 : Forces 14 118 16 [1,3,0,11,6,14,9,7,12,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step181790
  decide +kernel

theorem step164647 : Forces 14 118 15 [1,3,0,11,6,14,9,7,12,0,5,8,2] [] Required := by
  refine advance 10 13 ?_ step175322
  decide +kernel

theorem step164648 : Forces 14 118 15 [1,3,0,11,6,0,9,7,12,14,5,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139134 : Forces 14 118 14 [1,3,0,11,6,0,9,7,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step164645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164646⟩, True.intro⟩, True.intro⟩, step164647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98110 : Forces 14 118 13 [1,3,0,11,6,0,9,7,12,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139134
  decide +kernel

theorem step98111 : Forces 14 118 13 [1,3,0,11,6,0,9,7,0,12,5,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step57141 : Forces 14 118 12 [1,3,0,11,6,0,9,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step98107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98108⟩, True.intro⟩, True.intro⟩, step98109⟩, True.intro⟩, True.intro⟩, step98110⟩, step98111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57142 : Forces 14 118 12 [1,3,0,0,6,11,9,7,0,0,5,8,2] [] Required := by
  refine priced 10004 [(455,p 0x1b6cb4a0524e25261292912c518828c2),(454,p 0x6d5252812938d24318818c2),(1364,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step98112 : Forces 14 118 13 [1,3,0,0,6,0,9,7,11,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step98113 : Forces 14 118 13 [1,3,12,0,6,0,9,7,11,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98114 : Forces 14 118 13 [1,3,0,12,6,0,9,7,11,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step98115 : Forces 14 118 13 [1,3,0,0,6,12,9,7,11,0,5,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step98116 : Forces 14 118 13 [1,3,0,0,6,0,9,7,11,12,5,8,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step57143 : Forces 14 118 12 [1,3,0,0,6,0,9,7,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step98112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98113⟩, step98114⟩, True.intro⟩, step98115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57144 : Forces 14 118 12 [1,3,0,0,6,0,9,7,0,11,5,8,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30897 : Forces 14 118 11 [1,3,0,0,6,0,9,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step57139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57140⟩, step57141⟩, True.intro⟩, step57142⟩, True.intro⟩, True.intro⟩, step57143⟩, step57144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16763 : Forces 14 118 10 [1,3,0,0,6,0,9,7,0,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step30897
  decide +kernel

theorem step16764 : Forces 14 118 10 [1,3,0,0,6,0,0,7,9,0,5,8,2] [] Required := by
  refine priced 9999 [(294,p 0x366a9235482e992629134618830c2),(294,p 0x366a9235482e992629134518828c2),(588,p 0x2d4a2268c628b1c318818c2),(589,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step16765 : Forces 14 118 10 [1,3,0,0,6,0,0,7,0,9,5,8,2] [] Required := by
  refine priced 9999 [(833,p 0x1b2d282a890628f2c518828c2),(834,p 0x29292278c628b1c318818c2)] ?_
  decide +kernel

theorem step8147 : Forces 14 118 9 [1,3,0,0,6,0,0,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step16759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16760⟩, step16761⟩, True.intro⟩, step16762⟩, step16763⟩, True.intro⟩, step16764⟩, step16765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3422 : Forces 14 118 8 [1,3,0,0,6,0,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step8140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8141⟩, step8142⟩, True.intro⟩, step8143⟩, step8144⟩, True.intro⟩, step8145⟩, step8146⟩, True.intro⟩, step8147⟩, True.intro⟩
  decide +kernel

end Pure14L118
