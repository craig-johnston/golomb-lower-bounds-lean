import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6886 : Forces 14 118 9 [1,3,0,0,5,0,7,0,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c990628f34518828c2),(2,p 0x366b166d554941c88e628d24418820c2),(2,p 0x366b165534c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6887 : Forces 14 118 9 [1,3,8,0,5,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(179,p 0x1b358b36dae520e4c831468a41852082902),(714,p 0x1b358b36baa4a0e44831468a41852082902),(357,p 0x1b358b2eaa6420e3c73142908),(536,p 0x1b358b2eaa6420e3c63142908),(178,p 0x1b358b2e9a6420e3c63142108)] ?_
  decide +kernel

theorem step6888 : Forces 14 118 9 [1,3,0,8,5,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 10001 [(112,p 0x1b358b36dae520e4c8314418834518828c2),(675,p 0x1b358b36dae520e4c8314398834518828c2),(112,p 0x1b358b36baa4a0e4c8314398834518828c2),(112,p 0x1b358b36aa64a0e44831439882c518828c2),(450,p 0xc6304210)] ?_
  decide +kernel

theorem step6889 : Forces 14 118 9 [1,3,0,0,5,8,7,0,0,0,6,0,2] [] Required := by
  refine priced 9998 [(455,p 0x1b358b36dae520e250612829134618830c2),(64,p 0x1b358b36dae520e250610828f34518828c2),(65,p 0x1b358b36ba64a0e210610828d24318818c2),(130,p 0xd9ac59b553210710830d24318818c2),(65,p 0xd9ac59b553210710830d1c318818c2),(779,p 0x6cd62cbaa990838b1c318818c2),(195,p 0x6cd62cbaa890838b1c318818c2),(195,p 0xd6304a52)] ?_
  decide +kernel

theorem step14371 : Forces 14 118 10 [1,3,0,0,5,0,7,8,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14372 : Forces 14 118 10 [1,3,9,0,5,0,7,8,0,0,6,0,2] [] Required := by
  refine priced 10003 [(606,p 0xd9ac59b5cb4a0524e4c831468a41852082902),(455,p 0xd9ac59b5ca4a04a4e44831468a41852082902),(454,p 0x6cd62cba64a503c63142108),(76,p 0x366b1655325281e318a),(379,p 0xd9ac5954c94a0318c)] ?_
  decide +kernel

theorem step14373 : Forces 14 118 10 [1,3,0,9,5,0,7,8,0,0,6,0,2] [] Required := by
  refine priced 10001 [(112,p 0xd9ac59b6cb4a0524e4c9314418834518828c2),(675,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(112,p 0xd9ac59b5ca4a04a4e4c8314398834518828c2),(112,p 0xd9ac59b5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step14374 : Forces 14 118 10 [1,3,0,0,5,9,7,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cdb65a50252712930f2c518828c2),(85,p 0x6cd62cdae5a50252712930d2c418820c2),(169,p 0x6cd62cdae5250252712930d24418820c2),(170,p 0x366b166d7252812938d24418820c2),(169,p 0x1b358b2e992940b24318818c2),(424,p 0x1b358b2e992940b1c318818c2),(85,p 0xd9ac59325281218c6)] ?_
  decide +kernel

theorem step14375 : Forces 14 118 10 [1,3,0,0,5,0,7,8,9,0,6,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14376 : Forces 14 118 10 [1,3,0,0,5,0,7,8,0,9,6,0,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step14377 : Forces 14 118 10 [1,3,0,0,5,0,7,8,0,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step6890 : Forces 14 118 9 [1,3,0,0,5,0,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14372⟩, step14373⟩, True.intro⟩, step14374⟩, True.intro⟩, True.intro⟩, step14375⟩, step14376⟩, True.intro⟩, step14377⟩, True.intro⟩
  decide +kernel

theorem step14378 : Forces 14 118 10 [1,3,0,0,5,0,7,0,8,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27404 : Forces 14 118 11 [1,3,9,0,5,0,7,0,8,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27405 : Forces 14 118 11 [1,3,9,10,5,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27406 : Forces 14 118 11 [1,3,9,0,5,10,7,0,8,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x6cd62cd9aa497290712830841478c41852082902),(1,p 0x6cd62cb94a4932107162106),(1,p 0x6cd62c5a944c841c2908)] ?_
  decide +kernel

theorem step27407 : Forces 14 118 11 [1,3,9,0,5,0,7,10,8,0,6,0,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd62cd9aa48b520528e4c931478c41852082902),(1364,p 0x6b18)] ?_
  decide +kernel

theorem step27408 : Forces 14 118 11 [1,3,9,0,5,0,7,0,8,10,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27409 : Forces 14 118 11 [1,3,9,0,5,0,7,0,8,0,6,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step14379 : Forces 14 118 10 [1,3,9,0,5,0,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step27404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27405⟩, True.intro⟩, step27406⟩, True.intro⟩, step27407⟩, True.intro⟩, step27408⟩, True.intro⟩, step27409⟩, True.intro⟩
  decide +kernel

theorem step14380 : Forces 14 118 10 [1,3,0,9,5,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step14381 : Forces 14 118 10 [1,3,0,0,5,9,7,0,8,0,6,0,2] [] Required := by
  refine priced 9998 [(135,p 0xd9ac59b3549365a0e29061482933c718838c2),(203,p 0xd9ac59b35492e520e250612828f3c618830c2),(270,p 0xd9ac59b35492e520e250610828f34518828c2),(878,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step14382 : Forces 14 118 10 [1,3,0,0,5,0,7,9,8,0,6,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14383 : Forces 14 118 10 [1,3,0,0,5,0,7,0,8,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27410 : Forces 14 118 11 [1,3,0,0,5,0,7,0,8,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89168 : Forces 14 118 13 [1,3,10,0,5,0,7,0,8,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89169 : Forces 14 118 13 [1,3,10,12,5,0,7,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step89170 : Forces 14 118 13 [1,3,10,0,5,12,7,0,8,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step89171 : Forces 14 118 13 [1,3,10,0,5,0,7,12,8,0,6,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step89172 : Forces 14 118 13 [1,3,10,0,5,0,7,0,8,12,6,9,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831468a41852082902),(278,p 0x2a4a0e44731468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step50588 : Forces 14 118 12 [1,3,10,0,5,0,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step89168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89169⟩, True.intro⟩, step89170⟩, True.intro⟩, step89171⟩, True.intro⟩, step89172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27411 : Forces 14 118 11 [1,3,10,0,5,0,7,0,8,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step50588
  decide +kernel

theorem step27412 : Forces 14 118 11 [1,3,0,10,5,0,7,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27413 : Forces 14 118 11 [1,3,0,0,5,10,7,0,8,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step27414 : Forces 14 118 11 [1,3,0,0,5,0,7,10,8,0,6,9,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step27415 : Forces 14 118 11 [1,3,0,0,5,0,7,0,8,10,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14384 : Forces 14 118 10 [1,3,0,0,5,0,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step27410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27411⟩, step27412⟩, True.intro⟩, step27413⟩, True.intro⟩, step27414⟩, True.intro⟩, step27415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6891 : Forces 14 118 9 [1,3,0,0,5,0,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step14378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14379⟩, step14380⟩, True.intro⟩, step14381⟩, True.intro⟩, step14382⟩, True.intro⟩, step14383⟩, True.intro⟩, step14384⟩, True.intro⟩
  decide +kernel

theorem step6892 : Forces 14 118 9 [1,3,0,0,5,0,7,0,0,8,6,0,2] [] Required := by
  refine priced 10002 [(204,p 0x1b358b1ac51b5ca41c990628f34518828c2),(510,p 0x1b358b1ac51b5ca41c890628f2c518828c2),(306,p 0x1b358b1ac51754941c890628b2c418820c2),(409,p 0x1b358b1ac51544841c88e628b1c318818c2)] ?_
  decide +kernel

theorem step14385 : Forces 14 118 10 [1,3,0,0,5,0,7,0,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14386 : Forces 14 118 10 [1,3,9,0,5,0,7,0,0,0,6,8,2] [] Required := by
  refine priced 10000 [(233,p 0x36caa4a0e44731458a41852082902),(697,p 0x36ba64a0e44731458a41852082902),(1396,p 0x2e9a2420e3c63142108),(1162,p 0xaa689083863182108)] ?_
  decide +kernel

theorem step14387 : Forces 14 118 10 [1,3,0,9,5,0,7,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step14388 : Forces 14 118 10 [1,3,0,0,5,9,7,0,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step14389 : Forces 14 118 10 [1,3,0,0,5,0,7,9,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step50589 : Forces 14 118 12 [1,3,0,0,5,0,7,0,9,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50590 : Forces 14 118 12 [1,3,11,0,5,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step50591 : Forces 14 118 12 [1,3,0,11,5,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step50592 : Forces 14 118 12 [1,3,0,0,5,11,7,0,9,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step89173 : Forces 14 118 13 [1,3,0,0,5,0,7,11,9,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89174 : Forces 14 118 13 [1,3,12,0,5,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step134014 : Forces 14 118 14 [1,3,0,12,5,0,7,11,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134015 : Forces 14 118 14 [1,3,13,12,5,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step134016 : Forces 14 118 14 [1,3,0,12,5,13,7,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step134017 : Forces 14 118 14 [1,3,0,12,5,0,7,11,9,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step89175 : Forces 14 118 13 [1,3,0,12,5,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step134014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134015⟩, True.intro⟩, True.intro⟩, step134016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89176 : Forces 14 118 13 [1,3,0,0,5,12,7,11,9,0,6,8,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step89177 : Forces 14 118 13 [1,3,0,0,5,0,7,11,9,12,6,8,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step50593 : Forces 14 118 12 [1,3,0,0,5,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step89173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89174⟩, step89175⟩, True.intro⟩, step89176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50594 : Forces 14 118 12 [1,3,0,0,5,0,7,0,9,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27416 : Forces 14 118 11 [1,3,0,0,5,0,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step50589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50590⟩, step50591⟩, True.intro⟩, step50592⟩, True.intro⟩, step50593⟩, True.intro⟩, step50594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14390 : Forces 14 118 10 [1,3,0,0,5,0,7,0,9,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step27416
  decide +kernel

theorem step14391 : Forces 14 118 10 [1,3,0,0,5,0,7,0,0,9,6,8,2] [] Required := by
  refine priced 10001 [(571,p 0x1b5ca41c990628f34518828c2),(72,p 0x1b5ca41c890628d2c518828c2),(214,p 0x1754941c890628d2c518828c2),(572,p 0x154c841c78e628b1c318818c2),(428,p 0x4210)] ?_
  decide +kernel

theorem step6893 : Forces 14 118 9 [1,3,0,0,5,0,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step14385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14386⟩, step14387⟩, True.intro⟩, step14388⟩, True.intro⟩, step14389⟩, step14390⟩, step14391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3061 : Forces 14 118 8 [1,3,0,0,5,0,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step6886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6887⟩, step6888⟩, True.intro⟩, step6889⟩, True.intro⟩, step6890⟩, step6891⟩, step6892⟩, True.intro⟩, step6893⟩, True.intro⟩
  decide +kernel

theorem step6894 : Forces 14 118 9 [1,3,0,0,5,0,0,7,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a990628f34518828c2),(2,p 0x366b166d529282688e628d24418820c2),(2,p 0x366b1655325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6895 : Forces 14 118 9 [1,3,8,0,5,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36d9a94174c931478c41862083102),(160,p 0x1b358b36d9694154c831468a41852082902),(663,p 0x1b358b36b94941344831468a41852082902),(281,p 0x1b358b2ea9294113c63142108),(141,p 0x1b358b2a99294113c63142108),(80,p 0x1b358b2a99294113463142108),(281,p 0xd9ac5954c94a089a318a)] ?_
  decide +kernel

theorem step6896 : Forces 14 118 9 [1,3,0,8,5,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 9999 [(690,p 0x1b358b36d9694154c8314398834518828c2),(344,p 0x1b358b36b94941344831439882c518828c2),(345,p 0x6b1825291e318c)] ?_
  decide +kernel

theorem step6897 : Forces 14 118 9 [1,3,0,0,5,8,0,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(476,p 0x1b358b36d9a941524e612729134618830c2),(159,p 0x1b358b36c96941320e610728d2c518828c2),(159,p 0x1b358b36a92941120e60e728b1c318818c2),(793,p 0xd9ac5974c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step14392 : Forces 14 118 10 [1,3,0,0,5,0,8,7,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14393 : Forces 14 118 10 [1,3,9,0,5,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 10003 [(606,p 0xd9ac59b5cb4a0524e4c831468a41852082902),(455,p 0xd9ac59b5ca4a04a4e44831468a41852082902),(454,p 0x6cd62cba64a503c63142108),(76,p 0x366b1655325281e318a),(379,p 0xd9ac5954c94a0318c)] ?_
  decide +kernel

theorem step14394 : Forces 14 118 10 [1,3,0,9,5,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 10001 [(112,p 0xd9ac59b6cb4a0524e4c9314418834518828c2),(675,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(112,p 0xd9ac59b5ca4a04a4e4c8314398834518828c2),(112,p 0xd9ac59b5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step14395 : Forces 14 118 10 [1,3,0,0,5,9,8,7,0,0,6,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step14396 : Forces 14 118 10 [1,3,0,0,5,0,8,7,9,0,6,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14397 : Forces 14 118 10 [1,3,0,0,5,0,8,7,0,9,6,0,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step14398 : Forces 14 118 10 [1,3,0,0,5,0,8,7,0,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step6898 : Forces 14 118 9 [1,3,0,0,5,0,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14393⟩, step14394⟩, True.intro⟩, step14395⟩, True.intro⟩, True.intro⟩, step14396⟩, step14397⟩, True.intro⟩, step14398⟩, True.intro⟩
  decide +kernel

theorem step6899 : Forces 14 118 9 [1,3,0,0,5,0,0,7,8,0,6,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6900 : Forces 14 118 9 [1,3,0,0,5,0,0,7,0,8,6,0,2] [] Required := by
  refine priced 10001 [(150,p 0x1b358b1ac51b35282ea92629134618830c2),(226,p 0x1b358b1ac51b2d282a890628d2c518828c2),(677,p 0x1b358b1ac517292826890628d2c418820c2),(75,p 0x1b358b1ac517292822890628d2c418820c2),(301,p 0x1b358b1ac51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step14399 : Forces 14 118 10 [1,3,0,0,5,0,0,7,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step14400 : Forces 14 118 10 [1,3,9,0,5,0,0,7,0,0,6,8,2] [] Required := by
  refine priced 10 [(1,p 0x36c96941344831468a41852082902),(1,p 0x2a99294113c63142108)] ?_
  decide +kernel

theorem step14401 : Forces 14 118 10 [1,3,0,9,5,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step14402 : Forces 14 118 10 [1,3,0,0,5,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step14403 : Forces 14 118 10 [1,3,0,0,5,0,9,7,0,0,6,8,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step14404 : Forces 14 118 10 [1,3,0,0,5,0,0,7,9,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step14405 : Forces 14 118 10 [1,3,0,0,5,0,0,7,0,9,6,8,2] [] Required := by
  refine priced 10001 [(256,p 0x1b2d282a890628f2c518828c2),(257,p 0x1b2d2826890628f2c518828c2),(256,p 0x192d2826890628f2c518828c2),(257,p 0x1525282288e628d1c318818c2),(769,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step6901 : Forces 14 118 9 [1,3,0,0,5,0,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step14399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14400⟩, step14401⟩, True.intro⟩, step14402⟩, step14403⟩, True.intro⟩, step14404⟩, step14405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3062 : Forces 14 118 8 [1,3,0,0,5,0,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step6894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6895⟩, step6896⟩, True.intro⟩, step6897⟩, step6898⟩, True.intro⟩, step6899⟩, step6900⟩, True.intro⟩, step6901⟩, True.intro⟩
  decide +kernel

theorem step6902 : Forces 14 118 9 [1,3,0,0,5,0,0,0,7,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa990628f34518828c2),(2,p 0x366b166ca524aa688e628d24418820c2),(2,p 0xd9ac58a5289a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6903 : Forces 14 118 9 [1,3,8,0,5,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 10001 [(227,p 0x1b358b366a925d54c931478c41862083102),(455,p 0x1b358b366a925d34c831468a41852082902),(227,p 0x1b358b365a9255344731468a41852082902),(455,p 0x1b358b2e52924d13c63142908),(681,p 0xd63089e318c)] ?_
  decide +kernel

theorem step6904 : Forces 14 118 9 [1,3,0,8,5,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 5001 [(435,p 0x1b358b366a925d54c8314398834518828c2),(72,p 0x1b358b2e52924d344731439882c518828c2),(145,p 0xd63099e318c)] ?_
  decide +kernel

theorem step6905 : Forces 14 118 9 [1,3,0,0,5,8,0,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(308,p 0x1b358b366a9265524e612728f34618830c2),(154,p 0x1b358b366a925d524e612728f34618830c2),(307,p 0x1b358b366a925d524e612728f34518828c2),(154,p 0x1b358b2e5a924d11ce60e728b1c318818c2),(154,p 0x1b358b2e52924d11ce60e72891c318818c2),(154,p 0x366b16294a2678e73091c318818c2)] ?_
  decide +kernel

theorem step14406 : Forces 14 118 10 [1,3,0,0,5,0,8,0,7,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27417 : Forces 14 118 11 [1,3,9,0,5,0,8,0,7,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27418 : Forces 14 118 11 [1,3,9,10,5,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27419 : Forces 14 118 11 [1,3,9,0,5,10,8,0,7,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x6cd62cd9aa497290712830841478c41852082902),(1,p 0x6cd62cb94a4932107162106),(1,p 0x6cd62c5a944c841c2908)] ?_
  decide +kernel

theorem step27420 : Forces 14 118 11 [1,3,9,0,5,0,8,10,7,0,6,0,2] [] Required := by
  refine priced 10000 [(909,p 0x6cd62cd9aa48b520528e4c931478c41852082902),(1364,p 0x6b18)] ?_
  decide +kernel

theorem step27421 : Forces 14 118 11 [1,3,9,0,5,0,8,0,7,10,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27422 : Forces 14 118 11 [1,3,9,0,5,0,8,0,7,0,6,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step14407 : Forces 14 118 10 [1,3,9,0,5,0,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step27417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27418⟩, True.intro⟩, step27419⟩, True.intro⟩, step27420⟩, True.intro⟩, step27421⟩, True.intro⟩, step27422⟩, True.intro⟩
  decide +kernel

theorem step14408 : Forces 14 118 10 [1,3,0,9,5,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step14409 : Forces 14 118 10 [1,3,0,0,5,9,8,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(135,p 0xd9ac59b3549365a0e29061482933c718838c2),(203,p 0xd9ac59b35492e520e250612828f3c618830c2),(270,p 0xd9ac59b35492e520e250610828f34518828c2),(878,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step14410 : Forces 14 118 10 [1,3,0,0,5,0,8,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14411 : Forces 14 118 10 [1,3,0,0,5,0,8,0,7,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27423 : Forces 14 118 11 [1,3,0,0,5,0,8,0,7,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89178 : Forces 14 118 13 [1,3,10,0,5,0,8,0,7,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step89179 : Forces 14 118 13 [1,3,10,12,5,0,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step89180 : Forces 14 118 13 [1,3,10,0,5,12,8,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step89181 : Forces 14 118 13 [1,3,10,0,5,0,8,12,7,0,6,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step89182 : Forces 14 118 13 [1,3,10,0,5,0,8,0,7,12,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step50595 : Forces 14 118 12 [1,3,10,0,5,0,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step89178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89179⟩, True.intro⟩, step89180⟩, True.intro⟩, step89181⟩, True.intro⟩, step89182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27424 : Forces 14 118 11 [1,3,10,0,5,0,8,0,7,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step50595
  decide +kernel

theorem step27425 : Forces 14 118 11 [1,3,0,10,5,0,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27426 : Forces 14 118 11 [1,3,0,0,5,10,8,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step27427 : Forces 14 118 11 [1,3,0,0,5,0,8,10,7,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step27428 : Forces 14 118 11 [1,3,0,0,5,0,8,0,7,10,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step14412 : Forces 14 118 10 [1,3,0,0,5,0,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step27423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27424⟩, step27425⟩, True.intro⟩, step27426⟩, True.intro⟩, step27427⟩, True.intro⟩, step27428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6906 : Forces 14 118 9 [1,3,0,0,5,0,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step14406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14407⟩, step14408⟩, True.intro⟩, step14409⟩, True.intro⟩, step14410⟩, True.intro⟩, step14411⟩, True.intro⟩, step14412⟩, True.intro⟩
  decide +kernel

theorem step6907 : Forces 14 118 9 [1,3,0,0,5,0,0,8,7,0,6,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6908 : Forces 14 118 9 [1,3,0,0,5,0,0,0,7,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa990628f34518828c2),(2,p 0xd9ac58d628aa688e628d24418820c2),(2,p 0x6cd62c9a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14413 : Forces 14 118 10 [1,3,0,0,5,0,0,0,7,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step14414 : Forces 14 118 10 [1,3,9,0,5,0,0,0,7,0,6,8,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(1250,p 0x52944cf3463142908),(1250,p 0x294a2279a318a),(1250,p 0x2239ce)] ?_
  decide +kernel

theorem step14415 : Forces 14 118 10 [1,3,0,9,5,0,0,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step14416 : Forces 14 118 10 [1,3,0,0,5,9,0,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step50596 : Forces 14 118 12 [1,3,0,0,5,0,9,0,7,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50597 : Forces 14 118 12 [1,3,11,0,5,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step50598 : Forces 14 118 12 [1,3,0,11,5,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step50599 : Forces 14 118 12 [1,3,0,0,5,11,9,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step89183 : Forces 14 118 13 [1,3,0,0,5,0,9,11,7,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89184 : Forces 14 118 13 [1,3,12,0,5,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step134018 : Forces 14 118 14 [1,3,0,12,5,0,9,11,7,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step134019 : Forces 14 118 14 [1,3,13,12,5,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step134020 : Forces 14 118 14 [1,3,0,12,5,13,9,11,7,0,6,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step134021 : Forces 14 118 14 [1,3,0,12,5,0,9,11,7,13,6,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step89185 : Forces 14 118 13 [1,3,0,12,5,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step134018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134019⟩, True.intro⟩, True.intro⟩, step134020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89186 : Forces 14 118 13 [1,3,0,0,5,12,9,11,7,0,6,8,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step89187 : Forces 14 118 13 [1,3,0,0,5,0,9,11,7,12,6,8,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50600 : Forces 14 118 12 [1,3,0,0,5,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step89183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89184⟩, step89185⟩, True.intro⟩, step89186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50601 : Forces 14 118 12 [1,3,0,0,5,0,9,0,7,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27429 : Forces 14 118 11 [1,3,0,0,5,0,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step50596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50597⟩, step50598⟩, True.intro⟩, step50599⟩, True.intro⟩, step50600⟩, True.intro⟩, step50601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14417 : Forces 14 118 10 [1,3,0,0,5,0,9,0,7,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step27429
  decide +kernel

theorem step14418 : Forces 14 118 10 [1,3,0,0,5,0,0,9,7,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step14419 : Forces 14 118 10 [1,3,0,0,5,0,0,0,7,9,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step6909 : Forces 14 118 9 [1,3,0,0,5,0,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step14413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14414⟩, step14415⟩, True.intro⟩, step14416⟩, step14417⟩, step14418⟩, True.intro⟩, step14419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3063 : Forces 14 118 8 [1,3,0,0,5,0,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step6902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6903⟩, step6904⟩, True.intro⟩, step6905⟩, step6906⟩, step6907⟩, True.intro⟩, step6908⟩, True.intro⟩, step6909⟩, True.intro⟩
  decide +kernel

theorem step3064 : Forces 14 118 8 [1,3,0,0,5,0,0,0,0,7,6,0,2] [] Required := by
  refine priced 10002 [(420,p 0x366b16358a36baa990628f34518828c2),(279,p 0x366b16358a36baa890628f2c518828c2),(70,p 0x366b16358a2eba2890628d2c518828c2),(140,p 0x366b16358a2eaa2890628d2c418820c2),(490,p 0x366b16358a2a9a278e628b1c318818c2),(70,p 0x1b318b2279a318a1c318818c2)] ?_
  decide +kernel

end Pure14L118
