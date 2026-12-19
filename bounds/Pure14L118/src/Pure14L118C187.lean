import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6766 : Forces 14 118 9 [1,3,0,0,5,0,6,0,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c990628f34518828c2),(2,p 0x366b166d554941c88e628d24418820c2),(2,p 0x366b165534c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14188 : Forces 14 118 10 [1,3,8,0,5,0,6,0,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36dae520e4c831478c41852082902),(2,p 0x1b358b36aaa4a0e44731468841842082102),(2,p 0x1b358b2a9a6420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14189 : Forces 14 118 10 [1,3,8,9,5,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c99062873103186),(2,p 0x1b358b36aaa4a0e4473143188),(2,p 0xd9ac5954d321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14190 : Forces 14 118 10 [1,3,8,0,5,9,6,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(769,p 0xd9ac59b6d7290712830841478c41852082902),(385,p 0x366b165d34c841c2908),(192,p 0x366b165d344841c2908),(385,p 0x366b1655344841c2108)] ?_
  decide +kernel

theorem step14191 : Forces 14 118 10 [1,3,8,0,5,0,6,9,0,0,7,0,2] [] Required := by
  refine priced 10003 [(51,p 0xd9ac59b6cb4a05a4e4c931488e41872083902),(277,p 0xd9ac59b6cb4a05a4e4c931468a41852082902),(738,p 0xd9ac59b5ca4a04a4e44831458a41852082902),(164,p 0x6cd62cba64a503c63142108),(409,p 0x6cd62caa64a503c63142108),(164,p 0x1b358b2a4a523c63142108)] ?_
  decide +kernel

theorem step27193 : Forces 14 118 11 [1,3,8,0,5,0,6,0,9,0,7,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27194 : Forces 14 118 11 [1,3,8,10,5,0,6,0,9,0,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27195 : Forces 14 118 11 [1,3,8,0,5,10,6,0,9,0,7,0,2] [] Required := by
  refine priced 10004 [(870,p 0x6cd62cd9aa497290712830841478c41852082902),(434,p 0x6cd62c52944c841c2108),(653,p 0x6b18)] ?_
  decide +kernel

theorem step27196 : Forces 14 118 11 [1,3,8,0,5,0,6,10,9,0,7,0,2] [] Required := by
  refine priced 10003 [(256,p 0x6cd62cd9aa48b5205a8e4c931478a41852082902),(513,p 0x6cd62cd96a48b520528e4c931478a41852082902),(257,p 0x6cd62cd96a48b520528e4c931468a41852082902),(1666,p 0x6b18)] ?_
  decide +kernel

theorem step27197 : Forces 14 118 11 [1,3,8,0,5,0,6,0,9,10,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27198 : Forces 14 118 11 [1,3,8,0,5,0,6,0,9,0,7,10,2] [] Required := by
  refine collision 0 3 11 13 12 ?_
  decide +kernel

theorem step14192 : Forces 14 118 10 [1,3,8,0,5,0,6,0,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step27193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27194⟩, True.intro⟩, step27195⟩, True.intro⟩, step27196⟩, True.intro⟩, step27197⟩, True.intro⟩, step27198⟩, True.intro⟩
  decide +kernel

theorem step14193 : Forces 14 118 10 [1,3,8,0,5,0,6,0,0,9,7,0,2] [] Required := by
  refine priced 9998 [(183,p 0xd9ac58d628dae520e4c831478c41852082902),(367,p 0xd9ac58d628dae520e44831468a41852082902),(505,p 0xd9ac58d628baa4a0e44831458a41852082902),(642,p 0x6cd62caa2420e3c73142108)] ?_
  decide +kernel

theorem step14194 : Forces 14 118 10 [1,3,8,0,5,0,6,0,0,0,7,9,2] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step6767 : Forces 14 118 9 [1,3,8,0,5,0,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step14188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14189⟩, True.intro⟩, step14190⟩, True.intro⟩, step14191⟩, step14192⟩, step14193⟩, True.intro⟩, step14194⟩, True.intro⟩
  decide +kernel

theorem step6768 : Forces 14 118 9 [1,3,0,8,5,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 10001 [(112,p 0x1b358b36dae520e4c8314418834518828c2),(675,p 0x1b358b36dae520e4c8314398834518828c2),(112,p 0x1b358b36baa4a0e4c8314398834518828c2),(112,p 0x1b358b36aa64a0e44831439882c518828c2),(450,p 0xc6304210)] ?_
  decide +kernel

theorem step6769 : Forces 14 118 9 [1,3,0,0,5,8,6,0,0,0,7,0,2] [] Required := by
  refine priced 9998 [(455,p 0x1b358b36dae520e250612829134618830c2),(64,p 0x1b358b36dae520e250610828f34518828c2),(65,p 0x1b358b36ba64a0e210610828d24318818c2),(130,p 0xd9ac59b553210710830d24318818c2),(65,p 0xd9ac59b553210710830d1c318818c2),(779,p 0x6cd62cbaa990838b1c318818c2),(195,p 0x6cd62cbaa890838b1c318818c2),(195,p 0xd6304a52)] ?_
  decide +kernel

theorem step14195 : Forces 14 118 10 [1,3,0,0,5,0,6,8,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14196 : Forces 14 118 10 [1,3,9,0,5,0,6,8,0,0,7,0,2] [] Required := by
  refine priced 10003 [(51,p 0xd9ac59b6cb4a05a4e4c931488e41872083902),(277,p 0xd9ac59b6cb4a05a4e4c931468a41852082902),(738,p 0xd9ac59b5ca4a04a4e44831458a41852082902),(164,p 0x6cd62cba64a503c63142108),(409,p 0x6cd62caa64a503c63142108),(164,p 0x1b358b2a4a523c63142108)] ?_
  decide +kernel

theorem step14197 : Forces 14 118 10 [1,3,0,9,5,0,6,8,0,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step14198 : Forces 14 118 10 [1,3,0,0,5,9,6,8,0,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step14199 : Forces 14 118 10 [1,3,0,0,5,0,6,8,9,0,7,0,2] [] Required := by
  refine priced 10003 [(247,p 0xd9ac59b354916a40b51c992628f2c518828c2),(494,p 0xd9ac59b2d4916a40a51c992628f2c518828c2),(247,p 0xd9ac59b2d4916a40a51c992628d2c518828c2),(370,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14200 : Forces 14 118 10 [1,3,0,0,5,0,6,8,0,9,7,0,2] [] Required := by
  refine priced 9998 [(233,p 0xd9ac58d628d96940b49c990628f34518828c2),(232,p 0xd9ac58d628d96940a49c990628f2c518828c2),(465,p 0xd9ac58d628b94940949c890628d2c518828c2),(465,p 0xd9ac58d628a92940949c88e628b1c318818c2)] ?_
  decide +kernel

theorem step27199 : Forces 14 118 11 [1,3,0,0,5,0,6,8,0,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step27200 : Forces 14 118 11 [1,3,10,0,5,0,6,8,0,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step27201 : Forces 14 118 11 [1,3,0,10,5,0,6,8,0,0,7,9,2] [] Required := by
  refine priced 10000 [(417,p 0x1b6cb4a0524e4c831441882c518828c2),(555,p 0x1b5ca4a0524e4c831439882c518828c2),(139,p 0x1b5ca4a04a4e44731431882c518828c2),(139,p 0x4a52)] ?_
  decide +kernel

theorem step27202 : Forces 14 118 11 [1,3,0,0,5,10,6,8,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step27203 : Forces 14 118 11 [1,3,0,0,5,0,6,8,10,0,7,9,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step27204 : Forces 14 118 11 [1,3,0,0,5,0,6,8,0,10,7,9,2] [] Required := by
  refine priced 10002 [(222,p 0xd96940a49c890628f2c518828c2),(445,p 0xc96940a49c890628f2c518828c2),(222,p 0xc96940a49c890628d2c518828c2),(555,p 0x5494a088e628b1c318818c2),(112,p 0x94a478c628b1c318818c2)] ?_
  decide +kernel

theorem step14201 : Forces 14 118 10 [1,3,0,0,5,0,6,8,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step27199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27200⟩, step27201⟩, True.intro⟩, step27202⟩, True.intro⟩, True.intro⟩, step27203⟩, step27204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6770 : Forces 14 118 9 [1,3,0,0,5,0,6,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step14195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14196⟩, step14197⟩, True.intro⟩, step14198⟩, True.intro⟩, True.intro⟩, step14199⟩, step14200⟩, True.intro⟩, step14201⟩, True.intro⟩
  decide +kernel

theorem step14202 : Forces 14 118 10 [1,3,0,0,5,0,6,0,8,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27205 : Forces 14 118 11 [1,3,9,0,5,0,6,0,8,0,7,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27206 : Forces 14 118 11 [1,3,9,10,5,0,6,0,8,0,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27207 : Forces 14 118 11 [1,3,9,0,5,10,6,0,8,0,7,0,2] [] Required := by
  refine priced 10004 [(870,p 0x6cd62cd9aa497290712830841478c41852082902),(434,p 0x6cd62c52944c841c2108),(653,p 0x6b18)] ?_
  decide +kernel

theorem step27208 : Forces 14 118 11 [1,3,9,0,5,0,6,10,8,0,7,0,2] [] Required := by
  refine priced 10003 [(256,p 0x6cd62cd9aa48b5205a8e4c931478a41852082902),(513,p 0x6cd62cd96a48b520528e4c931478a41852082902),(257,p 0x6cd62cd96a48b520528e4c931468a41852082902),(1666,p 0x6b18)] ?_
  decide +kernel

theorem step27209 : Forces 14 118 11 [1,3,9,0,5,0,6,0,8,10,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27210 : Forces 14 118 11 [1,3,9,0,5,0,6,0,8,0,7,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step14203 : Forces 14 118 10 [1,3,9,0,5,0,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step27205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27206⟩, True.intro⟩, step27207⟩, True.intro⟩, step27208⟩, True.intro⟩, step27209⟩, True.intro⟩, step27210⟩, True.intro⟩
  decide +kernel

theorem step14204 : Forces 14 118 10 [1,3,0,9,5,0,6,0,8,0,7,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step14205 : Forces 14 118 10 [1,3,0,0,5,9,6,0,8,0,7,0,2] [] Required := by
  refine priced 9998 [(135,p 0xd9ac59b3549365a0e29061482933c718838c2),(203,p 0xd9ac59b35492e520e250612828f3c618830c2),(270,p 0xd9ac59b35492e520e250610828f34518828c2),(878,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step14206 : Forces 14 118 10 [1,3,0,0,5,0,6,9,8,0,7,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14207 : Forces 14 118 10 [1,3,0,0,5,0,6,0,8,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step27211 : Forces 14 118 11 [1,3,0,0,5,0,6,0,8,0,7,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step88738 : Forces 14 118 13 [1,3,10,0,5,0,6,0,8,0,7,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step88739 : Forces 14 118 13 [1,3,10,12,5,0,6,0,8,0,7,9,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step88740 : Forces 14 118 13 [1,3,10,0,5,12,6,0,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step88741 : Forces 14 118 13 [1,3,10,0,5,0,6,12,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step88742 : Forces 14 118 13 [1,3,10,0,5,0,6,0,8,12,7,9,2] [] Required := by
  refine priced 10000 [(714,p 0x2e520e4c831478c41852082902),(715,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step50220 : Forces 14 118 12 [1,3,10,0,5,0,6,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step88738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step88739⟩, True.intro⟩, step88740⟩, True.intro⟩, step88741⟩, True.intro⟩, step88742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27212 : Forces 14 118 11 [1,3,10,0,5,0,6,0,8,0,7,9,2] [] Required := by
  refine advance 11 13 ?_ step50220
  decide +kernel

theorem step27213 : Forces 14 118 11 [1,3,0,10,5,0,6,0,8,0,7,9,2] [] Required := by
  refine priced 10001 [(167,p 0x1b35492e520e4c9314418834618830c2),(500,p 0x1b35492e520e4c8314398834518828c2),(166,p 0x1b35492a4a0e4c831439882c518828c2),(167,p 0x1b2d492a4a0e44731439882c518828c2),(667,p 0x4210)] ?_
  decide +kernel

theorem step27214 : Forces 14 118 11 [1,3,0,0,5,10,6,0,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step27215 : Forces 14 118 11 [1,3,0,0,5,0,6,10,8,0,7,9,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step27216 : Forces 14 118 11 [1,3,0,0,5,0,6,0,8,10,7,9,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step14208 : Forces 14 118 10 [1,3,0,0,5,0,6,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step27211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27212⟩, step27213⟩, True.intro⟩, step27214⟩, True.intro⟩, step27215⟩, True.intro⟩, step27216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6771 : Forces 14 118 9 [1,3,0,0,5,0,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step14202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14203⟩, step14204⟩, True.intro⟩, step14205⟩, True.intro⟩, step14206⟩, True.intro⟩, step14207⟩, True.intro⟩, step14208⟩, True.intro⟩
  decide +kernel

theorem step6772 : Forces 14 118 9 [1,3,0,0,5,0,6,0,0,8,7,0,2] [] Required := by
  refine priced 10002 [(204,p 0x1b358b1ac51b5ca41c990628f34518828c2),(510,p 0x1b358b1ac51b5ca41c890628f2c518828c2),(306,p 0x1b358b1ac51754941c890628b2c418820c2),(409,p 0x1b358b1ac51544841c88e628b1c318818c2)] ?_
  decide +kernel

theorem step14209 : Forces 14 118 10 [1,3,0,0,5,0,6,0,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14210 : Forces 14 118 10 [1,3,9,0,5,0,6,0,0,0,7,8,2] [] Required := by
  refine priced 10000 [(233,p 0x36caa4a0e44731458a41852082902),(697,p 0x36ba64a0e44731458a41852082902),(1396,p 0x2e9a2420e3c63142108),(1162,p 0xaa689083863182108)] ?_
  decide +kernel

theorem step14211 : Forces 14 118 10 [1,3,0,9,5,0,6,0,0,0,7,8,2] [] Required := by
  refine priced 9999 [(370,p 0x36dae520e4c831441882c518828c2),(371,p 0x36daa4a0e4c831439882c518828c2),(370,p 0x36baa4a0e44831439882c518828c2),(370,p 0x264210)] ?_
  decide +kernel

theorem step14212 : Forces 14 118 10 [1,3,0,0,5,9,6,0,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step14213 : Forces 14 118 10 [1,3,0,0,5,0,6,9,0,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step50221 : Forces 14 118 12 [1,3,0,0,5,0,6,0,9,0,7,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50222 : Forces 14 118 12 [1,3,11,0,5,0,6,0,9,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50223 : Forces 14 118 12 [1,3,0,11,5,0,6,0,9,0,7,8,2] [] Required := by
  refine priced 10000 [(741,p 0x1b35492a520e4c831439882c518828c2),(370,p 0x1b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step50224 : Forces 14 118 12 [1,3,0,0,5,11,6,0,9,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step50225 : Forces 14 118 12 [1,3,0,0,5,0,6,11,9,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step50226 : Forces 14 118 12 [1,3,0,0,5,0,6,0,9,11,7,8,2] [] Required := by
  refine priced 10000 [(294,p 0x5ca41c990628f34518828c2),(294,p 0x5ca41c990628f2c518828c2),(294,p 0x54a41c890628d2c518828c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27217 : Forces 14 118 11 [1,3,0,0,5,0,6,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step50221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50222⟩, step50223⟩, True.intro⟩, step50224⟩, True.intro⟩, step50225⟩, True.intro⟩, step50226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14214 : Forces 14 118 10 [1,3,0,0,5,0,6,0,9,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step27217
  decide +kernel

theorem step14215 : Forces 14 118 10 [1,3,0,0,5,0,6,0,0,9,7,8,2] [] Required := by
  refine priced 10001 [(571,p 0x1b5ca41c990628f34518828c2),(72,p 0x1b5ca41c890628d2c518828c2),(214,p 0x1754941c890628d2c518828c2),(572,p 0x154c841c78e628b1c318818c2),(428,p 0x4210)] ?_
  decide +kernel

theorem step6773 : Forces 14 118 9 [1,3,0,0,5,0,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step14209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14210⟩, step14211⟩, True.intro⟩, step14212⟩, True.intro⟩, step14213⟩, step14214⟩, step14215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3028 : Forces 14 118 8 [1,3,0,0,5,0,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step6766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6767⟩, step6768⟩, True.intro⟩, step6769⟩, True.intro⟩, step6770⟩, step6771⟩, step6772⟩, True.intro⟩, step6773⟩, True.intro⟩
  decide +kernel

theorem step6774 : Forces 14 118 9 [1,3,0,0,5,0,6,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6775 : Forces 14 118 9 [1,3,8,0,5,0,6,0,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xdb6baa4a0e44831468a41852082902),(2,p 0x5d54c8420318c),(1,p 0x4a52)] ?_
  decide +kernel

theorem step6776 : Forces 14 118 9 [1,3,0,8,5,0,6,0,0,0,0,7,2] [] Required := by
  refine priced 9999 [(690,p 0xdb6dae520e4c8314398834518828c2),(344,p 0xdb6baa4a0e44831439882c518828c2),(345,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step6777 : Forces 14 118 9 [1,3,0,0,5,8,6,0,0,0,0,7,2] [] Required := by
  refine priced 10001 [(89,p 0xdb6db65a0e29061482913c718838c2),(59,p 0xdb6dae520e29061282913c718838c2),(503,p 0xdb6daa520e250612828f34518828c2),(89,p 0xdb6aa6420e210610828d24318818c2),(325,p 0x6d7553210710830b1c318818c2),(473,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step27218 : Forces 14 118 11 [1,3,0,0,5,0,6,8,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step27219 : Forces 14 118 11 [1,3,10,0,5,0,6,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step27220 : Forces 14 118 11 [1,3,0,10,5,0,6,8,0,0,0,7,2] [] Required := by
  refine priced 10000 [(417,p 0x6db6cb4a0524e4c831441882c518828c2),(555,p 0x6db5ca4a0524e4c831439882c518828c2),(139,p 0x6db5ca4a04a4e44731431882c518828c2),(139,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step27221 : Forces 14 118 11 [1,3,0,0,5,10,6,8,0,0,0,7,2] [] Required := by
  refine priced 9998 [(526,p 0x6db5ca4a0524e252612928f34518828c2),(1053,p 0x1b5d5252812938d1c318818c2),(526,p 0xdae992940b1c318818c2)] ?_
  decide +kernel

theorem step50227 : Forces 14 118 12 [1,3,0,0,5,0,6,8,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step50228 : Forces 14 118 12 [1,3,11,0,5,0,6,8,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step50229 : Forces 14 118 12 [1,3,0,11,5,0,6,8,10,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x36d9aa48b520528e4c831439882c518828c2),(741,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step50230 : Forces 14 118 12 [1,3,0,0,5,11,6,8,10,0,0,7,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step50231 : Forces 14 118 12 [1,3,0,0,5,0,6,8,10,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step50232 : Forces 14 118 12 [1,3,0,0,5,0,6,8,10,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step27222 : Forces 14 118 11 [1,3,0,0,5,0,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step50227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50228⟩, step50229⟩, True.intro⟩, step50230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50231⟩, step50232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50233 : Forces 14 118 12 [1,3,0,0,5,0,6,8,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50234 : Forces 14 118 12 [1,3,11,0,5,0,6,8,0,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step50235 : Forces 14 118 12 [1,3,0,11,5,0,6,8,0,10,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step50236 : Forces 14 118 12 [1,3,0,0,5,11,6,8,0,10,0,7,2] [] Required := by
  refine priced 10001 [(833,p 0x1b356a2e5250292712930f2c518828c2),(417,p 0xd9ab515292812938b1c318818c2),(417,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step50237 : Forces 14 118 12 [1,3,0,0,5,0,6,8,11,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step88743 : Forces 14 118 13 [1,3,0,0,5,0,6,8,0,10,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step133863 : Forces 14 118 14 [1,3,12,0,5,0,6,8,0,10,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step133864 : Forces 14 118 14 [1,3,12,13,5,0,6,8,0,10,11,7,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step133865 : Forces 14 118 14 [1,3,12,0,5,13,6,8,0,10,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step133866 : Forces 14 118 14 [1,3,12,0,5,0,6,8,13,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step88744 : Forces 14 118 13 [1,3,12,0,5,0,6,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step133863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133864⟩, True.intro⟩, step133865⟩, True.intro⟩, True.intro⟩, step133866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88745 : Forces 14 118 13 [1,3,0,12,5,0,6,8,0,10,11,7,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88746 : Forces 14 118 13 [1,3,0,0,5,12,6,8,0,10,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step88747 : Forces 14 118 13 [1,3,0,0,5,0,6,8,12,10,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step50238 : Forces 14 118 12 [1,3,0,0,5,0,6,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step88743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88744⟩, step88745⟩, True.intro⟩, step88746⟩, True.intro⟩, True.intro⟩, step88747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27223 : Forces 14 118 11 [1,3,0,0,5,0,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step50233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50234⟩, step50235⟩, True.intro⟩, step50236⟩, True.intro⟩, True.intro⟩, step50237⟩, True.intro⟩, step50238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50239 : Forces 14 118 12 [1,3,0,0,5,0,6,8,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50240 : Forces 14 118 12 [1,3,11,0,5,0,6,8,0,0,10,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step50241 : Forces 14 118 12 [1,3,0,11,5,0,6,8,0,0,10,7,2] [] Required := by
  refine priced 9997 [(241,p 0x1b6cb4a0524e4c9314418834518828c2),(361,p 0x1b6cb4a0524e4c831439882c518828c2),(482,p 0x1b5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step50242 : Forces 14 118 12 [1,3,0,0,5,11,6,8,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step50243 : Forces 14 118 12 [1,3,0,0,5,0,6,8,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step88748 : Forces 14 118 13 [1,3,0,0,5,0,6,8,0,11,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step133867 : Forces 14 118 14 [1,3,12,0,5,0,6,8,0,11,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step133868 : Forces 14 118 14 [1,3,12,13,5,0,6,8,0,11,10,7,2] [] Required := by
  refine collision 2 5 9 13 30 ?_
  decide +kernel

theorem step133869 : Forces 14 118 14 [1,3,12,0,5,13,6,8,0,11,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step133870 : Forces 14 118 14 [1,3,12,0,5,0,6,8,13,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step88749 : Forces 14 118 13 [1,3,12,0,5,0,6,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step133867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133868⟩, True.intro⟩, step133869⟩, True.intro⟩, True.intro⟩, step133870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88750 : Forces 14 118 13 [1,3,0,12,5,0,6,8,0,11,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step88751 : Forces 14 118 13 [1,3,0,0,5,12,6,8,0,11,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step88752 : Forces 14 118 13 [1,3,0,0,5,0,6,8,12,11,10,7,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step50244 : Forces 14 118 12 [1,3,0,0,5,0,6,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step88748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88749⟩, step88750⟩, True.intro⟩, step88751⟩, True.intro⟩, True.intro⟩, step88752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27224 : Forces 14 118 11 [1,3,0,0,5,0,6,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step50239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50240⟩, step50241⟩, True.intro⟩, step50242⟩, True.intro⟩, True.intro⟩, step50243⟩, step50244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14216 : Forces 14 118 10 [1,3,0,0,5,0,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step27218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27219⟩, step27220⟩, True.intro⟩, step27221⟩, True.intro⟩, True.intro⟩, step27222⟩, step27223⟩, step27224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6778 : Forces 14 118 9 [1,3,0,0,5,0,6,8,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14216
  decide +kernel

end Pure14L118
