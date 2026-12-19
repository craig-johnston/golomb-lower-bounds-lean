import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7392 : Forces 13 101 7 [1,0,0,0,3,0,4,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step35976 : Forces 13 101 9 [1,6,0,0,3,0,4,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76319 : Forces 13 101 10 [1,6,8,0,3,0,4,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76320 : Forces 13 101 10 [1,6,8,9,3,0,4,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step76321 : Forces 13 101 10 [1,6,8,0,3,9,4,0,0,5,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d46592d0714830a41488e41872083902),(147,p 0x3262d46592d0714830a41488e41862083102),(147,p 0x3262d4659290714830a41488e41862083102),(441,p 0xc98b5154c841c3108),(442,p 0xc98b5154c841c2908),(441,p 0x3262d45484202908)] ?_
  decide +kernel

theorem step136459 : Forces 13 101 11 [1,6,8,0,3,0,4,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136460 : Forces 13 101 11 [1,6,8,10,3,0,4,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step136461 : Forces 13 101 11 [1,6,8,0,3,10,4,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step136462 : Forces 13 101 11 [1,6,8,0,3,0,4,9,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136463 : Forces 13 101 11 [1,6,8,0,3,0,4,9,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76322 : Forces 13 101 10 [1,6,8,0,3,0,4,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step136459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136460⟩, True.intro⟩, step136461⟩, True.intro⟩, True.intro⟩, step136462⟩, True.intro⟩, step136463⟩, True.intro⟩
  decide +kernel

theorem step76323 : Forces 13 101 10 [1,6,8,0,3,0,4,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step76324 : Forces 13 101 10 [1,6,8,0,3,0,4,0,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step35977 : Forces 13 101 9 [1,6,8,0,3,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step76319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76320⟩, True.intro⟩, step76321⟩, True.intro⟩, step76322⟩, step76323⟩, True.intro⟩, step76324⟩, True.intro⟩
  decide +kernel

theorem step35978 : Forces 13 101 9 [1,6,0,8,3,0,4,0,0,5,0,2] [] Required := by
  refine priced 10001 [(127,p 0x64c5a8cb2620e54a31449883c718838c2),(85,p 0x64c5a8cb2620e4c9314418834518828c2),(805,p 0x64c5a8caa520e44831439882c518828c2),(212,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step35979 : Forces 13 101 9 [1,6,0,0,3,8,4,0,0,5,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step76325 : Forces 13 101 10 [1,6,0,0,3,0,4,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136464 : Forces 13 101 11 [1,6,9,0,3,0,4,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136465 : Forces 13 101 11 [1,6,9,10,3,0,4,8,0,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step136466 : Forces 13 101 11 [1,6,9,0,3,10,4,8,0,5,0,2] [] Required := by
  refine priced 9998 [(93,p 0x19316a326250312718930c494a9041882084102),(185,p 0x19316a326250312718930c494a9041872083902),(92,p 0x19316a326250292714930a49489041872083902),(1297,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step136467 : Forces 13 101 11 [1,6,9,0,3,0,4,8,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step136468 : Forces 13 101 11 [1,6,9,0,3,0,4,8,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step76326 : Forces 13 101 10 [1,6,9,0,3,0,4,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step136464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136465⟩, True.intro⟩, step136466⟩, True.intro⟩, True.intro⟩, step136467⟩, True.intro⟩, step136468⟩, True.intro⟩
  decide +kernel

theorem step76327 : Forces 13 101 10 [1,6,0,9,3,0,4,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step76328 : Forces 13 101 10 [1,6,0,0,3,9,4,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step76329 : Forces 13 101 10 [1,6,0,0,3,0,4,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step136469 : Forces 13 101 11 [1,6,0,0,3,0,4,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136470 : Forces 13 101 11 [1,6,10,0,3,0,4,8,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step136471 : Forces 13 101 11 [1,6,0,10,3,0,4,8,0,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step136472 : Forces 13 101 11 [1,6,0,0,3,10,4,8,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step136473 : Forces 13 101 11 [1,6,0,0,3,0,4,8,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step76330 : Forces 13 101 10 [1,6,0,0,3,0,4,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step136469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136470⟩, step136471⟩, True.intro⟩, step136472⟩, True.intro⟩, True.intro⟩, step136473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35980 : Forces 13 101 9 [1,6,0,0,3,0,4,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step76325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76326⟩, step76327⟩, True.intro⟩, step76328⟩, True.intro⟩, True.intro⟩, step76329⟩, True.intro⟩, step76330⟩, True.intro⟩
  decide +kernel

theorem step76331 : Forces 13 101 10 [1,6,0,0,3,0,4,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step136474 : Forces 13 101 11 [1,6,9,0,3,0,4,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step136475 : Forces 13 101 11 [1,6,9,10,3,0,4,0,8,5,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step136476 : Forces 13 101 11 [1,6,9,0,3,10,4,0,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step136477 : Forces 13 101 11 [1,6,9,0,3,0,4,10,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step136478 : Forces 13 101 11 [1,6,9,0,3,0,4,0,8,5,10,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step76332 : Forces 13 101 10 [1,6,9,0,3,0,4,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step136474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136475⟩, True.intro⟩, step136476⟩, True.intro⟩, step136477⟩, True.intro⟩, True.intro⟩, step136478⟩, True.intro⟩
  decide +kernel

theorem step76333 : Forces 13 101 10 [1,6,0,9,3,0,4,0,8,5,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d4316932520e44831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(1111,p 0xc5ac318c)] ?_
  decide +kernel

theorem step76334 : Forces 13 101 10 [1,6,0,0,3,9,4,0,8,5,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step76335 : Forces 13 101 10 [1,6,0,0,3,0,4,9,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step76336 : Forces 13 101 10 [1,6,0,0,3,0,4,0,8,5,9,2] [] Required := by
  refine priced 10000 [(417,p 0x64a41c890628f2c518828c2),(416,p 0x54a41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step35981 : Forces 13 101 9 [1,6,0,0,3,0,4,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step76331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76332⟩, step76333⟩, True.intro⟩, step76334⟩, True.intro⟩, step76335⟩, True.intro⟩, True.intro⟩, step76336⟩, True.intro⟩
  decide +kernel

theorem step76337 : Forces 13 101 10 [1,6,0,0,3,0,4,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step76338 : Forces 13 101 10 [1,6,9,0,3,0,4,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step213240 : Forces 13 101 12 [1,6,0,9,3,0,4,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213241 : Forces 13 101 12 [1,6,11,9,3,0,4,0,0,5,8,2] [] Required := by
  refine priced 10000 [(952,p 0xcaa520e4483143188),(477,p 0x55121071e398a),(1428,p 0x4c8420318c)] ?_
  decide +kernel

theorem step213242 : Forces 13 101 12 [1,6,0,9,3,11,4,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step213243 : Forces 13 101 12 [1,6,0,9,3,0,4,11,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step419316 : Forces 13 101 15 [1,6,0,9,3,0,4,0,11,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step419317 : Forces 13 101 15 [1,6,14,9,3,0,4,0,11,5,8,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step419318 : Forces 13 101 15 [1,6,0,9,3,14,4,0,11,5,8,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step419319 : Forces 13 101 15 [1,6,0,9,3,0,4,14,11,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step378766 : Forces 13 101 14 [1,6,0,9,3,0,4,0,11,5,8,2] [] Required := by
  refine splitGap ?_ step419316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419317⟩, True.intro⟩, True.intro⟩, step419318⟩, True.intro⟩, step419319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305953 : Forces 13 101 13 [1,6,0,9,3,0,4,0,11,5,8,2] [] Required := by
  refine advance 9 11 ?_ step378766
  decide +kernel

theorem step213244 : Forces 13 101 12 [1,6,0,9,3,0,4,0,11,5,8,2] [] Required := by
  refine advance 3 5 ?_ step305953
  decide +kernel

theorem step136479 : Forces 13 101 11 [1,6,0,9,3,0,4,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step213240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213241⟩, True.intro⟩, True.intro⟩, step213242⟩, True.intro⟩, step213243⟩, step213244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76339 : Forces 13 101 10 [1,6,0,9,3,0,4,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step136479
  decide +kernel

theorem step76340 : Forces 13 101 10 [1,6,0,0,3,9,4,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step76341 : Forces 13 101 10 [1,6,0,0,3,0,4,9,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step76342 : Forces 13 101 10 [1,6,0,0,3,0,4,0,9,5,8,2] [] Required := by
  refine priced 16 [(1,p 0x64a41c890628f2c518828c2),(1,p 0x4c841c78e628b24318818c2),(1,p 0x4c841c78e628b1c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step35982 : Forces 13 101 9 [1,6,0,0,3,0,4,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step76337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76338⟩, step76339⟩, True.intro⟩, step76340⟩, True.intro⟩, step76341⟩, step76342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16092 : Forces 13 101 8 [1,6,0,0,3,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step35976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35977⟩, step35978⟩, True.intro⟩, step35979⟩, True.intro⟩, step35980⟩, step35981⟩, True.intro⟩, step35982⟩, True.intro⟩
  decide +kernel

theorem step7393 : Forces 13 101 7 [1,6,0,0,3,0,4,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step16092
  decide +kernel

theorem step16093 : Forces 13 101 8 [1,0,6,0,3,0,4,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76343 : Forces 13 101 10 [1,7,6,0,3,0,4,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step76344 : Forces 13 101 10 [1,7,6,9,3,0,4,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step76345 : Forces 13 101 10 [1,7,6,0,3,9,4,0,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step76346 : Forces 13 101 10 [1,7,6,0,3,0,4,9,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step76347 : Forces 13 101 10 [1,7,6,0,3,0,4,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step76348 : Forces 13 101 10 [1,7,6,0,3,0,4,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step35983 : Forces 13 101 9 [1,7,6,0,3,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step76343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76344⟩, True.intro⟩, step76345⟩, True.intro⟩, step76346⟩, step76347⟩, True.intro⟩, step76348⟩, True.intro⟩
  decide +kernel

theorem step16094 : Forces 13 101 8 [1,7,6,0,3,0,4,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35983
  decide +kernel

theorem step16095 : Forces 13 101 8 [1,0,6,7,3,0,4,0,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step16096 : Forces 13 101 8 [1,0,6,0,3,7,4,0,0,5,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step35984 : Forces 13 101 9 [1,0,6,0,3,0,4,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step136480 : Forces 13 101 11 [1,8,6,0,3,0,4,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136481 : Forces 13 101 11 [1,8,6,10,3,0,4,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step136482 : Forces 13 101 11 [1,8,6,0,3,10,4,7,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136483 : Forces 13 101 11 [1,8,6,0,3,0,4,7,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136484 : Forces 13 101 11 [1,8,6,0,3,0,4,7,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76349 : Forces 13 101 10 [1,8,6,0,3,0,4,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step136480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136481⟩, True.intro⟩, step136482⟩, True.intro⟩, True.intro⟩, step136483⟩, True.intro⟩, step136484⟩, True.intro⟩
  decide +kernel

theorem step35985 : Forces 13 101 9 [1,8,6,0,3,0,4,7,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step76349
  decide +kernel

theorem step35986 : Forces 13 101 9 [1,0,6,8,3,0,4,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step35987 : Forces 13 101 9 [1,0,6,0,3,8,4,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step35988 : Forces 13 101 9 [1,0,6,0,3,0,4,7,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step76350 : Forces 13 101 10 [1,0,6,0,3,0,4,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step76351 : Forces 13 101 10 [1,9,6,0,3,0,4,7,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step76352 : Forces 13 101 10 [1,0,6,9,3,0,4,7,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step76353 : Forces 13 101 10 [1,0,6,0,3,9,4,7,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step76354 : Forces 13 101 10 [1,0,6,0,3,0,4,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step35989 : Forces 13 101 9 [1,0,6,0,3,0,4,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step76350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76351⟩, True.intro⟩, step76352⟩, True.intro⟩, step76353⟩, True.intro⟩, True.intro⟩, step76354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16097 : Forces 13 101 8 [1,0,6,0,3,0,4,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step35984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35985⟩, True.intro⟩, step35986⟩, True.intro⟩, step35987⟩, True.intro⟩, True.intro⟩, step35988⟩, True.intro⟩, step35989⟩, True.intro⟩
  decide +kernel

theorem step16098 : Forces 13 101 8 [1,0,6,0,3,0,4,0,7,5,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35990 : Forces 13 101 9 [1,0,6,0,3,0,4,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step35991 : Forces 13 101 9 [1,8,6,0,3,0,4,0,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35992 : Forces 13 101 9 [1,0,6,8,3,0,4,0,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step35993 : Forces 13 101 9 [1,0,6,0,3,8,4,0,0,5,7,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step35994 : Forces 13 101 9 [1,0,6,0,3,0,4,8,0,5,7,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step35995 : Forces 13 101 9 [1,0,6,0,3,0,4,0,8,5,7,2] [] Required := by
  refine priced 10000 [(357,p 0x64c41c890628f1883162882),(714,p 0x4c841c88e628b14830e1882),(1072,p 0x44841c78c628b10830e1882),(714,p 0x4210)] ?_
  decide +kernel

theorem step16099 : Forces 13 101 8 [1,0,6,0,3,0,4,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step35990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35991⟩, True.intro⟩, step35992⟩, True.intro⟩, step35993⟩, True.intro⟩, step35994⟩, step35995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7394 : Forces 13 101 7 [1,0,6,0,3,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16094⟩, True.intro⟩, step16095⟩, True.intro⟩, step16096⟩, True.intro⟩, step16097⟩, step16098⟩, True.intro⟩, step16099⟩, True.intro⟩
  decide +kernel

theorem step7395 : Forces 13 101 7 [1,0,0,6,3,0,4,0,0,5,0,2] [] Required := by
  refine priced 10002 [(134,p 0xc98b51964b41c89062883106962882),(150,p 0xc98b51964b41c89062883105962882),(134,p 0xc98b51954a41c89062873105962882),(492,p 0xc98b51954a41c88e62873105962882),(135,p 0xc98b51954941c88e62873105962882),(462,p 0x64c5a8aa2420e3c731438a1082),(344,p 0x325ad421080a1082)] ?_
  decide +kernel

theorem step7396 : Forces 13 101 7 [1,0,0,0,3,6,4,0,0,5,0,2] [] Required := by
  refine priced 9998 [(304,p 0xc98b51964c41c520c29052279e3882),(34,p 0xc98b51954941c420c21051e58e1882),(371,p 0xc98b51954941c420c21051a58e1882),(34,p 0x3262d465321071a58e1882),(439,p 0x3262d455321071a38e1882),(169,p 0x3262d44d321071638e1882),(34,p 0x3262d44d121071638e1882),(439,p 0x3262d425291638e1882)] ?_
  decide +kernel

theorem step16100 : Forces 13 101 8 [1,0,0,0,3,0,4,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step76355 : Forces 13 101 10 [1,7,0,0,3,0,4,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213245 : Forces 13 101 12 [1,7,9,0,3,0,4,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step213246 : Forces 13 101 12 [1,7,9,11,3,0,4,6,0,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d464a4a0524e4483143988)] ?_
  decide +kernel

theorem step213247 : Forces 13 101 12 [1,7,9,0,3,11,4,6,0,5,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step213248 : Forces 13 101 12 [1,7,9,0,3,0,4,6,11,5,0,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step213249 : Forces 13 101 12 [1,7,9,0,3,0,4,6,0,5,11,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step136485 : Forces 13 101 11 [1,7,9,0,3,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step213245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213246⟩, True.intro⟩, step213247⟩, True.intro⟩, True.intro⟩, step213248⟩, True.intro⟩, step213249⟩, True.intro⟩
  decide +kernel

theorem step76356 : Forces 13 101 10 [1,7,9,0,3,0,4,6,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step136485
  decide +kernel

theorem step76357 : Forces 13 101 10 [1,7,0,9,3,0,4,6,0,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76358 : Forces 13 101 10 [1,7,0,0,3,9,4,6,0,5,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76359 : Forces 13 101 10 [1,7,0,0,3,0,4,6,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step305954 : Forces 13 101 13 [1,7,0,0,3,0,4,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step378767 : Forces 13 101 14 [1,7,12,0,3,0,4,6,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378768 : Forces 13 101 14 [1,7,12,13,3,0,4,6,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step378769 : Forces 13 101 14 [1,7,12,0,3,13,4,6,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step378770 : Forces 13 101 14 [1,7,12,0,3,0,4,6,13,5,9,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step305955 : Forces 13 101 13 [1,7,12,0,3,0,4,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step378767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378768⟩, True.intro⟩, step378769⟩, True.intro⟩, True.intro⟩, step378770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305956 : Forces 13 101 13 [1,7,0,12,3,0,4,6,0,5,9,2] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step305957 : Forces 13 101 13 [1,7,0,0,3,12,4,6,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step305958 : Forces 13 101 13 [1,7,0,0,3,0,4,6,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step213250 : Forces 13 101 12 [1,7,0,0,3,0,4,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step305954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305955⟩, step305956⟩, True.intro⟩, step305957⟩, True.intro⟩, True.intro⟩, step305958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136486 : Forces 13 101 11 [1,7,0,0,3,0,4,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step213250
  decide +kernel

theorem step76360 : Forces 13 101 10 [1,7,0,0,3,0,4,6,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step136486
  decide +kernel

theorem step35996 : Forces 13 101 9 [1,7,0,0,3,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step76355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76356⟩, step76357⟩, True.intro⟩, step76358⟩, True.intro⟩, True.intro⟩, step76359⟩, True.intro⟩, step76360⟩, True.intro⟩
  decide +kernel

theorem step16101 : Forces 13 101 8 [1,7,0,0,3,0,4,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35996
  decide +kernel

theorem step35997 : Forces 13 101 9 [1,0,7,0,3,0,4,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35998 : Forces 13 101 9 [1,8,7,0,3,0,4,6,0,5,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e44831468a41852082902),(769,p 0xc98b515292812939120c5162906),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step35999 : Forces 13 101 9 [1,0,7,8,3,0,4,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step36000 : Forces 13 101 9 [1,0,7,0,3,8,4,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36001 : Forces 13 101 9 [1,0,7,0,3,0,4,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step36002 : Forces 13 101 9 [1,0,7,0,3,0,4,6,0,5,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16102 : Forces 13 101 8 [1,0,7,0,3,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step35997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35998⟩, True.intro⟩, step35999⟩, True.intro⟩, step36000⟩, True.intro⟩, True.intro⟩, step36001⟩, True.intro⟩, step36002⟩, True.intro⟩
  decide +kernel

theorem step16103 : Forces 13 101 8 [1,0,0,7,3,0,4,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 10 ?_
  decide +kernel

theorem step16104 : Forces 13 101 8 [1,0,0,0,3,7,4,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 10 ?_
  decide +kernel

theorem step16105 : Forces 13 101 8 [1,0,0,0,3,0,4,6,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step16106 : Forces 13 101 8 [1,0,0,0,3,0,4,6,0,5,7,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step7397 : Forces 13 101 7 [1,0,0,0,3,0,4,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step16100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16101⟩, step16102⟩, step16103⟩, True.intro⟩, step16104⟩, True.intro⟩, True.intro⟩, step16105⟩, True.intro⟩, step16106⟩, True.intro⟩
  decide +kernel

theorem step7398 : Forces 13 101 7 [1,0,0,0,3,0,4,0,6,5,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step16107 : Forces 13 101 8 [1,0,0,0,3,0,4,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step16108 : Forces 13 101 8 [1,7,0,0,3,0,4,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step76361 : Forces 13 101 10 [1,0,7,0,3,0,4,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76362 : Forces 13 101 10 [1,9,7,0,3,0,4,0,0,5,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x32990838f1cc5162906),(1428,p 0x2a890838f18c5162106),(2857,p 0x4210)] ?_
  decide +kernel

theorem step76363 : Forces 13 101 10 [1,0,7,9,3,0,4,0,0,5,6,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step76364 : Forces 13 101 10 [1,0,7,0,3,9,4,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step76365 : Forces 13 101 10 [1,0,7,0,3,0,4,9,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step76366 : Forces 13 101 10 [1,0,7,0,3,0,4,0,9,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36003 : Forces 13 101 9 [1,0,7,0,3,0,4,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step76361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76362⟩, True.intro⟩, step76363⟩, True.intro⟩, step76364⟩, True.intro⟩, step76365⟩, step76366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16109 : Forces 13 101 8 [1,0,7,0,3,0,4,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step36003
  decide +kernel

theorem step16110 : Forces 13 101 8 [1,0,0,7,3,0,4,0,0,5,6,2] [] Required := by
  refine priced 10003 [(758,p 0x195ca41c89062873105962882),(303,p 0x1954941c89062873105962882),(454,p 0xaa2420e3c631438a1082),(152,p 0x26421018c60a1082),(151,p 0xa1082)] ?_
  decide +kernel

theorem step16111 : Forces 13 101 8 [1,0,0,0,3,7,4,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step16112 : Forces 13 101 8 [1,0,0,0,3,0,4,7,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step16113 : Forces 13 101 8 [1,0,0,0,3,0,4,0,7,5,6,2] [] Required := by
  refine priced 10003 [(380,p 0xc98839324c51e7962882),(126,p 0xa92838f1cc51e5962882),(633,p 0x992838f1cc51a58e1882),(507,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step7399 : Forces 13 101 7 [1,0,0,0,3,0,4,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step16107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16108⟩, step16109⟩, step16110⟩, True.intro⟩, step16111⟩, True.intro⟩, step16112⟩, step16113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2941 : Forces 13 101 6 [1,0,0,0,3,0,4,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7393⟩, step7394⟩, step7395⟩, True.intro⟩, step7396⟩, True.intro⟩, step7397⟩, step7398⟩, True.intro⟩, step7399⟩, True.intro⟩
  decide +kernel

theorem step7400 : Forces 13 101 7 [1,0,0,0,3,0,4,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step7401 : Forces 13 101 7 [1,6,0,0,3,0,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
