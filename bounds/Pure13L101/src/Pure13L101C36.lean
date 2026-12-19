import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10501 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,4,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10502 : Forces 13 101 8 [1,2,7,0,6,0,0,0,0,4,0,5] [] Required := by
  refine priced 10002 [(323,p 0xc98b51965544831468a41852082902),(645,p 0xc98b51955344831468a41852082902),(645,p 0xc98b5154d13c73142908),(322,p 0x64b5a89a279a318a)] ?_
  decide +kernel

theorem step10503 : Forces 13 101 8 [1,2,0,7,6,0,0,0,0,4,0,5] [] Required := by
  refine priced 10003 [(256,p 0xc98b5196554c8314418834618830c2),(65,p 0xc98b5195d544831441882c518828c2),(641,p 0xc98b5195d544731439882c518828c2),(64,p 0xc98b51955344731439882c518828c2),(192,p 0x64c5a8aa279e318a),(577,p 0x64b5a889e318c)] ?_
  decide +kernel

theorem step22382 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step22383 : Forces 13 101 9 [1,2,8,0,6,7,0,0,0,4,0,5] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8caea92730839478c41862083102),(1154,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step22384 : Forces 13 101 9 [1,2,0,8,6,7,0,0,0,4,0,5] [] Required := by
  refine priced 10002 [(526,p 0x64c5a8cb2b94730839441c834618830c2),(176,p 0x64c5a8caa890730739439c82c518828c2),(351,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step22385 : Forces 13 101 9 [1,2,0,0,6,7,8,0,0,4,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step50345 : Forces 13 101 10 [1,2,0,0,6,7,0,8,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50346 : Forces 13 101 10 [1,2,9,0,6,7,0,8,0,4,0,5] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a92730839478c41862083102),(666,p 0x19316a2a4a504473982108),(667,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50347 : Forces 13 101 10 [1,2,0,9,6,7,0,8,0,4,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50348 : Forces 13 101 10 [1,2,0,0,6,7,9,8,0,4,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50349 : Forces 13 101 10 [1,2,0,0,6,7,0,8,9,4,0,5] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step50350 : Forces 13 101 10 [1,2,0,0,6,7,0,8,0,4,9,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22386 : Forces 13 101 9 [1,2,0,0,6,7,0,8,0,4,0,5] [] Required := by
  refine splitGap ?_ step50345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50346⟩, step50347⟩, True.intro⟩, True.intro⟩, step50348⟩, True.intro⟩, step50349⟩, True.intro⟩, step50350⟩, True.intro⟩
  decide +kernel

theorem step22387 : Forces 13 101 9 [1,2,0,0,6,7,0,0,8,4,0,5] [] Required := by
  refine priced 40 [(2,p 0x64c5a862d265528e612728f34618830c2),(1,p 0x64c5a862d25511ce60e728d24318818c2),(2,p 0x64c5a85ad24d11ce60e728d1c318818c2),(2,p 0x19316a2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22388 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,4,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step10504 : Forces 13 101 8 [1,2,0,0,6,7,0,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22383⟩, step22384⟩, True.intro⟩, True.intro⟩, step22385⟩, step22386⟩, step22387⟩, True.intro⟩, step22388⟩, True.intro⟩
  decide +kernel

theorem step22389 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22390 : Forces 13 101 9 [1,2,8,0,6,0,7,0,0,4,0,5] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142908),(1,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step22391 : Forces 13 101 9 [1,2,0,8,6,0,7,0,0,4,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step22392 : Forces 13 101 9 [1,2,0,0,6,8,7,0,0,4,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step22393 : Forces 13 101 9 [1,2,0,0,6,0,7,8,0,4,0,5] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step22394 : Forces 13 101 9 [1,2,0,0,6,0,7,0,8,4,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step50351 : Forces 13 101 10 [1,2,0,0,6,0,7,0,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50352 : Forces 13 101 10 [1,2,9,0,6,0,7,0,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50353 : Forces 13 101 10 [1,2,0,9,6,0,7,0,0,4,8,5] [] Required := by
  refine priced 10000 [(476,p 0xcae520e4c831439882c518828c2),(476,p 0xcae520e44831439882c518828c2),(477,p 0x55121071e398a1c318818c2)] ?_
  decide +kernel

theorem step50354 : Forces 13 101 10 [1,2,0,0,6,9,7,0,0,4,8,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101005 : Forces 13 101 11 [1,2,0,0,6,0,7,9,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101006 : Forces 13 101 11 [1,2,10,0,6,0,7,9,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101007 : Forces 13 101 11 [1,2,0,10,6,0,7,9,0,4,8,5] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step101008 : Forces 13 101 11 [1,2,0,0,6,10,7,9,0,4,8,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step101009 : Forces 13 101 11 [1,2,0,0,6,0,7,9,10,4,8,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50355 : Forces 13 101 10 [1,2,0,0,6,0,7,9,0,4,8,5] [] Required := by
  refine splitGap ?_ step101005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101006⟩, step101007⟩, True.intro⟩, step101008⟩, True.intro⟩, True.intro⟩, step101009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50356 : Forces 13 101 10 [1,2,0,0,6,0,7,0,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22395 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,4,8,5] [] Required := by
  refine splitGap ?_ step50351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50352⟩, step50353⟩, True.intro⟩, step50354⟩, True.intro⟩, step50355⟩, step50356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10505 : Forces 13 101 8 [1,2,0,0,6,0,7,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step22389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22390⟩, step22391⟩, True.intro⟩, step22392⟩, True.intro⟩, step22393⟩, step22394⟩, True.intro⟩, step22395⟩, True.intro⟩
  decide +kernel

theorem step22396 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,4,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22397 : Forces 13 101 9 [1,2,8,0,6,0,0,7,0,4,0,5] [] Required := by
  refine priced 10003 [(208,p 0x64c5a8c9894154c831468a41852082902),(834,p 0x64c5a8c94941544831468a41852082902),(416,p 0x19316a1494913c63142108),(209,p 0x19316a12948f3463142108),(833,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22398 : Forces 13 101 9 [1,2,0,8,6,0,0,7,0,4,0,5] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step50357 : Forces 13 101 10 [1,2,0,0,6,8,0,7,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50358 : Forces 13 101 10 [1,2,9,0,6,8,0,7,0,4,0,5] [] Required := by
  refine priced 10004 [(667,p 0x3262d464c4a0a92730839478c41862083102),(666,p 0x19316a2a4a504473982108),(667,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step50359 : Forces 13 101 10 [1,2,0,9,6,8,0,7,0,4,0,5] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step50360 : Forces 13 101 10 [1,2,0,0,6,8,9,7,0,4,0,5] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step50361 : Forces 13 101 10 [1,2,0,0,6,8,0,7,9,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step50362 : Forces 13 101 10 [1,2,0,0,6,8,0,7,0,4,9,5] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step22399 : Forces 13 101 9 [1,2,0,0,6,8,0,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step50357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50358⟩, step50359⟩, True.intro⟩, True.intro⟩, step50360⟩, True.intro⟩, step50361⟩, True.intro⟩, step50362⟩, True.intro⟩
  decide +kernel

theorem step50363 : Forces 13 101 10 [1,2,0,0,6,0,8,7,0,4,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50364 : Forces 13 101 10 [1,2,9,0,6,0,8,7,0,4,0,5] [] Required := by
  refine priced 10000 [(1020,p 0x3262d464a4a0524e44831468a41852082902),(613,p 0x19316a2a4a503c63142108),(204,p 0xc96b5063182108),(816,p 0xb5ac318c)] ?_
  decide +kernel

theorem step50365 : Forces 13 101 10 [1,2,0,9,6,0,8,7,0,4,0,5] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step50366 : Forces 13 101 10 [1,2,0,0,6,9,8,7,0,4,0,5] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step50367 : Forces 13 101 10 [1,2,0,0,6,0,8,7,9,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step101010 : Forces 13 101 11 [1,2,0,0,6,0,8,7,0,4,9,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101011 : Forces 13 101 11 [1,2,10,0,6,0,8,7,0,4,9,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step101012 : Forces 13 101 11 [1,2,0,10,6,0,8,7,0,4,9,5] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step101013 : Forces 13 101 11 [1,2,0,0,6,10,8,7,0,4,9,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step101014 : Forces 13 101 11 [1,2,0,0,6,0,8,7,10,4,9,5] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step50368 : Forces 13 101 10 [1,2,0,0,6,0,8,7,0,4,9,5] [] Required := by
  refine splitGap ?_ step101010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101011⟩, step101012⟩, True.intro⟩, step101013⟩, True.intro⟩, True.intro⟩, step101014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22400 : Forces 13 101 9 [1,2,0,0,6,0,8,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step50363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50364⟩, step50365⟩, True.intro⟩, step50366⟩, True.intro⟩, True.intro⟩, step50367⟩, True.intro⟩, step50368⟩, True.intro⟩
  decide +kernel

theorem step22401 : Forces 13 101 9 [1,2,0,0,6,0,0,7,8,4,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step50369 : Forces 13 101 10 [1,2,0,0,6,0,0,7,0,4,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50370 : Forces 13 101 10 [1,2,9,0,6,0,0,7,0,4,8,5] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50371 : Forces 13 101 10 [1,2,0,9,6,0,0,7,0,4,8,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step101015 : Forces 13 101 11 [1,2,0,0,6,9,0,7,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101016 : Forces 13 101 11 [1,2,10,0,6,9,0,7,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101017 : Forces 13 101 11 [1,2,0,10,6,9,0,7,0,4,8,5] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step101018 : Forces 13 101 11 [1,2,0,0,6,9,10,7,0,4,8,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101019 : Forces 13 101 11 [1,2,0,0,6,9,0,7,10,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step50372 : Forces 13 101 10 [1,2,0,0,6,9,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step101015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101016⟩, step101017⟩, True.intro⟩, True.intro⟩, step101018⟩, True.intro⟩, step101019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101020 : Forces 13 101 11 [1,2,0,0,6,0,9,7,0,4,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101021 : Forces 13 101 11 [1,2,10,0,6,0,9,7,0,4,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step101022 : Forces 13 101 11 [1,2,0,10,6,0,9,7,0,4,8,5] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step101023 : Forces 13 101 11 [1,2,0,0,6,10,9,7,0,4,8,5] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step101024 : Forces 13 101 11 [1,2,0,0,6,0,9,7,10,4,8,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step50373 : Forces 13 101 10 [1,2,0,0,6,0,9,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step101020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101021⟩, step101022⟩, True.intro⟩, step101023⟩, True.intro⟩, True.intro⟩, step101024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50374 : Forces 13 101 10 [1,2,0,0,6,0,0,7,9,4,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22402 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,4,8,5] [] Required := by
  refine splitGap ?_ step50369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50370⟩, step50371⟩, True.intro⟩, step50372⟩, step50373⟩, True.intro⟩, step50374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10506 : Forces 13 101 8 [1,2,0,0,6,0,0,7,0,4,0,5] [] Required := by
  refine splitGap ?_ step22396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22397⟩, step22398⟩, True.intro⟩, step22399⟩, step22400⟩, True.intro⟩, step22401⟩, True.intro⟩, step22402⟩, True.intro⟩
  decide +kernel

theorem step10507 : Forces 13 101 8 [1,2,0,0,6,0,0,0,7,4,0,5] [] Required := by
  refine priced 10002 [(57,p 0xc98b50c5a4caa990628f34618830c2),(633,p 0xc98b50c5a4caa990628f2c518828c2),(172,p 0xc98b50c5a4aa678e628d2c518828c2),(172,p 0xc98b50b5a49a278e628b1c318818c2),(518,p 0xc98b50b5a499e78e628b1c318818c2)] ?_
  decide +kernel

theorem step22403 : Forces 13 101 9 [1,2,0,0,6,0,0,0,0,4,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22404 : Forces 13 101 9 [1,2,8,0,6,0,0,0,0,4,7,5] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step22405 : Forces 13 101 9 [1,2,0,8,6,0,0,0,0,4,7,5] [] Required := by
  refine priced 5001 [(104,p 0x196554c8314398834618830c2),(417,p 0x195d544831439882c518828c2),(104,p 0x9a279a318a),(104,p 0x79a318a)] ?_
  decide +kernel

theorem step50375 : Forces 13 101 10 [1,2,0,0,6,8,0,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step50376 : Forces 13 101 10 [1,2,9,0,6,8,0,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50377 : Forces 13 101 10 [1,2,0,9,6,8,0,0,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0xcae990730839439c82c518828c2),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step50378 : Forces 13 101 10 [1,2,0,0,6,8,9,0,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101025 : Forces 13 101 11 [1,2,0,0,6,8,0,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101026 : Forces 13 101 11 [1,2,10,0,6,8,0,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101027 : Forces 13 101 11 [1,2,0,10,6,8,0,9,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step101028 : Forces 13 101 11 [1,2,0,0,6,8,10,9,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101029 : Forces 13 101 11 [1,2,0,0,6,8,0,9,10,4,7,5] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step50379 : Forces 13 101 10 [1,2,0,0,6,8,0,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step101025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101026⟩, step101027⟩, True.intro⟩, True.intro⟩, step101028⟩, True.intro⟩, step101029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50380 : Forces 13 101 10 [1,2,0,0,6,8,0,0,9,4,7,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22406 : Forces 13 101 9 [1,2,0,0,6,8,0,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50376⟩, step50377⟩, True.intro⟩, True.intro⟩, step50378⟩, step50379⟩, step50380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50381 : Forces 13 101 10 [1,2,0,0,6,0,8,0,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50382 : Forces 13 101 10 [1,2,9,0,6,0,8,0,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50383 : Forces 13 101 10 [1,2,0,9,6,0,8,0,0,4,7,5] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step50384 : Forces 13 101 10 [1,2,0,0,6,9,8,0,0,4,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step101030 : Forces 13 101 11 [1,2,0,0,6,0,8,9,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101031 : Forces 13 101 11 [1,2,10,0,6,0,8,9,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101032 : Forces 13 101 11 [1,2,0,10,6,0,8,9,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step101033 : Forces 13 101 11 [1,2,0,0,6,10,8,9,0,4,7,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step101034 : Forces 13 101 11 [1,2,0,0,6,0,8,9,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50385 : Forces 13 101 10 [1,2,0,0,6,0,8,9,0,4,7,5] [] Required := by
  refine splitGap ?_ step101030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101031⟩, step101032⟩, True.intro⟩, step101033⟩, True.intro⟩, True.intro⟩, step101034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50386 : Forces 13 101 10 [1,2,0,0,6,0,8,0,9,4,7,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22407 : Forces 13 101 9 [1,2,0,0,6,0,8,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step50381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50382⟩, step50383⟩, True.intro⟩, step50384⟩, True.intro⟩, step50385⟩, step50386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50387 : Forces 13 101 10 [1,2,0,0,6,0,0,8,0,4,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50388 : Forces 13 101 10 [1,2,9,0,6,0,0,8,0,4,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50389 : Forces 13 101 10 [1,2,0,9,6,0,0,8,0,4,7,5] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step101035 : Forces 13 101 11 [1,2,0,0,6,9,0,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101036 : Forces 13 101 11 [1,2,10,0,6,9,0,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101037 : Forces 13 101 11 [1,2,0,10,6,9,0,8,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step349169 : Forces 13 101 14 [1,2,0,0,6,9,10,8,0,4,7,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349170 : Forces 13 101 14 [1,2,13,0,6,9,10,8,0,4,7,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step349171 : Forces 13 101 14 [1,2,0,13,6,9,10,8,0,4,7,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step349172 : Forces 13 101 14 [1,2,0,0,6,9,10,8,13,4,7,5] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step253305 : Forces 13 101 13 [1,2,0,0,6,9,10,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step349169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349170⟩, step349171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165942 : Forces 13 101 12 [1,2,0,0,6,9,10,8,0,4,7,5] [] Required := by
  refine advance 10 12 ?_ step253305
  decide +kernel

theorem step101038 : Forces 13 101 11 [1,2,0,0,6,9,10,8,0,4,7,5] [] Required := by
  refine advance 9 11 ?_ step165942
  decide +kernel

theorem step101039 : Forces 13 101 11 [1,2,0,0,6,9,0,8,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step50390 : Forces 13 101 10 [1,2,0,0,6,9,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101036⟩, step101037⟩, True.intro⟩, True.intro⟩, step101038⟩, True.intro⟩, step101039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101040 : Forces 13 101 11 [1,2,0,0,6,0,9,8,0,4,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101041 : Forces 13 101 11 [1,2,10,0,6,0,9,8,0,4,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step101042 : Forces 13 101 11 [1,2,0,10,6,0,9,8,0,4,7,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step101043 : Forces 13 101 11 [1,2,0,0,6,10,9,8,0,4,7,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step101044 : Forces 13 101 11 [1,2,0,0,6,0,9,8,10,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step50391 : Forces 13 101 10 [1,2,0,0,6,0,9,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step101040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101041⟩, step101042⟩, True.intro⟩, step101043⟩, True.intro⟩, True.intro⟩, step101044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50392 : Forces 13 101 10 [1,2,0,0,6,0,0,8,9,4,7,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22408 : Forces 13 101 9 [1,2,0,0,6,0,0,8,0,4,7,5] [] Required := by
  refine splitGap ?_ step50387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50388⟩, step50389⟩, True.intro⟩, step50390⟩, step50391⟩, True.intro⟩, step50392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22409 : Forces 13 101 9 [1,2,0,0,6,0,0,0,8,4,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10508 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,4,7,5] [] Required := by
  refine splitGap ?_ step22403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22404⟩, step22405⟩, True.intro⟩, step22406⟩, step22407⟩, step22408⟩, step22409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4215 : Forces 13 101 7 [1,2,0,0,6,0,0,0,0,4,0,5] [] Required := by
  refine splitGap ?_ step10501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10502⟩, step10503⟩, True.intro⟩, step10504⟩, step10505⟩, step10506⟩, step10507⟩, True.intro⟩, step10508⟩, True.intro⟩
  decide +kernel

end Pure13L101
