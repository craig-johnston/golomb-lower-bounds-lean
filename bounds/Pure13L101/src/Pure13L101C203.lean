import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24678 : Forces 13 101 9 [1,2,0,0,7,0,0,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24679 : Forces 13 101 9 [1,2,8,0,7,0,0,0,6,0,5,4] [] Required := by
  refine priced 80 [(2,p 0x3262926554c931478c41862083102),(1,p 0x3262925d54c831468a41852082902),(5,p 0x32629255344731468a41852082902),(16,p 0xa52889e318c)] ?_
  decide +kernel

theorem step106893 : Forces 13 101 11 [1,2,0,8,7,0,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step106894 : Forces 13 101 11 [1,2,10,8,7,0,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step173344 : Forces 13 101 12 [1,2,0,8,7,10,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step173345 : Forces 13 101 12 [1,2,11,8,7,10,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step261418 : Forces 13 101 13 [1,2,0,8,7,10,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261419 : Forces 13 101 13 [1,2,12,8,7,10,11,0,6,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step352541 : Forces 13 101 14 [1,2,0,8,7,10,11,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352542 : Forces 13 101 14 [1,2,13,8,7,10,11,12,6,0,5,4] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step352543 : Forces 13 101 14 [1,2,0,8,7,10,11,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step261420 : Forces 13 101 13 [1,2,0,8,7,10,11,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step352541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261421 : Forces 13 101 13 [1,2,0,8,7,10,11,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173346 : Forces 13 101 12 [1,2,0,8,7,10,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261420⟩, True.intro⟩, step261421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173347 : Forces 13 101 12 [1,2,0,8,7,10,0,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step173348 : Forces 13 101 12 [1,2,0,8,7,10,0,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step106895 : Forces 13 101 11 [1,2,0,8,7,10,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173346⟩, step173347⟩, True.intro⟩, step173348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173349 : Forces 13 101 12 [1,2,0,8,7,0,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173350 : Forces 13 101 12 [1,2,11,8,7,0,10,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step261422 : Forces 13 101 13 [1,2,0,8,7,11,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261423 : Forces 13 101 13 [1,2,12,8,7,11,10,0,6,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step261424 : Forces 13 101 13 [1,2,0,8,7,11,10,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261425 : Forces 13 101 13 [1,2,0,8,7,11,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173351 : Forces 13 101 12 [1,2,0,8,7,11,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261424⟩, True.intro⟩, step261425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261426 : Forces 13 101 13 [1,2,0,8,7,0,10,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261427 : Forces 13 101 13 [1,2,12,8,7,0,10,11,6,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step261428 : Forces 13 101 13 [1,2,0,8,7,12,10,11,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261429 : Forces 13 101 13 [1,2,0,8,7,0,10,11,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173352 : Forces 13 101 12 [1,2,0,8,7,0,10,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261427⟩, True.intro⟩, True.intro⟩, step261428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261430 : Forces 13 101 13 [1,2,0,8,7,0,10,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261431 : Forces 13 101 13 [1,2,12,8,7,0,10,0,6,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step261432 : Forces 13 101 13 [1,2,0,8,7,12,10,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step261433 : Forces 13 101 13 [1,2,0,8,7,0,10,12,6,11,5,4] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step173353 : Forces 13 101 12 [1,2,0,8,7,0,10,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261431⟩, True.intro⟩, True.intro⟩, step261432⟩, True.intro⟩, step261433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106896 : Forces 13 101 11 [1,2,0,8,7,0,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173350⟩, True.intro⟩, True.intro⟩, step173351⟩, True.intro⟩, step173352⟩, True.intro⟩, step173353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173354 : Forces 13 101 12 [1,2,0,8,7,0,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173355 : Forces 13 101 12 [1,2,11,8,7,0,0,10,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step261434 : Forces 13 101 13 [1,2,0,8,7,11,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261435 : Forces 13 101 13 [1,2,12,8,7,11,0,10,6,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step352544 : Forces 13 101 14 [1,2,0,8,7,11,12,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352545 : Forces 13 101 14 [1,2,13,8,7,11,12,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352546 : Forces 13 101 14 [1,2,0,8,7,11,12,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step261436 : Forces 13 101 13 [1,2,0,8,7,11,12,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261437 : Forces 13 101 13 [1,2,0,8,7,11,0,10,6,12,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step173356 : Forces 13 101 12 [1,2,0,8,7,11,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261436⟩, True.intro⟩, True.intro⟩, step261437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261438 : Forces 13 101 13 [1,2,0,8,7,0,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261439 : Forces 13 101 13 [1,2,12,8,7,0,11,10,6,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step261440 : Forces 13 101 13 [1,2,0,8,7,12,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261441 : Forces 13 101 13 [1,2,0,8,7,0,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173357 : Forces 13 101 12 [1,2,0,8,7,0,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261439⟩, True.intro⟩, True.intro⟩, step261440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173358 : Forces 13 101 12 [1,2,0,8,7,0,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106897 : Forces 13 101 11 [1,2,0,8,7,0,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173355⟩, True.intro⟩, True.intro⟩, step173356⟩, step173357⟩, True.intro⟩, True.intro⟩, step173358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106898 : Forces 13 101 11 [1,2,0,8,7,0,0,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step55066 : Forces 13 101 10 [1,2,0,8,7,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106894⟩, True.intro⟩, True.intro⟩, step106895⟩, step106896⟩, step106897⟩, True.intro⟩, step106898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24680 : Forces 13 101 9 [1,2,0,8,7,0,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55066
  decide +kernel

theorem step106899 : Forces 13 101 11 [1,2,0,0,7,8,0,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step106900 : Forces 13 101 11 [1,2,10,0,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step173359 : Forces 13 101 12 [1,2,0,10,7,8,0,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step173360 : Forces 13 101 12 [1,2,11,10,7,8,0,0,6,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step261442 : Forces 13 101 13 [1,2,0,10,7,8,11,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261443 : Forces 13 101 13 [1,2,12,10,7,8,11,0,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step352547 : Forces 13 101 14 [1,2,0,10,7,8,11,12,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352548 : Forces 13 101 14 [1,2,13,10,7,8,11,12,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step352549 : Forces 13 101 14 [1,2,0,10,7,8,11,12,6,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step261444 : Forces 13 101 13 [1,2,0,10,7,8,11,12,6,0,5,4] [] Required := by
  refine splitGap ?_ step352547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261445 : Forces 13 101 13 [1,2,0,10,7,8,11,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step173361 : Forces 13 101 12 [1,2,0,10,7,8,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261444⟩, True.intro⟩, step261445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173362 : Forces 13 101 12 [1,2,0,10,7,8,0,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step173363 : Forces 13 101 12 [1,2,0,10,7,8,0,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step106901 : Forces 13 101 11 [1,2,0,10,7,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173361⟩, step173362⟩, True.intro⟩, step173363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173364 : Forces 13 101 12 [1,2,0,0,7,8,10,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step261446 : Forces 13 101 13 [1,2,11,0,7,8,10,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step261447 : Forces 13 101 13 [1,2,11,12,7,8,10,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step261448 : Forces 13 101 13 [1,2,11,0,7,8,10,12,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step261449 : Forces 13 101 13 [1,2,11,0,7,8,10,0,6,12,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step173365 : Forces 13 101 12 [1,2,11,0,7,8,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261448⟩, True.intro⟩, step261449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173366 : Forces 13 101 12 [1,2,0,11,7,8,10,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step261450 : Forces 13 101 13 [1,2,0,0,7,8,10,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261451 : Forces 13 101 13 [1,2,12,0,7,8,10,11,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261452 : Forces 13 101 13 [1,2,0,12,7,8,10,11,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261453 : Forces 13 101 13 [1,2,0,0,7,8,10,11,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173367 : Forces 13 101 12 [1,2,0,0,7,8,10,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261451⟩, step261452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261454 : Forces 13 101 13 [1,2,0,0,7,8,10,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step261455 : Forces 13 101 13 [1,2,12,0,7,8,10,0,6,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step352550 : Forces 13 101 14 [1,2,0,12,7,8,10,0,6,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step352551 : Forces 13 101 14 [1,2,13,12,7,8,10,0,6,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352552 : Forces 13 101 14 [1,2,0,12,7,8,10,13,6,11,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step261456 : Forces 13 101 13 [1,2,0,12,7,8,10,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step352550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261457 : Forces 13 101 13 [1,2,0,0,7,8,10,12,6,11,5,4] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step173368 : Forces 13 101 12 [1,2,0,0,7,8,10,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261455⟩, step261456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106902 : Forces 13 101 11 [1,2,0,0,7,8,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173365⟩, step173366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173367⟩, True.intro⟩, step173368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173369 : Forces 13 101 12 [1,2,0,0,7,8,0,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173370 : Forces 13 101 12 [1,2,11,0,7,8,0,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step261458 : Forces 13 101 13 [1,2,0,11,7,8,0,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261459 : Forces 13 101 13 [1,2,12,11,7,8,0,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step352553 : Forces 13 101 14 [1,2,0,11,7,8,12,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352554 : Forces 13 101 14 [1,2,13,11,7,8,12,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352555 : Forces 13 101 14 [1,2,0,11,7,8,12,10,6,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step261460 : Forces 13 101 13 [1,2,0,11,7,8,12,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261461 : Forces 13 101 13 [1,2,0,11,7,8,0,10,6,12,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173371 : Forces 13 101 12 [1,2,0,11,7,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261460⟩, True.intro⟩, True.intro⟩, step261461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261462 : Forces 13 101 13 [1,2,0,0,7,8,11,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261463 : Forces 13 101 13 [1,2,12,0,7,8,11,10,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261464 : Forces 13 101 13 [1,2,0,12,7,8,11,10,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261465 : Forces 13 101 13 [1,2,0,0,7,8,11,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step173372 : Forces 13 101 12 [1,2,0,0,7,8,11,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261463⟩, step261464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173373 : Forces 13 101 12 [1,2,0,0,7,8,0,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106903 : Forces 13 101 11 [1,2,0,0,7,8,0,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173370⟩, step173371⟩, True.intro⟩, True.intro⟩, step173372⟩, True.intro⟩, True.intro⟩, step173373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106904 : Forces 13 101 11 [1,2,0,0,7,8,0,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55067 : Forces 13 101 10 [1,2,0,0,7,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106900⟩, step106901⟩, True.intro⟩, True.intro⟩, step106902⟩, step106903⟩, True.intro⟩, step106904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24681 : Forces 13 101 9 [1,2,0,0,7,8,0,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55067
  decide +kernel

theorem step106905 : Forces 13 101 11 [1,2,0,0,7,0,8,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step173374 : Forces 13 101 12 [1,2,10,0,7,0,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step173375 : Forces 13 101 12 [1,2,10,11,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step405569 : Forces 13 101 15 [1,2,10,0,7,11,8,0,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405570 : Forces 13 101 15 [1,2,10,14,7,11,8,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step432810 : Forces 13 101 16 [1,2,10,0,7,11,8,14,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432811 : Forces 13 101 16 [1,2,10,15,7,11,8,14,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step432812 : Forces 13 101 16 [1,2,10,0,7,11,8,14,6,15,5,4] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step405571 : Forces 13 101 15 [1,2,10,0,7,11,8,14,6,0,5,4] [] Required := by
  refine splitGap ?_ step432810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405572 : Forces 13 101 15 [1,2,10,0,7,11,8,0,6,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step352556 : Forces 13 101 14 [1,2,10,0,7,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step405569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405571⟩, True.intro⟩, step405572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261466 : Forces 13 101 13 [1,2,10,0,7,11,8,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352556
  decide +kernel

theorem step173376 : Forces 13 101 12 [1,2,10,0,7,11,8,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step261466
  decide +kernel

theorem step405573 : Forces 13 101 15 [1,2,10,0,7,0,8,11,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432813 : Forces 13 101 16 [1,2,10,14,7,0,8,11,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step432814 : Forces 13 101 16 [1,2,10,14,7,15,8,11,6,0,5,4] [] Required := by
  refine collision 0 5 5 8 34 ?_
  decide +kernel

theorem step432815 : Forces 13 101 16 [1,2,10,14,7,0,8,11,6,15,5,4] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step405574 : Forces 13 101 15 [1,2,10,14,7,0,8,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step432813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432816 : Forces 13 101 16 [1,2,10,0,7,14,8,11,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432817 : Forces 13 101 16 [1,2,10,15,7,14,8,11,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step432818 : Forces 13 101 16 [1,2,10,0,7,14,8,11,6,15,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step405575 : Forces 13 101 15 [1,2,10,0,7,14,8,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step432816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405576 : Forces 13 101 15 [1,2,10,0,7,0,8,11,6,14,5,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step352557 : Forces 13 101 14 [1,2,10,0,7,0,8,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step405573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405574⟩, True.intro⟩, step405575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261467 : Forces 13 101 13 [1,2,10,0,7,0,8,11,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352557
  decide +kernel

theorem step173377 : Forces 13 101 12 [1,2,10,0,7,0,8,11,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step261467
  decide +kernel

theorem step173378 : Forces 13 101 12 [1,2,10,0,7,0,8,0,6,11,5,4] [] Required := by
  refine priced 10001 [(714,p 0x2a4a0e3c731458841842082102),(715,p 0x26420e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step106906 : Forces 13 101 11 [1,2,10,0,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173375⟩, True.intro⟩, step173376⟩, True.intro⟩, step173377⟩, True.intro⟩, step173378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173379 : Forces 13 101 12 [1,2,0,10,7,0,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173380 : Forces 13 101 12 [1,2,11,10,7,0,8,0,6,0,5,4] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step261468 : Forces 13 101 13 [1,2,0,10,7,11,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261469 : Forces 13 101 13 [1,2,12,10,7,11,8,0,6,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step261470 : Forces 13 101 13 [1,2,0,10,7,11,8,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261471 : Forces 13 101 13 [1,2,0,10,7,11,8,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step173381 : Forces 13 101 12 [1,2,0,10,7,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261470⟩, True.intro⟩, step261471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173382 : Forces 13 101 12 [1,2,0,10,7,0,8,11,6,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step173383 : Forces 13 101 12 [1,2,0,10,7,0,8,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step106907 : Forces 13 101 11 [1,2,0,10,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173380⟩, True.intro⟩, True.intro⟩, step173381⟩, True.intro⟩, step173382⟩, True.intro⟩, step173383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173384 : Forces 13 101 12 [1,2,0,0,7,10,8,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step261472 : Forces 13 101 13 [1,2,11,0,7,10,8,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step261473 : Forces 13 101 13 [1,2,11,12,7,10,8,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step261474 : Forces 13 101 13 [1,2,11,0,7,10,8,12,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step261475 : Forces 13 101 13 [1,2,11,0,7,10,8,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step173385 : Forces 13 101 12 [1,2,11,0,7,10,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261474⟩, True.intro⟩, step261475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173386 : Forces 13 101 12 [1,2,0,11,7,10,8,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step173387 : Forces 13 101 12 [1,2,0,0,7,10,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step173388 : Forces 13 101 12 [1,2,0,0,7,10,8,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step106908 : Forces 13 101 11 [1,2,0,0,7,10,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173385⟩, step173386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173387⟩, True.intro⟩, step173388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173389 : Forces 13 101 12 [1,2,0,0,7,0,8,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step261476 : Forces 13 101 13 [1,2,11,0,7,0,8,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432819 : Forces 13 101 16 [1,2,11,12,7,0,8,10,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step432820 : Forces 13 101 16 [1,2,11,12,7,15,8,10,6,0,5,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step432821 : Forces 13 101 16 [1,2,11,12,7,0,8,10,6,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step405577 : Forces 13 101 15 [1,2,11,12,7,0,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step432819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352558 : Forces 13 101 14 [1,2,11,12,7,0,8,10,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405577
  decide +kernel

theorem step261477 : Forces 13 101 13 [1,2,11,12,7,0,8,10,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352558
  decide +kernel

theorem step432822 : Forces 13 101 16 [1,2,11,0,7,12,8,10,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432823 : Forces 13 101 16 [1,2,11,15,7,12,8,10,6,0,5,4] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step432824 : Forces 13 101 16 [1,2,11,0,7,12,8,10,6,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step405578 : Forces 13 101 15 [1,2,11,0,7,12,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step432822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352559 : Forces 13 101 14 [1,2,11,0,7,12,8,10,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405578
  decide +kernel

theorem step261478 : Forces 13 101 13 [1,2,11,0,7,12,8,10,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352559
  decide +kernel

theorem step261479 : Forces 13 101 13 [1,2,11,0,7,0,8,10,6,12,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173390 : Forces 13 101 12 [1,2,11,0,7,0,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261477⟩, True.intro⟩, step261478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173391 : Forces 13 101 12 [1,2,0,11,7,0,8,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step173392 : Forces 13 101 12 [1,2,0,0,7,11,8,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step173393 : Forces 13 101 12 [1,2,0,0,7,0,8,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106909 : Forces 13 101 11 [1,2,0,0,7,0,8,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173390⟩, step173391⟩, True.intro⟩, step173392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173394 : Forces 13 101 12 [1,2,0,0,7,0,8,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step173395 : Forces 13 101 12 [1,2,11,0,7,0,8,0,6,10,5,4] [] Required := by
  refine priced 10001 [(714,p 0x2a4a0e3c731458841842082102),(715,p 0x26420e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step261480 : Forces 13 101 13 [1,2,0,11,7,0,8,0,6,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261481 : Forces 13 101 13 [1,2,12,11,7,0,8,0,6,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step261482 : Forces 13 101 13 [1,2,0,11,7,12,8,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step261483 : Forces 13 101 13 [1,2,0,11,7,0,8,12,6,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173396 : Forces 13 101 12 [1,2,0,11,7,0,8,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step261480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261481⟩, True.intro⟩, True.intro⟩, step261482⟩, True.intro⟩, step261483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173397 : Forces 13 101 12 [1,2,0,0,7,11,8,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173398 : Forces 13 101 12 [1,2,0,0,7,0,8,11,6,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step106910 : Forces 13 101 11 [1,2,0,0,7,0,8,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step173394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173395⟩, step173396⟩, True.intro⟩, step173397⟩, True.intro⟩, step173398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55068 : Forces 13 101 10 [1,2,0,0,7,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106906⟩, step106907⟩, True.intro⟩, step106908⟩, True.intro⟩, step106909⟩, True.intro⟩, step106910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24682 : Forces 13 101 9 [1,2,0,0,7,0,8,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55068
  decide +kernel

theorem step106911 : Forces 13 101 11 [1,2,0,0,7,0,0,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step106912 : Forces 13 101 11 [1,2,10,0,7,0,0,8,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step173399 : Forces 13 101 12 [1,2,0,10,7,0,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173400 : Forces 13 101 12 [1,2,11,10,7,0,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261484 : Forces 13 101 13 [1,2,0,10,7,11,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261485 : Forces 13 101 13 [1,2,12,10,7,11,0,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352560 : Forces 13 101 14 [1,2,0,10,7,11,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352561 : Forces 13 101 14 [1,2,13,10,7,11,12,8,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step352562 : Forces 13 101 14 [1,2,0,10,7,11,12,8,6,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step261486 : Forces 13 101 13 [1,2,0,10,7,11,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261487 : Forces 13 101 13 [1,2,0,10,7,11,0,8,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step173401 : Forces 13 101 12 [1,2,0,10,7,11,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261486⟩, True.intro⟩, True.intro⟩, step261487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261488 : Forces 13 101 13 [1,2,0,10,7,0,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261489 : Forces 13 101 13 [1,2,12,10,7,0,11,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261490 : Forces 13 101 13 [1,2,0,10,7,12,11,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261491 : Forces 13 101 13 [1,2,0,10,7,0,11,8,6,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step173402 : Forces 13 101 12 [1,2,0,10,7,0,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261489⟩, True.intro⟩, True.intro⟩, step261490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173403 : Forces 13 101 12 [1,2,0,10,7,0,0,8,6,11,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step106913 : Forces 13 101 11 [1,2,0,10,7,0,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173400⟩, True.intro⟩, True.intro⟩, step173401⟩, step173402⟩, True.intro⟩, True.intro⟩, step173403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173404 : Forces 13 101 12 [1,2,0,0,7,10,0,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173405 : Forces 13 101 12 [1,2,11,0,7,10,0,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261492 : Forces 13 101 13 [1,2,0,11,7,10,0,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261493 : Forces 13 101 13 [1,2,12,11,7,10,0,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352563 : Forces 13 101 14 [1,2,0,11,7,10,12,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352564 : Forces 13 101 14 [1,2,13,11,7,10,12,8,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step352565 : Forces 13 101 14 [1,2,0,11,7,10,12,8,6,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step261494 : Forces 13 101 13 [1,2,0,11,7,10,12,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261495 : Forces 13 101 13 [1,2,0,11,7,10,0,8,6,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step173406 : Forces 13 101 12 [1,2,0,11,7,10,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261494⟩, True.intro⟩, True.intro⟩, step261495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261496 : Forces 13 101 13 [1,2,0,0,7,10,11,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261497 : Forces 13 101 13 [1,2,12,0,7,10,11,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261498 : Forces 13 101 13 [1,2,0,12,7,10,11,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step261499 : Forces 13 101 13 [1,2,0,0,7,10,11,8,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173407 : Forces 13 101 12 [1,2,0,0,7,10,11,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261497⟩, step261498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173408 : Forces 13 101 12 [1,2,0,0,7,10,0,8,6,11,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step106914 : Forces 13 101 11 [1,2,0,0,7,10,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173405⟩, step173406⟩, True.intro⟩, True.intro⟩, step173407⟩, True.intro⟩, True.intro⟩, step173408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173409 : Forces 13 101 12 [1,2,0,0,7,0,10,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173410 : Forces 13 101 12 [1,2,11,0,7,0,10,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step173411 : Forces 13 101 12 [1,2,0,11,7,0,10,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step173412 : Forces 13 101 12 [1,2,0,0,7,11,10,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step173413 : Forces 13 101 12 [1,2,0,0,7,0,10,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106915 : Forces 13 101 11 [1,2,0,0,7,0,10,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173410⟩, step173411⟩, True.intro⟩, step173412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106916 : Forces 13 101 11 [1,2,0,0,7,0,0,8,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step55069 : Forces 13 101 10 [1,2,0,0,7,0,0,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step106911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106912⟩, step106913⟩, True.intro⟩, step106914⟩, step106915⟩, True.intro⟩, True.intro⟩, step106916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24683 : Forces 13 101 9 [1,2,0,0,7,0,0,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55069
  decide +kernel

theorem step24684 : Forces 13 101 9 [1,2,0,0,7,0,0,0,6,8,5,4] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11080 : Forces 13 101 8 [1,2,0,0,7,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step24678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24679⟩, step24680⟩, True.intro⟩, step24681⟩, step24682⟩, step24683⟩, True.intro⟩, step24684⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
