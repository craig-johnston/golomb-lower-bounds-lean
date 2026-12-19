import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step109570 : Forces 13 101 11 [1,5,0,0,2,9,0,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step264306 : Forces 13 101 13 [1,5,10,0,2,9,0,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step264307 : Forces 13 101 13 [1,5,10,12,2,9,0,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354379 : Forces 13 101 14 [1,5,10,0,2,9,12,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354380 : Forces 13 101 14 [1,5,10,13,2,9,12,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step354381 : Forces 13 101 14 [1,5,10,0,2,9,12,13,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step354382 : Forces 13 101 14 [1,5,10,0,2,9,12,0,8,13,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step264308 : Forces 13 101 13 [1,5,10,0,2,9,12,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step354379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354381⟩, True.intro⟩, step354382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354383 : Forces 13 101 14 [1,5,10,0,2,9,0,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354384 : Forces 13 101 14 [1,5,10,13,2,9,0,12,8,0,4,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406573 : Forces 13 101 15 [1,5,10,0,2,9,13,12,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406574 : Forces 13 101 15 [1,5,10,14,2,9,13,12,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step406575 : Forces 13 101 15 [1,5,10,0,2,9,13,12,8,14,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step354385 : Forces 13 101 14 [1,5,10,0,2,9,13,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step406573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354386 : Forces 13 101 14 [1,5,10,0,2,9,0,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264309 : Forces 13 101 13 [1,5,10,0,2,9,0,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step354383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354384⟩, True.intro⟩, True.intro⟩, step354385⟩, True.intro⟩, True.intro⟩, step354386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264310 : Forces 13 101 13 [1,5,10,0,2,9,0,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176363 : Forces 13 101 12 [1,5,10,0,2,9,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step264306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264307⟩, True.intro⟩, True.intro⟩, step264308⟩, step264309⟩, True.intro⟩, step264310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109571 : Forces 13 101 11 [1,5,10,0,2,9,0,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176363
  decide +kernel

theorem step109572 : Forces 13 101 11 [1,5,0,10,2,9,0,0,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730839439c834518828c2),(2,p 0x294a2239ce)] ?_
  decide +kernel

theorem step264311 : Forces 13 101 13 [1,5,0,0,2,9,10,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354387 : Forces 13 101 14 [1,5,12,0,2,9,10,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354388 : Forces 13 101 14 [1,5,12,13,2,9,10,0,8,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step354389 : Forces 13 101 14 [1,5,12,0,2,9,10,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step354390 : Forces 13 101 14 [1,5,12,0,2,9,10,0,8,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step264312 : Forces 13 101 13 [1,5,12,0,2,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step354387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354389⟩, True.intro⟩, step354390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354391 : Forces 13 101 14 [1,5,0,12,2,9,10,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354392 : Forces 13 101 14 [1,5,13,12,2,9,10,0,8,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step354393 : Forces 13 101 14 [1,5,0,12,2,9,10,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step354394 : Forces 13 101 14 [1,5,0,12,2,9,10,0,8,13,4,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step264313 : Forces 13 101 13 [1,5,0,12,2,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step354391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354393⟩, True.intro⟩, step354394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354395 : Forces 13 101 14 [1,5,0,0,2,9,10,12,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354396 : Forces 13 101 14 [1,5,13,0,2,9,10,12,8,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step406576 : Forces 13 101 15 [1,5,0,13,2,9,10,12,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406577 : Forces 13 101 15 [1,5,14,13,2,9,10,12,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406578 : Forces 13 101 15 [1,5,0,13,2,9,10,12,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354397 : Forces 13 101 14 [1,5,0,13,2,9,10,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step406576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354398 : Forces 13 101 14 [1,5,0,0,2,9,10,12,8,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264314 : Forces 13 101 13 [1,5,0,0,2,9,10,12,8,0,4,3] [] Required := by
  refine splitGap ?_ step354395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354396⟩, step354397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264315 : Forces 13 101 13 [1,5,0,0,2,9,10,0,8,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176364 : Forces 13 101 12 [1,5,0,0,2,9,10,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step264311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264312⟩, step264313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264314⟩, True.intro⟩, step264315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109573 : Forces 13 101 11 [1,5,0,0,2,9,10,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176364
  decide +kernel

theorem step264316 : Forces 13 101 13 [1,5,0,0,2,9,0,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step264317 : Forces 13 101 13 [1,5,12,0,2,9,0,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step354399 : Forces 13 101 14 [1,5,0,12,2,9,0,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354400 : Forces 13 101 14 [1,5,13,12,2,9,0,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354401 : Forces 13 101 14 [1,5,0,12,2,9,13,10,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step433235 : Forces 13 101 16 [1,5,0,12,2,9,0,10,8,13,4,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433236 : Forces 13 101 16 [1,5,15,12,2,9,0,10,8,13,4,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step433237 : Forces 13 101 16 [1,5,0,12,2,9,15,10,8,13,4,3] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step406579 : Forces 13 101 15 [1,5,0,12,2,9,0,10,8,13,4,3] [] Required := by
  refine splitGap ?_ step433235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354402 : Forces 13 101 14 [1,5,0,12,2,9,0,10,8,13,4,3] [] Required := by
  refine advance 3 5 ?_ step406579
  decide +kernel

theorem step264318 : Forces 13 101 13 [1,5,0,12,2,9,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step354399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354401⟩, True.intro⟩, True.intro⟩, step354402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354403 : Forces 13 101 14 [1,5,0,0,2,9,12,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354404 : Forces 13 101 14 [1,5,13,0,2,9,12,10,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step406580 : Forces 13 101 15 [1,5,0,13,2,9,12,10,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406581 : Forces 13 101 15 [1,5,14,13,2,9,12,10,8,0,4,3] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step406582 : Forces 13 101 15 [1,5,0,13,2,9,12,10,8,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354405 : Forces 13 101 14 [1,5,0,13,2,9,12,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step406580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354406 : Forces 13 101 14 [1,5,0,0,2,9,12,10,8,13,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step264319 : Forces 13 101 13 [1,5,0,0,2,9,12,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step354403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354404⟩, step354405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354407 : Forces 13 101 14 [1,5,0,0,2,9,0,10,8,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354408 : Forces 13 101 14 [1,5,13,0,2,9,0,10,8,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354409 : Forces 13 101 14 [1,5,0,13,2,9,0,10,8,12,4,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step354410 : Forces 13 101 14 [1,5,0,0,2,9,13,10,8,12,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step264320 : Forces 13 101 13 [1,5,0,0,2,9,0,10,8,12,4,3] [] Required := by
  refine splitGap ?_ step354407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354408⟩, step354409⟩, True.intro⟩, True.intro⟩, step354410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176365 : Forces 13 101 12 [1,5,0,0,2,9,0,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step264316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264317⟩, step264318⟩, True.intro⟩, True.intro⟩, step264319⟩, True.intro⟩, True.intro⟩, step264320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109574 : Forces 13 101 11 [1,5,0,0,2,9,0,10,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step176365
  decide +kernel

theorem step109575 : Forces 13 101 11 [1,5,0,0,2,9,0,0,8,10,4,3] [] Required := by
  refine priced 10 [(2,p 0x4d11ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x111ce71618c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step57372 : Forces 13 101 10 [1,5,0,0,2,9,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step109570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109571⟩, step109572⟩, True.intro⟩, True.intro⟩, step109573⟩, step109574⟩, True.intro⟩, step109575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109576 : Forces 13 101 11 [1,5,0,0,2,0,9,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176366 : Forces 13 101 12 [1,5,10,0,2,0,9,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176367 : Forces 13 101 12 [1,5,10,11,2,0,9,0,8,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step264321 : Forces 13 101 13 [1,5,10,0,2,11,9,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264322 : Forces 13 101 13 [1,5,10,12,2,11,9,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step264323 : Forces 13 101 13 [1,5,10,0,2,11,9,12,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step264324 : Forces 13 101 13 [1,5,10,0,2,11,9,0,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176368 : Forces 13 101 12 [1,5,10,0,2,11,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step264321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264323⟩, True.intro⟩, step264324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264325 : Forces 13 101 13 [1,5,10,0,2,0,9,11,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264326 : Forces 13 101 13 [1,5,10,12,2,0,9,11,8,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step354411 : Forces 13 101 14 [1,5,10,0,2,12,9,11,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step354412 : Forces 13 101 14 [1,5,10,13,2,12,9,11,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step354413 : Forces 13 101 14 [1,5,10,0,2,12,9,11,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264327 : Forces 13 101 13 [1,5,10,0,2,12,9,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step354411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264328 : Forces 13 101 13 [1,5,10,0,2,0,9,11,8,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step176369 : Forces 13 101 12 [1,5,10,0,2,0,9,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step264325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264326⟩, True.intro⟩, step264327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176370 : Forces 13 101 12 [1,5,10,0,2,0,9,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109577 : Forces 13 101 11 [1,5,10,0,2,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step176366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176367⟩, True.intro⟩, step176368⟩, True.intro⟩, step176369⟩, True.intro⟩, step176370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176371 : Forces 13 101 12 [1,5,0,10,2,0,9,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step176372 : Forces 13 101 12 [1,5,11,10,2,0,9,0,8,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step406583 : Forces 13 101 15 [1,5,0,10,2,11,9,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406584 : Forces 13 101 15 [1,5,14,10,2,11,9,0,8,0,4,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step406585 : Forces 13 101 15 [1,5,0,10,2,11,9,14,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step406586 : Forces 13 101 15 [1,5,0,10,2,11,9,0,8,14,4,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step354414 : Forces 13 101 14 [1,5,0,10,2,11,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step406583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406585⟩, True.intro⟩, step406586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264329 : Forces 13 101 13 [1,5,0,10,2,11,9,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354414
  decide +kernel

theorem step176373 : Forces 13 101 12 [1,5,0,10,2,11,9,0,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264329
  decide +kernel

theorem step354415 : Forces 13 101 14 [1,5,0,10,2,0,9,11,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354416 : Forces 13 101 14 [1,5,13,10,2,0,9,11,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step406587 : Forces 13 101 15 [1,5,0,10,2,13,9,11,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406588 : Forces 13 101 15 [1,5,14,10,2,13,9,11,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step406589 : Forces 13 101 15 [1,5,0,10,2,13,9,11,8,14,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step354417 : Forces 13 101 14 [1,5,0,10,2,13,9,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step406587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354418 : Forces 13 101 14 [1,5,0,10,2,0,9,11,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264330 : Forces 13 101 13 [1,5,0,10,2,0,9,11,8,0,4,3] [] Required := by
  refine splitGap ?_ step354415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354416⟩, True.intro⟩, True.intro⟩, step354417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176374 : Forces 13 101 12 [1,5,0,10,2,0,9,11,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264330
  decide +kernel

theorem step354419 : Forces 13 101 14 [1,5,0,10,2,0,9,0,8,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step354420 : Forces 13 101 14 [1,5,13,10,2,0,9,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354421 : Forces 13 101 14 [1,5,0,10,2,13,9,0,8,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step406590 : Forces 13 101 15 [1,5,0,10,2,0,9,13,8,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step406591 : Forces 13 101 15 [1,5,14,10,2,0,9,13,8,11,4,3] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step406592 : Forces 13 101 15 [1,5,0,10,2,14,9,13,8,11,4,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step354422 : Forces 13 101 14 [1,5,0,10,2,0,9,13,8,11,4,3] [] Required := by
  refine splitGap ?_ step406590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406591⟩, True.intro⟩, True.intro⟩, step406592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264331 : Forces 13 101 13 [1,5,0,10,2,0,9,0,8,11,4,3] [] Required := by
  refine splitGap ?_ step354419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354420⟩, True.intro⟩, True.intro⟩, step354421⟩, True.intro⟩, step354422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176375 : Forces 13 101 12 [1,5,0,10,2,0,9,0,8,11,4,3] [] Required := by
  refine advance 3 5 ?_ step264331
  decide +kernel

theorem step109578 : Forces 13 101 11 [1,5,0,10,2,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step176371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176372⟩, True.intro⟩, True.intro⟩, step176373⟩, True.intro⟩, step176374⟩, True.intro⟩, step176375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176376 : Forces 13 101 12 [1,5,0,0,2,10,9,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354423 : Forces 13 101 14 [1,5,11,0,2,10,9,0,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354424 : Forces 13 101 14 [1,5,11,13,2,10,9,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step354425 : Forces 13 101 14 [1,5,11,0,2,10,9,13,8,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step354426 : Forces 13 101 14 [1,5,11,0,2,10,9,0,8,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step264332 : Forces 13 101 13 [1,5,11,0,2,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step354423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354425⟩, True.intro⟩, step354426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176377 : Forces 13 101 12 [1,5,11,0,2,10,9,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264332
  decide +kernel

theorem step406593 : Forces 13 101 15 [1,5,0,11,2,10,9,0,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406594 : Forces 13 101 15 [1,5,14,11,2,10,9,0,8,0,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step406595 : Forces 13 101 15 [1,5,0,11,2,10,9,14,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step406596 : Forces 13 101 15 [1,5,0,11,2,10,9,0,8,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354427 : Forces 13 101 14 [1,5,0,11,2,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step406593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406595⟩, True.intro⟩, step406596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264333 : Forces 13 101 13 [1,5,0,11,2,10,9,0,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step354427
  decide +kernel

theorem step176378 : Forces 13 101 12 [1,5,0,11,2,10,9,0,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264333
  decide +kernel

theorem step176379 : Forces 13 101 12 [1,5,0,0,2,10,9,11,8,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step176380 : Forces 13 101 12 [1,5,0,0,2,10,9,0,8,11,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step109579 : Forces 13 101 11 [1,5,0,0,2,10,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step176376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176377⟩, step176378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176379⟩, True.intro⟩, step176380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176381 : Forces 13 101 12 [1,5,0,0,2,0,9,10,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step264334 : Forces 13 101 13 [1,5,11,0,2,0,9,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264335 : Forces 13 101 13 [1,5,11,12,2,0,9,10,8,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x64c52452904483143188)] ?_
  decide +kernel

theorem step354428 : Forces 13 101 14 [1,5,11,0,2,12,9,10,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step354429 : Forces 13 101 14 [1,5,11,13,2,12,9,10,8,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step354430 : Forces 13 101 14 [1,5,11,0,2,12,9,10,8,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step264336 : Forces 13 101 13 [1,5,11,0,2,12,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step354428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264337 : Forces 13 101 13 [1,5,11,0,2,0,9,10,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176382 : Forces 13 101 12 [1,5,11,0,2,0,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step264334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264335⟩, True.intro⟩, step264336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264338 : Forces 13 101 13 [1,5,0,11,2,0,9,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step264339 : Forces 13 101 13 [1,5,12,11,2,0,9,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264340 : Forces 13 101 13 [1,5,0,11,2,12,9,10,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264341 : Forces 13 101 13 [1,5,0,11,2,0,9,10,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176383 : Forces 13 101 12 [1,5,0,11,2,0,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step264338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264339⟩, True.intro⟩, True.intro⟩, step264340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264342 : Forces 13 101 13 [1,5,0,0,2,11,9,10,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step264343 : Forces 13 101 13 [1,5,12,0,2,11,9,10,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step264344 : Forces 13 101 13 [1,5,0,12,2,11,9,10,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264345 : Forces 13 101 13 [1,5,0,0,2,11,9,10,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176384 : Forces 13 101 12 [1,5,0,0,2,11,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step264342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264343⟩, step264344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176385 : Forces 13 101 12 [1,5,0,0,2,0,9,10,8,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109580 : Forces 13 101 11 [1,5,0,0,2,0,9,10,8,0,4,3] [] Required := by
  refine splitGap ?_ step176381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176382⟩, step176383⟩, True.intro⟩, step176384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176386 : Forces 13 101 12 [1,5,0,0,2,0,9,0,8,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176387 : Forces 13 101 12 [1,5,11,0,2,0,9,0,8,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step264346 : Forces 13 101 13 [1,5,0,11,2,0,9,0,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step264347 : Forces 13 101 13 [1,5,12,11,2,0,9,0,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264348 : Forces 13 101 13 [1,5,0,11,2,12,9,0,8,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step433238 : Forces 13 101 16 [1,5,0,11,2,0,9,12,8,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step433239 : Forces 13 101 16 [1,5,15,11,2,0,9,12,8,10,4,3] [] Required := by
  refine collision 0 5 7 11 34 ?_
  decide +kernel

theorem step433240 : Forces 13 101 16 [1,5,0,11,2,15,9,12,8,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step406597 : Forces 13 101 15 [1,5,0,11,2,0,9,12,8,10,4,3] [] Required := by
  refine splitGap ?_ step433238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433239⟩, True.intro⟩, True.intro⟩, step433240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354431 : Forces 13 101 14 [1,5,0,11,2,0,9,12,8,10,4,3] [] Required := by
  refine advance 9 11 ?_ step406597
  decide +kernel

theorem step264349 : Forces 13 101 13 [1,5,0,11,2,0,9,12,8,10,4,3] [] Required := by
  refine advance 3 5 ?_ step354431
  decide +kernel

theorem step176388 : Forces 13 101 12 [1,5,0,11,2,0,9,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step264346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264347⟩, True.intro⟩, True.intro⟩, step264348⟩, True.intro⟩, step264349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176389 : Forces 13 101 12 [1,5,0,0,2,11,9,0,8,10,4,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step264350 : Forces 13 101 13 [1,5,0,0,2,0,9,11,8,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step264351 : Forces 13 101 13 [1,5,12,0,2,0,9,11,8,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step264352 : Forces 13 101 13 [1,5,0,12,2,0,9,11,8,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step264353 : Forces 13 101 13 [1,5,0,0,2,12,9,11,8,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step176390 : Forces 13 101 12 [1,5,0,0,2,0,9,11,8,10,4,3] [] Required := by
  refine splitGap ?_ step264350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264351⟩, step264352⟩, True.intro⟩, step264353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109581 : Forces 13 101 11 [1,5,0,0,2,0,9,0,8,10,4,3] [] Required := by
  refine splitGap ?_ step176386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176387⟩, step176388⟩, True.intro⟩, step176389⟩, True.intro⟩, step176390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57373 : Forces 13 101 10 [1,5,0,0,2,0,9,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step109576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109577⟩, step109578⟩, True.intro⟩, step109579⟩, True.intro⟩, step109580⟩, True.intro⟩, step109581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109582 : Forces 13 101 11 [1,5,0,0,2,0,0,9,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step176391 : Forces 13 101 12 [1,5,10,0,2,0,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step176392 : Forces 13 101 12 [1,5,10,11,2,0,0,9,8,0,4,3] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step264354 : Forces 13 101 13 [1,5,10,0,2,11,0,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264355 : Forces 13 101 13 [1,5,10,12,2,11,0,9,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step406598 : Forces 13 101 15 [1,5,10,0,2,11,12,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406599 : Forces 13 101 15 [1,5,10,14,2,11,12,9,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step406600 : Forces 13 101 15 [1,5,10,0,2,11,12,9,8,14,4,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step354432 : Forces 13 101 14 [1,5,10,0,2,11,12,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step406598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264356 : Forces 13 101 13 [1,5,10,0,2,11,12,9,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354432
  decide +kernel

theorem step264357 : Forces 13 101 13 [1,5,10,0,2,11,0,9,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176393 : Forces 13 101 12 [1,5,10,0,2,11,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step264354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264355⟩, True.intro⟩, True.intro⟩, step264356⟩, True.intro⟩, True.intro⟩, step264357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264358 : Forces 13 101 13 [1,5,10,0,2,0,11,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264359 : Forces 13 101 13 [1,5,10,12,2,0,11,9,8,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step354433 : Forces 13 101 14 [1,5,10,0,2,12,11,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step354434 : Forces 13 101 14 [1,5,10,13,2,12,11,9,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step354435 : Forces 13 101 14 [1,5,10,0,2,12,11,9,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264360 : Forces 13 101 13 [1,5,10,0,2,12,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step354433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264361 : Forces 13 101 13 [1,5,10,0,2,0,11,9,8,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176394 : Forces 13 101 12 [1,5,10,0,2,0,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step264358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264359⟩, True.intro⟩, step264360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176395 : Forces 13 101 12 [1,5,10,0,2,0,0,9,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109583 : Forces 13 101 11 [1,5,10,0,2,0,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step176391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176392⟩, True.intro⟩, step176393⟩, step176394⟩, True.intro⟩, True.intro⟩, step176395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176396 : Forces 13 101 12 [1,5,0,10,2,0,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step176397 : Forces 13 101 12 [1,5,11,10,2,0,0,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step176398 : Forces 13 101 12 [1,5,0,10,2,11,0,9,8,0,4,3] [] Required := by
  refine priced 10006 [(313,p 0xc98a48c520b92730939441c834618830c2),(625,p 0xc98a48c520990730839439c834518828c2),(937,p 0xa52839ce)] ?_
  decide +kernel

theorem step354436 : Forces 13 101 14 [1,5,0,10,2,0,11,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step354437 : Forces 13 101 14 [1,5,13,10,2,0,11,9,8,0,4,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step354438 : Forces 13 101 14 [1,5,0,10,2,13,11,9,8,0,4,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354439 : Forces 13 101 14 [1,5,0,10,2,0,11,9,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264362 : Forces 13 101 13 [1,5,0,10,2,0,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step354436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354437⟩, True.intro⟩, True.intro⟩, step354438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176399 : Forces 13 101 12 [1,5,0,10,2,0,11,9,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step264362
  decide +kernel

theorem step176400 : Forces 13 101 12 [1,5,0,10,2,0,0,9,8,11,4,3] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step109584 : Forces 13 101 11 [1,5,0,10,2,0,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step176396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176397⟩, True.intro⟩, True.intro⟩, step176398⟩, step176399⟩, True.intro⟩, True.intro⟩, step176400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176401 : Forces 13 101 12 [1,5,0,0,2,10,0,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step176402 : Forces 13 101 12 [1,5,11,0,2,10,0,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step406601 : Forces 13 101 15 [1,5,0,11,2,10,0,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step406602 : Forces 13 101 15 [1,5,14,11,2,10,0,9,8,0,4,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step406603 : Forces 13 101 15 [1,5,0,11,2,10,14,9,8,0,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step433241 : Forces 13 101 16 [1,5,0,11,2,10,0,9,8,14,4,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433242 : Forces 13 101 16 [1,5,15,11,2,10,0,9,8,14,4,3] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step433243 : Forces 13 101 16 [1,5,0,11,2,10,15,9,8,14,4,3] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step406604 : Forces 13 101 15 [1,5,0,11,2,10,0,9,8,14,4,3] [] Required := by
  refine splitGap ?_ step433241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354440 : Forces 13 101 14 [1,5,0,11,2,10,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step406601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406603⟩, True.intro⟩, True.intro⟩, step406604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264363 : Forces 13 101 13 [1,5,0,11,2,10,0,9,8,0,4,3] [] Required := by
  refine advance 3 5 ?_ step354440
  decide +kernel

theorem step176403 : Forces 13 101 12 [1,5,0,11,2,10,0,9,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264363
  decide +kernel

theorem step354441 : Forces 13 101 14 [1,5,0,0,2,10,11,9,8,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406605 : Forces 13 101 15 [1,5,13,0,2,10,11,9,8,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406606 : Forces 13 101 15 [1,5,13,14,2,10,11,9,8,0,4,3] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step406607 : Forces 13 101 15 [1,5,13,0,2,10,11,9,8,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354442 : Forces 13 101 14 [1,5,13,0,2,10,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step406605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354443 : Forces 13 101 14 [1,5,0,13,2,10,11,9,8,0,4,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step354444 : Forces 13 101 14 [1,5,0,0,2,10,11,9,8,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264364 : Forces 13 101 13 [1,5,0,0,2,10,11,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step354441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354442⟩, step354443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176404 : Forces 13 101 12 [1,5,0,0,2,10,11,9,8,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264364
  decide +kernel

theorem step354445 : Forces 13 101 14 [1,5,0,0,2,10,0,9,8,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354446 : Forces 13 101 14 [1,5,13,0,2,10,0,9,8,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354447 : Forces 13 101 14 [1,5,0,13,2,10,0,9,8,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354448 : Forces 13 101 14 [1,5,0,0,2,10,13,9,8,11,4,3] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step264365 : Forces 13 101 13 [1,5,0,0,2,10,0,9,8,11,4,3] [] Required := by
  refine splitGap ?_ step354445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354446⟩, step354447⟩, True.intro⟩, True.intro⟩, step354448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176405 : Forces 13 101 12 [1,5,0,0,2,10,0,9,8,11,4,3] [] Required := by
  refine advance 4 6 ?_ step264365
  decide +kernel

theorem step109585 : Forces 13 101 11 [1,5,0,0,2,10,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step176401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176402⟩, step176403⟩, True.intro⟩, True.intro⟩, step176404⟩, True.intro⟩, True.intro⟩, step176405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176406 : Forces 13 101 12 [1,5,0,0,2,0,10,9,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step176407 : Forces 13 101 12 [1,5,11,0,2,0,10,9,8,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step264366 : Forces 13 101 13 [1,5,0,11,2,0,10,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step264367 : Forces 13 101 13 [1,5,12,11,2,0,10,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264368 : Forces 13 101 13 [1,5,0,11,2,12,10,9,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264369 : Forces 13 101 13 [1,5,0,11,2,0,10,9,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176408 : Forces 13 101 12 [1,5,0,11,2,0,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step264366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264367⟩, True.intro⟩, True.intro⟩, step264368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264370 : Forces 13 101 13 [1,5,0,0,2,11,10,9,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step264371 : Forces 13 101 13 [1,5,12,0,2,11,10,9,8,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264372 : Forces 13 101 13 [1,5,0,12,2,11,10,9,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step264373 : Forces 13 101 13 [1,5,0,0,2,11,10,9,8,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176409 : Forces 13 101 12 [1,5,0,0,2,11,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step264370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264371⟩, step264372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176410 : Forces 13 101 12 [1,5,0,0,2,0,10,9,8,11,4,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109586 : Forces 13 101 11 [1,5,0,0,2,0,10,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step176406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176407⟩, step176408⟩, True.intro⟩, step176409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109587 : Forces 13 101 11 [1,5,0,0,2,0,0,9,8,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step57374 : Forces 13 101 10 [1,5,0,0,2,0,0,9,8,0,4,3] [] Required := by
  refine splitGap ?_ step109582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109583⟩, step109584⟩, True.intro⟩, step109585⟩, step109586⟩, True.intro⟩, True.intro⟩, step109587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109588 : Forces 13 101 11 [1,5,0,0,2,0,0,0,8,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step109589 : Forces 13 101 11 [1,5,10,0,2,0,0,0,8,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step109590 : Forces 13 101 11 [1,5,0,10,2,0,0,0,8,9,4,3] [] Required := by
  refine priced 11 [(1,p 0x5d344731439882c518828c2),(2,p 0x44f34631418c6),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step109591 : Forces 13 101 11 [1,5,0,0,2,10,0,0,8,9,4,3] [] Required := by
  refine priced 10 [(2,p 0x4d11ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x111ce71618c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step176411 : Forces 13 101 12 [1,5,0,0,2,0,10,0,8,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176412 : Forces 13 101 12 [1,5,11,0,2,0,10,0,8,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step176413 : Forces 13 101 12 [1,5,0,11,2,0,10,0,8,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step176414 : Forces 13 101 12 [1,5,0,0,2,11,10,0,8,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step176415 : Forces 13 101 12 [1,5,0,0,2,0,10,11,8,9,4,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step109592 : Forces 13 101 11 [1,5,0,0,2,0,10,0,8,9,4,3] [] Required := by
  refine splitGap ?_ step176411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176412⟩, step176413⟩, True.intro⟩, step176414⟩, True.intro⟩, step176415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109593 : Forces 13 101 11 [1,5,0,0,2,0,0,10,8,9,4,3] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step57375 : Forces 13 101 10 [1,5,0,0,2,0,0,0,8,9,4,3] [] Required := by
  refine splitGap ?_ step109588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109589⟩, step109590⟩, True.intro⟩, step109591⟩, step109592⟩, step109593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
