import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33237 : Forces 13 101 9 [1,3,0,0,7,0,6,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71388 : Forces 13 101 10 [1,3,8,0,7,0,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step71389 : Forces 13 101 10 [1,3,8,9,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step129505 : Forces 13 101 11 [1,3,8,0,7,9,6,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step129506 : Forces 13 101 11 [1,3,8,10,7,9,6,0,5,0,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step129507 : Forces 13 101 11 [1,3,8,0,7,9,6,10,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129508 : Forces 13 101 11 [1,3,8,0,7,9,6,0,5,10,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step129509 : Forces 13 101 11 [1,3,8,0,7,9,6,0,5,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71390 : Forces 13 101 10 [1,3,8,0,7,9,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129507⟩, True.intro⟩, step129508⟩, step129509⟩, True.intro⟩
  decide +kernel

theorem step71391 : Forces 13 101 10 [1,3,8,0,7,0,6,9,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step129510 : Forces 13 101 11 [1,3,8,0,7,0,6,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step129511 : Forces 13 101 11 [1,3,8,10,7,0,6,0,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step372889 : Forces 13 101 14 [1,3,8,0,7,10,6,0,5,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372890 : Forces 13 101 14 [1,3,8,13,7,10,6,0,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step372891 : Forces 13 101 14 [1,3,8,0,7,10,6,13,5,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x19316a18b48c5a068a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step372892 : Forces 13 101 14 [1,3,8,0,7,10,6,0,5,9,13,2] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step295249 : Forces 13 101 13 [1,3,8,0,7,10,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step372889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372891⟩, True.intro⟩, True.intro⟩, step372892⟩, True.intro⟩
  decide +kernel

theorem step204366 : Forces 13 101 12 [1,3,8,0,7,10,6,0,5,9,0,2] [] Required := by
  refine advance 0 3 ?_ step295249
  decide +kernel

theorem step129512 : Forces 13 101 11 [1,3,8,0,7,10,6,0,5,9,0,2] [] Required := by
  refine advance 1 3 ?_ step204366
  decide +kernel

theorem step129513 : Forces 13 101 11 [1,3,8,0,7,0,6,10,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step129514 : Forces 13 101 11 [1,3,8,0,7,0,6,0,5,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step71392 : Forces 13 101 10 [1,3,8,0,7,0,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129511⟩, True.intro⟩, step129512⟩, True.intro⟩, step129513⟩, True.intro⟩, True.intro⟩, step129514⟩, True.intro⟩
  decide +kernel

theorem step71393 : Forces 13 101 10 [1,3,8,0,7,0,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33238 : Forces 13 101 9 [1,3,8,0,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71389⟩, True.intro⟩, step71390⟩, True.intro⟩, step71391⟩, True.intro⟩, step71392⟩, step71393⟩, True.intro⟩
  decide +kernel

theorem step71394 : Forces 13 101 10 [1,3,0,8,7,0,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step71395 : Forces 13 101 10 [1,3,9,8,7,0,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step71396 : Forces 13 101 10 [1,3,0,8,7,9,6,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step71397 : Forces 13 101 10 [1,3,0,8,7,0,6,9,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step129515 : Forces 13 101 11 [1,3,0,8,7,0,6,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129516 : Forces 13 101 11 [1,3,10,8,7,0,6,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step204367 : Forces 13 101 12 [1,3,0,8,7,10,6,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204368 : Forces 13 101 12 [1,3,11,8,7,10,6,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step204369 : Forces 13 101 12 [1,3,0,8,7,10,6,11,5,9,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step204370 : Forces 13 101 12 [1,3,0,8,7,10,6,0,5,9,11,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step129517 : Forces 13 101 11 [1,3,0,8,7,10,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step204367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204369⟩, True.intro⟩, True.intro⟩, step204370⟩, True.intro⟩
  decide +kernel

theorem step129518 : Forces 13 101 11 [1,3,0,8,7,0,6,10,5,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step204371 : Forces 13 101 12 [1,3,0,8,7,0,6,0,5,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204372 : Forces 13 101 12 [1,3,11,8,7,0,6,0,5,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step204373 : Forces 13 101 12 [1,3,0,8,7,11,6,0,5,9,10,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step204374 : Forces 13 101 12 [1,3,0,8,7,0,6,11,5,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129519 : Forces 13 101 11 [1,3,0,8,7,0,6,0,5,9,10,2] [] Required := by
  refine splitGap ?_ step204371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204372⟩, True.intro⟩, True.intro⟩, step204373⟩, True.intro⟩, step204374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71398 : Forces 13 101 10 [1,3,0,8,7,0,6,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129516⟩, True.intro⟩, True.intro⟩, step129517⟩, True.intro⟩, step129518⟩, True.intro⟩, True.intro⟩, step129519⟩, True.intro⟩
  decide +kernel

theorem step129520 : Forces 13 101 11 [1,3,0,8,7,0,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129521 : Forces 13 101 11 [1,3,10,8,7,0,6,0,5,0,9,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a493250722398a),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step295250 : Forces 13 101 13 [1,3,0,8,7,10,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295251 : Forces 13 101 13 [1,3,12,8,7,10,6,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295252 : Forces 13 101 13 [1,3,0,8,7,10,6,12,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295253 : Forces 13 101 13 [1,3,0,8,7,10,6,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step204375 : Forces 13 101 12 [1,3,0,8,7,10,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step295250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295252⟩, True.intro⟩, step295253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129522 : Forces 13 101 11 [1,3,0,8,7,10,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204375
  decide +kernel

theorem step129523 : Forces 13 101 11 [1,3,0,8,7,0,6,10,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129524 : Forces 13 101 11 [1,3,0,8,7,0,6,0,5,10,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step71399 : Forces 13 101 10 [1,3,0,8,7,0,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129521⟩, True.intro⟩, True.intro⟩, step129522⟩, True.intro⟩, step129523⟩, True.intro⟩, step129524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33239 : Forces 13 101 9 [1,3,0,8,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71395⟩, True.intro⟩, True.intro⟩, step71396⟩, True.intro⟩, step71397⟩, True.intro⟩, step71398⟩, step71399⟩, True.intro⟩
  decide +kernel

theorem step71400 : Forces 13 101 10 [1,3,0,0,7,8,6,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step129525 : Forces 13 101 11 [1,3,9,0,7,8,6,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step129526 : Forces 13 101 11 [1,3,9,10,7,8,6,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step129527 : Forces 13 101 11 [1,3,9,0,7,8,6,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129528 : Forces 13 101 11 [1,3,9,0,7,8,6,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step129529 : Forces 13 101 11 [1,3,9,0,7,8,6,0,5,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71401 : Forces 13 101 10 [1,3,9,0,7,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129527⟩, True.intro⟩, step129528⟩, step129529⟩, True.intro⟩
  decide +kernel

theorem step129530 : Forces 13 101 11 [1,3,0,9,7,8,6,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129531 : Forces 13 101 11 [1,3,10,9,7,8,6,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step129532 : Forces 13 101 11 [1,3,0,9,7,8,6,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129533 : Forces 13 101 11 [1,3,0,9,7,8,6,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step204376 : Forces 13 101 12 [1,3,0,9,7,8,6,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204377 : Forces 13 101 12 [1,3,11,9,7,8,6,0,5,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step204378 : Forces 13 101 12 [1,3,0,9,7,8,6,11,5,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204379 : Forces 13 101 12 [1,3,0,9,7,8,6,0,5,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step129534 : Forces 13 101 11 [1,3,0,9,7,8,6,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204378⟩, True.intro⟩, step204379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71402 : Forces 13 101 10 [1,3,0,9,7,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129532⟩, True.intro⟩, step129533⟩, step129534⟩, True.intro⟩
  decide +kernel

theorem step71403 : Forces 13 101 10 [1,3,0,0,7,8,6,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71404 : Forces 13 101 10 [1,3,0,0,7,8,6,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step129535 : Forces 13 101 11 [1,3,0,0,7,8,6,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step129536 : Forces 13 101 11 [1,3,10,0,7,8,6,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step295254 : Forces 13 101 13 [1,3,0,10,7,8,6,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295255 : Forces 13 101 13 [1,3,12,10,7,8,6,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step295256 : Forces 13 101 13 [1,3,0,10,7,8,6,12,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step295257 : Forces 13 101 13 [1,3,0,10,7,8,6,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step204380 : Forces 13 101 12 [1,3,0,10,7,8,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step295254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295256⟩, True.intro⟩, step295257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129537 : Forces 13 101 11 [1,3,0,10,7,8,6,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204380
  decide +kernel

theorem step129538 : Forces 13 101 11 [1,3,0,0,7,8,6,10,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129539 : Forces 13 101 11 [1,3,0,0,7,8,6,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71405 : Forces 13 101 10 [1,3,0,0,7,8,6,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129536⟩, step129537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129538⟩, True.intro⟩, step129539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33240 : Forces 13 101 9 [1,3,0,0,7,8,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71401⟩, step71402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71403⟩, True.intro⟩, step71404⟩, step71405⟩, True.intro⟩
  decide +kernel

theorem step33241 : Forces 13 101 9 [1,3,0,0,7,0,6,8,5,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step71406 : Forces 13 101 10 [1,3,0,0,7,0,6,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71407 : Forces 13 101 10 [1,3,9,0,7,0,6,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step129540 : Forces 13 101 11 [1,3,0,9,7,0,6,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129541 : Forces 13 101 11 [1,3,10,9,7,0,6,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step129542 : Forces 13 101 11 [1,3,0,9,7,10,6,0,5,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step129543 : Forces 13 101 11 [1,3,0,9,7,0,6,10,5,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step204381 : Forces 13 101 12 [1,3,0,9,7,0,6,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204382 : Forces 13 101 12 [1,3,11,9,7,0,6,0,5,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step204383 : Forces 13 101 12 [1,3,0,9,7,11,6,0,5,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204384 : Forces 13 101 12 [1,3,0,9,7,0,6,11,5,8,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step129544 : Forces 13 101 11 [1,3,0,9,7,0,6,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step204381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204382⟩, True.intro⟩, True.intro⟩, step204383⟩, True.intro⟩, step204384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71408 : Forces 13 101 10 [1,3,0,9,7,0,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129541⟩, True.intro⟩, True.intro⟩, step129542⟩, True.intro⟩, step129543⟩, True.intro⟩, True.intro⟩, step129544⟩, True.intro⟩
  decide +kernel

theorem step129545 : Forces 13 101 11 [1,3,0,0,7,9,6,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129546 : Forces 13 101 11 [1,3,10,0,7,9,6,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step204385 : Forces 13 101 12 [1,3,0,10,7,9,6,0,5,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204386 : Forces 13 101 12 [1,3,11,10,7,9,6,0,5,8,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step204387 : Forces 13 101 12 [1,3,0,10,7,9,6,11,5,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204388 : Forces 13 101 12 [1,3,0,10,7,9,6,0,5,8,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step129547 : Forces 13 101 11 [1,3,0,10,7,9,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step204385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204387⟩, True.intro⟩, True.intro⟩, step204388⟩, True.intro⟩
  decide +kernel

theorem step129548 : Forces 13 101 11 [1,3,0,0,7,9,6,10,5,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step204389 : Forces 13 101 12 [1,3,0,0,7,9,6,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step204390 : Forces 13 101 12 [1,3,11,0,7,9,6,0,5,8,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step204391 : Forces 13 101 12 [1,3,0,11,7,9,6,0,5,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step204392 : Forces 13 101 12 [1,3,0,0,7,9,6,11,5,8,10,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step129549 : Forces 13 101 11 [1,3,0,0,7,9,6,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step204389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204390⟩, step204391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71409 : Forces 13 101 10 [1,3,0,0,7,9,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129546⟩, step129547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129548⟩, True.intro⟩, True.intro⟩, step129549⟩, True.intro⟩
  decide +kernel

theorem step71410 : Forces 13 101 10 [1,3,0,0,7,0,6,9,5,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step129550 : Forces 13 101 11 [1,3,0,0,7,0,6,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step129551 : Forces 13 101 11 [1,3,10,0,7,0,6,0,5,8,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step129552 : Forces 13 101 11 [1,3,0,10,7,0,6,0,5,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step129553 : Forces 13 101 11 [1,3,0,0,7,10,6,0,5,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step129554 : Forces 13 101 11 [1,3,0,0,7,0,6,10,5,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step71411 : Forces 13 101 10 [1,3,0,0,7,0,6,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step129550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129551⟩, step129552⟩, True.intro⟩, step129553⟩, True.intro⟩, step129554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33242 : Forces 13 101 9 [1,3,0,0,7,0,6,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step71406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71407⟩, step71408⟩, True.intro⟩, step71409⟩, True.intro⟩, step71410⟩, True.intro⟩, True.intro⟩, step71411⟩, True.intro⟩
  decide +kernel

theorem step71412 : Forces 13 101 10 [1,3,0,0,7,0,6,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204393 : Forces 13 101 12 [1,3,9,0,7,0,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step204394 : Forces 13 101 12 [1,3,9,11,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step415996 : Forces 13 101 15 [1,3,9,0,7,11,6,0,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437077 : Forces 13 101 16 [1,3,9,14,7,11,6,0,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437078 : Forces 13 101 16 [1,3,9,14,7,11,6,15,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step437079 : Forces 13 101 16 [1,3,9,14,7,11,6,0,5,15,8,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step415997 : Forces 13 101 15 [1,3,9,14,7,11,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step437077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437078⟩, True.intro⟩, step437079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437080 : Forces 13 101 16 [1,3,9,0,7,11,6,14,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437081 : Forces 13 101 16 [1,3,9,15,7,11,6,14,5,0,8,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step437082 : Forces 13 101 16 [1,3,9,0,7,11,6,14,5,15,8,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step415998 : Forces 13 101 15 [1,3,9,0,7,11,6,14,5,0,8,2] [] Required := by
  refine splitGap ?_ step437080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415999 : Forces 13 101 15 [1,3,9,0,7,11,6,0,5,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step372893 : Forces 13 101 14 [1,3,9,0,7,11,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step415996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415998⟩, True.intro⟩, step415999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295258 : Forces 13 101 13 [1,3,9,0,7,11,6,0,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step372893
  decide +kernel

theorem step204395 : Forces 13 101 12 [1,3,9,0,7,11,6,0,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step295258
  decide +kernel

theorem step416000 : Forces 13 101 15 [1,3,9,0,7,0,6,11,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step437083 : Forces 13 101 16 [1,3,9,14,7,0,6,11,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step437084 : Forces 13 101 16 [1,3,9,14,7,15,6,11,5,0,8,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step437085 : Forces 13 101 16 [1,3,9,14,7,0,6,11,5,15,8,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step416001 : Forces 13 101 15 [1,3,9,14,7,0,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step437083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437086 : Forces 13 101 16 [1,3,9,0,7,14,6,11,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437087 : Forces 13 101 16 [1,3,9,15,7,14,6,11,5,0,8,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step437088 : Forces 13 101 16 [1,3,9,0,7,14,6,11,5,15,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step416002 : Forces 13 101 15 [1,3,9,0,7,14,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step437086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416003 : Forces 13 101 15 [1,3,9,0,7,0,6,11,5,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step372894 : Forces 13 101 14 [1,3,9,0,7,0,6,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step416000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416001⟩, True.intro⟩, step416002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295259 : Forces 13 101 13 [1,3,9,0,7,0,6,11,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step372894
  decide +kernel

theorem step204396 : Forces 13 101 12 [1,3,9,0,7,0,6,11,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step295259
  decide +kernel

theorem step416004 : Forces 13 101 15 [1,3,9,0,7,0,6,0,5,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step416005 : Forces 13 101 15 [1,3,9,14,7,0,6,0,5,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step416006 : Forces 13 101 15 [1,3,9,0,7,14,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step416007 : Forces 13 101 15 [1,3,9,0,7,0,6,14,5,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step372895 : Forces 13 101 14 [1,3,9,0,7,0,6,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step416004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416005⟩, True.intro⟩, step416006⟩, True.intro⟩, step416007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295260 : Forces 13 101 13 [1,3,9,0,7,0,6,0,5,11,8,2] [] Required := by
  refine advance 0 3 ?_ step372895
  decide +kernel

theorem step204397 : Forces 13 101 12 [1,3,9,0,7,0,6,0,5,11,8,2] [] Required := by
  refine advance 1 3 ?_ step295260
  decide +kernel

theorem step129555 : Forces 13 101 11 [1,3,9,0,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204394⟩, True.intro⟩, step204395⟩, True.intro⟩, step204396⟩, True.intro⟩, step204397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71413 : Forces 13 101 10 [1,3,9,0,7,0,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129555
  decide +kernel

theorem step204398 : Forces 13 101 12 [1,3,0,9,7,0,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204399 : Forces 13 101 12 [1,3,11,9,7,0,6,0,5,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step295261 : Forces 13 101 13 [1,3,0,9,7,11,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295262 : Forces 13 101 13 [1,3,12,9,7,11,6,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step295263 : Forces 13 101 13 [1,3,0,9,7,11,6,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295264 : Forces 13 101 13 [1,3,0,9,7,11,6,0,5,12,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step204400 : Forces 13 101 12 [1,3,0,9,7,11,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295263⟩, True.intro⟩, step295264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204401 : Forces 13 101 12 [1,3,0,9,7,0,6,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204402 : Forces 13 101 12 [1,3,0,9,7,0,6,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129556 : Forces 13 101 11 [1,3,0,9,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204399⟩, True.intro⟩, True.intro⟩, step204400⟩, True.intro⟩, step204401⟩, True.intro⟩, step204402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71414 : Forces 13 101 10 [1,3,0,9,7,0,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129556
  decide +kernel

theorem step204403 : Forces 13 101 12 [1,3,0,0,7,9,6,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step204404 : Forces 13 101 12 [1,3,11,0,7,9,6,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step295265 : Forces 13 101 13 [1,3,0,11,7,9,6,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295266 : Forces 13 101 13 [1,3,12,11,7,9,6,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step295267 : Forces 13 101 13 [1,3,0,11,7,9,6,12,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step295268 : Forces 13 101 13 [1,3,0,11,7,9,6,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step204405 : Forces 13 101 12 [1,3,0,11,7,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295267⟩, True.intro⟩, step295268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204406 : Forces 13 101 12 [1,3,0,0,7,9,6,11,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204407 : Forces 13 101 12 [1,3,0,0,7,9,6,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129557 : Forces 13 101 11 [1,3,0,0,7,9,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204404⟩, step204405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204406⟩, True.intro⟩, step204407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71415 : Forces 13 101 10 [1,3,0,0,7,9,6,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129557
  decide +kernel

theorem step204408 : Forces 13 101 12 [1,3,0,0,7,0,6,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204409 : Forces 13 101 12 [1,3,11,0,7,0,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295269 : Forces 13 101 13 [1,3,0,11,7,0,6,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295270 : Forces 13 101 13 [1,3,12,11,7,0,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step295271 : Forces 13 101 13 [1,3,0,11,7,12,6,9,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step295272 : Forces 13 101 13 [1,3,0,11,7,0,6,9,5,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step204410 : Forces 13 101 12 [1,3,0,11,7,0,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295270⟩, True.intro⟩, True.intro⟩, step295271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295273 : Forces 13 101 13 [1,3,0,0,7,11,6,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295274 : Forces 13 101 13 [1,3,12,0,7,11,6,9,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step295275 : Forces 13 101 13 [1,3,0,12,7,11,6,9,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step295276 : Forces 13 101 13 [1,3,0,0,7,11,6,9,5,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step204411 : Forces 13 101 12 [1,3,0,0,7,11,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295274⟩, step295275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204412 : Forces 13 101 12 [1,3,0,0,7,0,6,9,5,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step129558 : Forces 13 101 11 [1,3,0,0,7,0,6,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step204408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204409⟩, step204410⟩, True.intro⟩, step204411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71416 : Forces 13 101 10 [1,3,0,0,7,0,6,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129558
  decide +kernel

theorem step204413 : Forces 13 101 12 [1,3,0,0,7,0,6,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204414 : Forces 13 101 12 [1,3,11,0,7,0,6,0,5,9,8,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step295277 : Forces 13 101 13 [1,3,0,11,7,0,6,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step295278 : Forces 13 101 13 [1,3,12,11,7,0,6,0,5,9,8,2] [] Required := by
  refine priced 10001 [(1429,p 0x1525071e398a),(1428,p 0x1121071e318a)] ?_
  decide +kernel

theorem step295279 : Forces 13 101 13 [1,3,0,11,7,12,6,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step295280 : Forces 13 101 13 [1,3,0,11,7,0,6,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204415 : Forces 13 101 12 [1,3,0,11,7,0,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step295277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295278⟩, True.intro⟩, True.intro⟩, step295279⟩, True.intro⟩, step295280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204416 : Forces 13 101 12 [1,3,0,0,7,11,6,0,5,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step204417 : Forces 13 101 12 [1,3,0,0,7,0,6,11,5,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129559 : Forces 13 101 11 [1,3,0,0,7,0,6,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step204413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204414⟩, step204415⟩, True.intro⟩, step204416⟩, True.intro⟩, step204417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71417 : Forces 13 101 10 [1,3,0,0,7,0,6,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129559
  decide +kernel

theorem step33243 : Forces 13 101 9 [1,3,0,0,7,0,6,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71413⟩, step71414⟩, True.intro⟩, step71415⟩, True.intro⟩, step71416⟩, True.intro⟩, step71417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14670 : Forces 13 101 8 [1,3,0,0,7,0,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33238⟩, step33239⟩, True.intro⟩, step33240⟩, True.intro⟩, step33241⟩, True.intro⟩, step33242⟩, step33243⟩, True.intro⟩
  decide +kernel

end Pure13L101
