import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58690 : Forces 13 101 10 [1,5,0,0,0,0,2,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step111091 : Forces 13 101 11 [1,5,9,0,0,0,2,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step111092 : Forces 13 101 11 [1,5,9,10,0,0,2,0,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step178368 : Forces 13 101 12 [1,5,9,0,10,0,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178369 : Forces 13 101 12 [1,5,9,11,10,0,2,0,8,0,3,4] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step266353 : Forces 13 101 13 [1,5,9,0,10,11,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266354 : Forces 13 101 13 [1,5,9,12,10,11,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step266355 : Forces 13 101 13 [1,5,9,0,10,11,2,12,8,0,3,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step266356 : Forces 13 101 13 [1,5,9,0,10,11,2,0,8,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step178370 : Forces 13 101 12 [1,5,9,0,10,11,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266355⟩, True.intro⟩, step266356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266357 : Forces 13 101 13 [1,5,9,0,10,0,2,11,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266358 : Forces 13 101 13 [1,5,9,12,10,0,2,11,8,0,3,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step266359 : Forces 13 101 13 [1,5,9,0,10,12,2,11,8,0,3,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step266360 : Forces 13 101 13 [1,5,9,0,10,0,2,11,8,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step178371 : Forces 13 101 12 [1,5,9,0,10,0,2,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step266357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266358⟩, True.intro⟩, step266359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178372 : Forces 13 101 12 [1,5,9,0,10,0,2,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111093 : Forces 13 101 11 [1,5,9,0,10,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178369⟩, True.intro⟩, step178370⟩, True.intro⟩, step178371⟩, True.intro⟩, step178372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178373 : Forces 13 101 12 [1,5,9,0,0,10,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step178374 : Forces 13 101 12 [1,5,9,11,0,10,2,0,8,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step356131 : Forces 13 101 14 [1,5,9,0,11,10,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444985 : Forces 13 101 17 [1,5,9,13,11,10,2,0,8,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444986 : Forces 13 101 17 [1,5,9,13,11,10,2,16,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step444987 : Forces 13 101 17 [1,5,9,13,11,10,2,0,8,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433614 : Forces 13 101 16 [1,5,9,13,11,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step444985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444986⟩, True.intro⟩, step444987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407429 : Forces 13 101 15 [1,5,9,13,11,10,2,0,8,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433614
  decide +kernel

theorem step356132 : Forces 13 101 14 [1,5,9,13,11,10,2,0,8,0,3,4] [] Required := by
  refine advance 1 3 ?_ step407429
  decide +kernel

theorem step356133 : Forces 13 101 14 [1,5,9,0,11,10,2,13,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356134 : Forces 13 101 14 [1,5,9,0,11,10,2,0,8,13,3,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step266361 : Forces 13 101 13 [1,5,9,0,11,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356133⟩, True.intro⟩, step356134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178375 : Forces 13 101 12 [1,5,9,0,11,10,2,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266361
  decide +kernel

theorem step178376 : Forces 13 101 12 [1,5,9,0,0,10,2,11,8,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x64b5247962106),(1,p 0x162108)] ?_
  decide +kernel

theorem step178377 : Forces 13 101 12 [1,5,9,0,0,10,2,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111094 : Forces 13 101 11 [1,5,9,0,0,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178374⟩, step178375⟩, True.intro⟩, True.intro⟩, step178376⟩, True.intro⟩, step178377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178378 : Forces 13 101 12 [1,5,9,0,0,0,2,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step178379 : Forces 13 101 12 [1,5,9,11,0,0,2,10,8,0,3,4] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step356135 : Forces 13 101 14 [1,5,9,0,11,0,2,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step444988 : Forces 13 101 17 [1,5,9,13,11,0,2,10,8,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step444989 : Forces 13 101 17 [1,5,9,13,11,16,2,10,8,0,3,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step444990 : Forces 13 101 17 [1,5,9,13,11,0,2,10,8,16,3,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step433615 : Forces 13 101 16 [1,5,9,13,11,0,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step444988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407430 : Forces 13 101 15 [1,5,9,13,11,0,2,10,8,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433615
  decide +kernel

theorem step356136 : Forces 13 101 14 [1,5,9,13,11,0,2,10,8,0,3,4] [] Required := by
  refine advance 1 3 ?_ step407430
  decide +kernel

theorem step356137 : Forces 13 101 14 [1,5,9,0,11,13,2,10,8,0,3,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step356138 : Forces 13 101 14 [1,5,9,0,11,0,2,10,8,13,3,4] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step266362 : Forces 13 101 13 [1,5,9,0,11,0,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step356135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356136⟩, True.intro⟩, step356137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178380 : Forces 13 101 12 [1,5,9,0,11,0,2,10,8,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266362
  decide +kernel

theorem step178381 : Forces 13 101 12 [1,5,9,0,0,11,2,10,8,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x64b5247962106),(1,p 0x162108)] ?_
  decide +kernel

theorem step178382 : Forces 13 101 12 [1,5,9,0,0,0,2,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step111095 : Forces 13 101 11 [1,5,9,0,0,0,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step178378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178379⟩, step178380⟩, step178381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111096 : Forces 13 101 11 [1,5,9,0,0,0,2,0,8,10,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c89e58a41842082102),(1,p 0x132507227962906)] ?_
  decide +kernel

theorem step58691 : Forces 13 101 10 [1,5,9,0,0,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step111091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111092⟩, step111093⟩, step111094⟩, True.intro⟩, step111095⟩, True.intro⟩, step111096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111097 : Forces 13 101 11 [1,5,0,9,0,0,2,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111098 : Forces 13 101 11 [1,5,10,9,0,0,2,0,8,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step178383 : Forces 13 101 12 [1,5,0,9,10,0,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266363 : Forces 13 101 13 [1,5,11,9,10,0,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266364 : Forces 13 101 13 [1,5,11,9,10,12,2,0,8,0,3,4] [] Required := by
  refine priced 10 [(2,p 0x325a924c941c420c)] ?_
  decide +kernel

theorem step266365 : Forces 13 101 13 [1,5,11,9,10,0,2,12,8,0,3,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step266366 : Forces 13 101 13 [1,5,11,9,10,0,2,0,8,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178384 : Forces 13 101 12 [1,5,11,9,10,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266364⟩, True.intro⟩, step266365⟩, True.intro⟩, step266366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266367 : Forces 13 101 13 [1,5,0,9,10,11,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266368 : Forces 13 101 13 [1,5,12,9,10,11,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step266369 : Forces 13 101 13 [1,5,0,9,10,11,2,12,8,0,3,4] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266370 : Forces 13 101 13 [1,5,0,9,10,11,2,0,8,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178385 : Forces 13 101 12 [1,5,0,9,10,11,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266369⟩, True.intro⟩, step266370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178386 : Forces 13 101 12 [1,5,0,9,10,0,2,11,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178387 : Forces 13 101 12 [1,5,0,9,10,0,2,0,8,11,3,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step111099 : Forces 13 101 11 [1,5,0,9,10,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178384⟩, True.intro⟩, True.intro⟩, step178385⟩, True.intro⟩, step178386⟩, True.intro⟩, step178387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178388 : Forces 13 101 12 [1,5,0,9,0,10,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step178389 : Forces 13 101 12 [1,5,11,9,0,10,2,0,8,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step356139 : Forces 13 101 14 [1,5,0,9,11,10,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356140 : Forces 13 101 14 [1,5,13,9,11,10,2,0,8,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step356141 : Forces 13 101 14 [1,5,0,9,11,10,2,13,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356142 : Forces 13 101 14 [1,5,0,9,11,10,2,0,8,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266371 : Forces 13 101 13 [1,5,0,9,11,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356141⟩, True.intro⟩, step356142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178390 : Forces 13 101 12 [1,5,0,9,11,10,2,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266371
  decide +kernel

theorem step407431 : Forces 13 101 15 [1,5,0,9,0,10,2,11,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407432 : Forces 13 101 15 [1,5,14,9,0,10,2,11,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step407433 : Forces 13 101 15 [1,5,0,9,14,10,2,11,8,0,3,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step407434 : Forces 13 101 15 [1,5,0,9,0,10,2,11,8,14,3,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step356143 : Forces 13 101 14 [1,5,0,9,0,10,2,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step407431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407432⟩, True.intro⟩, step407433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266372 : Forces 13 101 13 [1,5,0,9,0,10,2,11,8,0,3,4] [] Required := by
  refine advance 6 8 ?_ step356143
  decide +kernel

theorem step178391 : Forces 13 101 12 [1,5,0,9,0,10,2,11,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266372
  decide +kernel

theorem step178392 : Forces 13 101 12 [1,5,0,9,0,10,2,0,8,11,3,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e294824318818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step111100 : Forces 13 101 11 [1,5,0,9,0,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178389⟩, True.intro⟩, step178390⟩, True.intro⟩, True.intro⟩, step178391⟩, True.intro⟩, step178392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178393 : Forces 13 101 12 [1,5,0,9,0,0,2,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step178394 : Forces 13 101 12 [1,5,11,9,0,0,2,10,8,0,3,4] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step178395 : Forces 13 101 12 [1,5,0,9,11,0,2,10,8,0,3,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step407435 : Forces 13 101 15 [1,5,0,9,0,11,2,10,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407436 : Forces 13 101 15 [1,5,14,9,0,11,2,10,8,0,3,4] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step407437 : Forces 13 101 15 [1,5,0,9,14,11,2,10,8,0,3,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step407438 : Forces 13 101 15 [1,5,0,9,0,11,2,10,8,14,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step356144 : Forces 13 101 14 [1,5,0,9,0,11,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step407435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407436⟩, True.intro⟩, step407437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266373 : Forces 13 101 13 [1,5,0,9,0,11,2,10,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step356144
  decide +kernel

theorem step178396 : Forces 13 101 12 [1,5,0,9,0,11,2,10,8,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266373
  decide +kernel

theorem step178397 : Forces 13 101 12 [1,5,0,9,0,0,2,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step111101 : Forces 13 101 11 [1,5,0,9,0,0,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step178393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178394⟩, True.intro⟩, step178395⟩, step178396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111102 : Forces 13 101 11 [1,5,0,9,0,0,2,0,8,10,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step58692 : Forces 13 101 10 [1,5,0,9,0,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step111097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111098⟩, True.intro⟩, step111099⟩, step111100⟩, True.intro⟩, step111101⟩, True.intro⟩, step111102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111103 : Forces 13 101 11 [1,5,0,0,9,0,2,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178398 : Forces 13 101 12 [1,5,10,0,9,0,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step266374 : Forces 13 101 13 [1,5,10,11,9,0,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266375 : Forces 13 101 13 [1,5,10,11,9,12,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step266376 : Forces 13 101 13 [1,5,10,11,9,0,2,12,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step266377 : Forces 13 101 13 [1,5,10,11,9,0,2,0,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step178399 : Forces 13 101 12 [1,5,10,11,9,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266375⟩, True.intro⟩, step266376⟩, True.intro⟩, step266377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266378 : Forces 13 101 13 [1,5,10,0,9,11,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step266379 : Forces 13 101 13 [1,5,10,12,9,11,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step266380 : Forces 13 101 13 [1,5,10,0,9,11,2,12,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step266381 : Forces 13 101 13 [1,5,10,0,9,11,2,0,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step178400 : Forces 13 101 12 [1,5,10,0,9,11,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266380⟩, True.intro⟩, step266381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266382 : Forces 13 101 13 [1,5,10,0,9,0,2,11,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266383 : Forces 13 101 13 [1,5,10,12,9,0,2,11,8,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step266384 : Forces 13 101 13 [1,5,10,0,9,12,2,11,8,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step266385 : Forces 13 101 13 [1,5,10,0,9,0,2,11,8,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step178401 : Forces 13 101 12 [1,5,10,0,9,0,2,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step266382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266383⟩, True.intro⟩, step266384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178402 : Forces 13 101 12 [1,5,10,0,9,0,2,0,8,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111104 : Forces 13 101 11 [1,5,10,0,9,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178399⟩, True.intro⟩, step178400⟩, True.intro⟩, step178401⟩, True.intro⟩, step178402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178403 : Forces 13 101 12 [1,5,0,10,9,0,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266386 : Forces 13 101 13 [1,5,11,10,9,0,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step266387 : Forces 13 101 13 [1,5,11,10,9,12,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step356145 : Forces 13 101 14 [1,5,11,10,9,0,2,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step356146 : Forces 13 101 14 [1,5,11,10,9,13,2,12,8,0,3,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step356147 : Forces 13 101 14 [1,5,11,10,9,0,2,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step266388 : Forces 13 101 13 [1,5,11,10,9,0,2,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step356145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266389 : Forces 13 101 13 [1,5,11,10,9,0,2,0,8,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178404 : Forces 13 101 12 [1,5,11,10,9,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266387⟩, True.intro⟩, step266388⟩, True.intro⟩, step266389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266390 : Forces 13 101 13 [1,5,0,10,9,11,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266391 : Forces 13 101 13 [1,5,12,10,9,11,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step266392 : Forces 13 101 13 [1,5,0,10,9,11,2,12,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step266393 : Forces 13 101 13 [1,5,0,10,9,11,2,0,8,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step178405 : Forces 13 101 12 [1,5,0,10,9,11,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266392⟩, True.intro⟩, step266393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178406 : Forces 13 101 12 [1,5,0,10,9,0,2,11,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178407 : Forces 13 101 12 [1,5,0,10,9,0,2,0,8,11,3,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step111105 : Forces 13 101 11 [1,5,0,10,9,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178404⟩, True.intro⟩, True.intro⟩, step178405⟩, True.intro⟩, step178406⟩, True.intro⟩, step178407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178408 : Forces 13 101 12 [1,5,0,0,9,10,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356148 : Forces 13 101 14 [1,5,11,0,9,10,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407439 : Forces 13 101 15 [1,5,11,13,9,10,2,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407440 : Forces 13 101 15 [1,5,11,13,9,10,2,14,8,0,3,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step407441 : Forces 13 101 15 [1,5,11,13,9,10,2,0,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356149 : Forces 13 101 14 [1,5,11,13,9,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step407439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407440⟩, True.intro⟩, step407441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356150 : Forces 13 101 14 [1,5,11,0,9,10,2,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step356151 : Forces 13 101 14 [1,5,11,0,9,10,2,0,8,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266394 : Forces 13 101 13 [1,5,11,0,9,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356150⟩, True.intro⟩, step356151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178409 : Forces 13 101 12 [1,5,11,0,9,10,2,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266394
  decide +kernel

theorem step356152 : Forces 13 101 14 [1,5,0,11,9,10,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356153 : Forces 13 101 14 [1,5,13,11,9,10,2,0,8,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step356154 : Forces 13 101 14 [1,5,0,11,9,10,2,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step356155 : Forces 13 101 14 [1,5,0,11,9,10,2,0,8,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266395 : Forces 13 101 13 [1,5,0,11,9,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356154⟩, True.intro⟩, step356155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178410 : Forces 13 101 12 [1,5,0,11,9,10,2,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266395
  decide +kernel

theorem step178411 : Forces 13 101 12 [1,5,0,0,9,10,2,11,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step178412 : Forces 13 101 12 [1,5,0,0,9,10,2,0,8,11,3,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step111106 : Forces 13 101 11 [1,5,0,0,9,10,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178409⟩, step178410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178411⟩, True.intro⟩, step178412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178413 : Forces 13 101 12 [1,5,0,0,9,0,2,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356156 : Forces 13 101 14 [1,5,11,0,9,0,2,10,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407442 : Forces 13 101 15 [1,5,11,13,9,0,2,10,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407443 : Forces 13 101 15 [1,5,11,13,9,14,2,10,8,0,3,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step407444 : Forces 13 101 15 [1,5,11,13,9,0,2,10,8,14,3,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step356157 : Forces 13 101 14 [1,5,11,13,9,0,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step407442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407445 : Forces 13 101 15 [1,5,11,0,9,13,2,10,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407446 : Forces 13 101 15 [1,5,11,14,9,13,2,10,8,0,3,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step407447 : Forces 13 101 15 [1,5,11,0,9,13,2,10,8,14,3,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step356158 : Forces 13 101 14 [1,5,11,0,9,13,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step407445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356159 : Forces 13 101 14 [1,5,11,0,9,0,2,10,8,13,3,4] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step266396 : Forces 13 101 13 [1,5,11,0,9,0,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step356156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356157⟩, True.intro⟩, step356158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178414 : Forces 13 101 12 [1,5,11,0,9,0,2,10,8,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266396
  decide +kernel

theorem step178415 : Forces 13 101 12 [1,5,0,11,9,0,2,10,8,0,3,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step178416 : Forces 13 101 12 [1,5,0,0,9,11,2,10,8,0,3,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step178417 : Forces 13 101 12 [1,5,0,0,9,0,2,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step111107 : Forces 13 101 11 [1,5,0,0,9,0,2,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step178413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178414⟩, step178415⟩, True.intro⟩, step178416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111108 : Forces 13 101 11 [1,5,0,0,9,0,2,0,8,10,3,4] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58693 : Forces 13 101 10 [1,5,0,0,9,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step111103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111104⟩, step111105⟩, True.intro⟩, step111106⟩, True.intro⟩, step111107⟩, True.intro⟩, step111108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111109 : Forces 13 101 11 [1,5,0,0,0,9,2,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step266397 : Forces 13 101 13 [1,5,10,0,0,9,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step266398 : Forces 13 101 13 [1,5,10,12,0,9,2,0,8,0,3,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step356160 : Forces 13 101 14 [1,5,10,0,12,9,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356161 : Forces 13 101 14 [1,5,10,13,12,9,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step356162 : Forces 13 101 14 [1,5,10,0,12,9,2,13,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356163 : Forces 13 101 14 [1,5,10,0,12,9,2,0,8,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step266399 : Forces 13 101 13 [1,5,10,0,12,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356162⟩, True.intro⟩, step356163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266400 : Forces 13 101 13 [1,5,10,0,0,9,2,12,8,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step266401 : Forces 13 101 13 [1,5,10,0,0,9,2,0,8,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step178418 : Forces 13 101 12 [1,5,10,0,0,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266398⟩, step266399⟩, True.intro⟩, True.intro⟩, step266400⟩, True.intro⟩, step266401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111110 : Forces 13 101 11 [1,5,10,0,0,9,2,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step178418
  decide +kernel

theorem step266402 : Forces 13 101 13 [1,5,0,10,0,9,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step356164 : Forces 13 101 14 [1,5,12,10,0,9,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356165 : Forces 13 101 14 [1,5,12,10,13,9,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step407448 : Forces 13 101 15 [1,5,12,10,0,9,2,13,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step407449 : Forces 13 101 15 [1,5,12,10,14,9,2,13,8,0,3,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step407450 : Forces 13 101 15 [1,5,12,10,0,9,2,13,8,14,3,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step356166 : Forces 13 101 14 [1,5,12,10,0,9,2,13,8,0,3,4] [] Required := by
  refine splitGap ?_ step407448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356167 : Forces 13 101 14 [1,5,12,10,0,9,2,0,8,13,3,4] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step266403 : Forces 13 101 13 [1,5,12,10,0,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356165⟩, True.intro⟩, True.intro⟩, step356166⟩, True.intro⟩, step356167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356168 : Forces 13 101 14 [1,5,0,10,12,9,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356169 : Forces 13 101 14 [1,5,13,10,12,9,2,0,8,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step356170 : Forces 13 101 14 [1,5,0,10,12,9,2,13,8,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356171 : Forces 13 101 14 [1,5,0,10,12,9,2,0,8,13,3,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step266404 : Forces 13 101 13 [1,5,0,10,12,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356170⟩, True.intro⟩, step356171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356172 : Forces 13 101 14 [1,5,0,10,0,9,2,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356173 : Forces 13 101 14 [1,5,13,10,0,9,2,12,8,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356174 : Forces 13 101 14 [1,5,0,10,13,9,2,12,8,0,3,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step356175 : Forces 13 101 14 [1,5,0,10,0,9,2,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step266405 : Forces 13 101 13 [1,5,0,10,0,9,2,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step356172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356173⟩, True.intro⟩, step356174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266406 : Forces 13 101 13 [1,5,0,10,0,9,2,0,8,12,3,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e294824318818c2)] ?_
  decide +kernel

theorem step178419 : Forces 13 101 12 [1,5,0,10,0,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266403⟩, True.intro⟩, step266404⟩, True.intro⟩, True.intro⟩, step266405⟩, True.intro⟩, step266406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111111 : Forces 13 101 11 [1,5,0,10,0,9,2,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step178419
  decide +kernel

theorem step266407 : Forces 13 101 13 [1,5,0,0,10,9,2,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356176 : Forces 13 101 14 [1,5,12,0,10,9,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407451 : Forces 13 101 15 [1,5,12,13,10,9,2,0,8,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407452 : Forces 13 101 15 [1,5,12,13,10,9,2,14,8,0,3,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step407453 : Forces 13 101 15 [1,5,12,13,10,9,2,0,8,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356177 : Forces 13 101 14 [1,5,12,13,10,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step407451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407452⟩, True.intro⟩, step407453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356178 : Forces 13 101 14 [1,5,12,0,10,9,2,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step356179 : Forces 13 101 14 [1,5,12,0,10,9,2,0,8,13,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step266408 : Forces 13 101 13 [1,5,12,0,10,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356178⟩, True.intro⟩, step356179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356180 : Forces 13 101 14 [1,5,0,12,10,9,2,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356181 : Forces 13 101 14 [1,5,13,12,10,9,2,0,8,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step356182 : Forces 13 101 14 [1,5,0,12,10,9,2,13,8,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step356183 : Forces 13 101 14 [1,5,0,12,10,9,2,0,8,13,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step266409 : Forces 13 101 13 [1,5,0,12,10,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step356180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356182⟩, True.intro⟩, step356183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356184 : Forces 13 101 14 [1,5,0,0,10,9,2,12,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step356185 : Forces 13 101 14 [1,5,13,0,10,9,2,12,8,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step356186 : Forces 13 101 14 [1,5,0,13,10,9,2,12,8,0,3,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step356187 : Forces 13 101 14 [1,5,0,0,10,9,2,12,8,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step266410 : Forces 13 101 13 [1,5,0,0,10,9,2,12,8,0,3,4] [] Required := by
  refine splitGap ?_ step356184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356185⟩, step356186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266411 : Forces 13 101 13 [1,5,0,0,10,9,2,0,8,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step178420 : Forces 13 101 12 [1,5,0,0,10,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step266407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266408⟩, step266409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266410⟩, True.intro⟩, step266411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111112 : Forces 13 101 11 [1,5,0,0,10,9,2,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step178420
  decide +kernel

theorem step111113 : Forces 13 101 11 [1,5,0,0,0,9,2,10,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x325a923cb24418820c2),(1,p 0x325a923cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step111114 : Forces 13 101 11 [1,5,0,0,0,9,2,0,8,10,3,4] [] Required := by
  refine priced 10000 [(1333,p 0x4c941c420c3cd24418820c2),(667,p 0x4c941c420c3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step58694 : Forces 13 101 10 [1,5,0,0,0,9,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step111109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111110⟩, step111111⟩, step111112⟩, True.intro⟩, True.intro⟩, step111113⟩, True.intro⟩, step111114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111115 : Forces 13 101 11 [1,5,0,0,0,0,2,9,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step111116 : Forces 13 101 11 [1,5,10,0,0,0,2,9,8,0,3,4] [] Required := by
  refine priced 10004 [(667,p 0x19314918a40c51c9a278a41852082902),(2000,p 0xa5287962108),(1333,p 0x162108)] ?_
  decide +kernel

theorem step266412 : Forces 13 101 13 [1,5,0,10,0,0,2,9,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step266413 : Forces 13 101 13 [1,5,12,10,0,0,2,9,8,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step266414 : Forces 13 101 13 [1,5,0,10,12,0,2,9,8,0,3,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c931441882c518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step266415 : Forces 13 101 13 [1,5,0,10,0,12,2,9,8,0,3,4] [] Required := by
  refine priced 10001 [(513,p 0x64c524629031472641482c518828c2),(769,p 0x192d491e294824418820c2),(769,p 0x529418c6)] ?_
  decide +kernel

theorem step266416 : Forces 13 101 13 [1,5,0,10,0,0,2,9,8,12,3,4] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step178421 : Forces 13 101 12 [1,5,0,10,0,0,2,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step266412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266413⟩, True.intro⟩, step266414⟩, step266415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111117 : Forces 13 101 11 [1,5,0,10,0,0,2,9,8,0,3,4] [] Required := by
  refine advance 6 8 ?_ step178421
  decide +kernel

theorem step111118 : Forces 13 101 11 [1,5,0,0,10,0,2,9,8,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c992628f2c518828c2),(834,p 0x1cc61218c6),(833,p 0x1218c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step111119 : Forces 13 101 11 [1,5,0,0,0,10,2,9,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x325a923cb24418820c2),(1,p 0x325a923cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step111120 : Forces 13 101 11 [1,5,0,0,0,0,2,9,8,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step58695 : Forces 13 101 10 [1,5,0,0,0,0,2,9,8,0,3,4] [] Required := by
  refine splitGap ?_ step111115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111116⟩, step111117⟩, step111118⟩, step111119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58696 : Forces 13 101 10 [1,5,0,0,0,0,2,0,8,9,3,4] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step27084 : Forces 13 101 9 [1,5,0,0,0,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step58690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58691⟩, step58692⟩, step58693⟩, step58694⟩, True.intro⟩, step58695⟩, True.intro⟩, step58696⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
