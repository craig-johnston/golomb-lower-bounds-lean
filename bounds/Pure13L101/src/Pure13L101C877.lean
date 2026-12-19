import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32539 : Forces 13 101 9 [1,3,7,0,6,0,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step32540 : Forces 13 101 9 [1,3,7,8,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step32541 : Forces 13 101 9 [1,3,7,0,6,8,5,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x659659290714830941478e41872083902),(3,p 0x32aa64210)] ?_
  decide +kernel

theorem step32542 : Forces 13 101 9 [1,3,7,0,6,0,5,8,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x65964a4a0524e44831468a41852082902),(313,p 0x65954a4a04a4e44831458a41852082902),(312,p 0x65954a4a04a4e44831458a41842082102),(1875,p 0x195494a4318c)] ?_
  decide +kernel

theorem step69555 : Forces 13 101 10 [1,3,7,0,6,0,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step69556 : Forces 13 101 10 [1,3,7,9,6,0,5,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step69557 : Forces 13 101 10 [1,3,7,0,6,9,5,0,8,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a495290712830941478e41862083102),(1429,p 0x1954a5244210),(1428,p 0x64a5284210)] ?_
  decide +kernel

theorem step69558 : Forces 13 101 10 [1,3,7,0,6,0,5,9,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0xc94a5063182108),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step291299 : Forces 13 101 13 [1,3,7,0,6,0,5,0,8,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step291300 : Forces 13 101 13 [1,3,7,12,6,0,5,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step291301 : Forces 13 101 13 [1,3,7,0,6,12,5,0,8,9,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step291302 : Forces 13 101 13 [1,3,7,0,6,0,5,12,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step370267 : Forces 13 101 14 [1,3,7,0,6,0,5,0,8,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step370268 : Forces 13 101 14 [1,3,7,13,6,0,5,0,8,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step436612 : Forces 13 101 16 [1,3,7,0,6,13,5,0,8,9,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436613 : Forces 13 101 16 [1,3,7,15,6,13,5,0,8,9,12,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step436614 : Forces 13 101 16 [1,3,7,0,6,13,5,15,8,9,12,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step414726 : Forces 13 101 15 [1,3,7,0,6,13,5,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step436612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370269 : Forces 13 101 14 [1,3,7,0,6,13,5,0,8,9,12,2] [] Required := by
  refine advance 10 12 ?_ step414726
  decide +kernel

theorem step370270 : Forces 13 101 14 [1,3,7,0,6,0,5,13,8,9,12,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step291303 : Forces 13 101 13 [1,3,7,0,6,0,5,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step370267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370268⟩, True.intro⟩, step370269⟩, True.intro⟩, step370270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201037 : Forces 13 101 12 [1,3,7,0,6,0,5,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step291299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291300⟩, True.intro⟩, step291301⟩, True.intro⟩, step291302⟩, True.intro⟩, True.intro⟩, step291303⟩, True.intro⟩
  decide +kernel

theorem step126742 : Forces 13 101 11 [1,3,7,0,6,0,5,0,8,9,0,2] [] Required := by
  refine advance 0 3 ?_ step201037
  decide +kernel

theorem step69559 : Forces 13 101 10 [1,3,7,0,6,0,5,0,8,9,0,2] [] Required := by
  refine advance 1 3 ?_ step126742
  decide +kernel

theorem step69560 : Forces 13 101 10 [1,3,7,0,6,0,5,0,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32543 : Forces 13 101 9 [1,3,7,0,6,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step69555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69556⟩, True.intro⟩, step69557⟩, True.intro⟩, step69558⟩, True.intro⟩, step69559⟩, step69560⟩, True.intro⟩
  decide +kernel

theorem step69561 : Forces 13 101 10 [1,3,7,0,6,0,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step69562 : Forces 13 101 10 [1,3,7,9,6,0,5,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step69563 : Forces 13 101 10 [1,3,7,0,6,9,5,0,0,8,0,2] [] Required := by
  refine priced 9999 [(714,p 0x3262d4655290712830841478c41852082902),(357,p 0xc98b51544841c2908),(1429,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step291304 : Forces 13 101 13 [1,3,7,0,6,0,5,9,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step291305 : Forces 13 101 13 [1,3,7,12,6,0,5,9,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step370271 : Forces 13 101 14 [1,3,7,0,6,12,5,9,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step370272 : Forces 13 101 14 [1,3,7,13,6,12,5,9,0,8,0,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step370273 : Forces 13 101 14 [1,3,7,0,6,12,5,9,13,8,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step370274 : Forces 13 101 14 [1,3,7,0,6,12,5,9,0,8,13,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step291306 : Forces 13 101 13 [1,3,7,0,6,12,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step370271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370273⟩, True.intro⟩, step370274⟩, True.intro⟩
  decide +kernel

theorem step291307 : Forces 13 101 13 [1,3,7,0,6,0,5,9,12,8,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step291308 : Forces 13 101 13 [1,3,7,0,6,0,5,9,0,8,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step201038 : Forces 13 101 12 [1,3,7,0,6,0,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step291304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291305⟩, True.intro⟩, step291306⟩, True.intro⟩, True.intro⟩, step291307⟩, True.intro⟩, step291308⟩, True.intro⟩
  decide +kernel

theorem step126743 : Forces 13 101 11 [1,3,7,0,6,0,5,9,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step201038
  decide +kernel

theorem step69564 : Forces 13 101 10 [1,3,7,0,6,0,5,9,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step126743
  decide +kernel

theorem step291309 : Forces 13 101 13 [1,3,7,0,6,0,5,0,9,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step291310 : Forces 13 101 13 [1,3,7,12,6,0,5,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step291311 : Forces 13 101 13 [1,3,7,0,6,12,5,0,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step291312 : Forces 13 101 13 [1,3,7,0,6,0,5,12,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step370275 : Forces 13 101 14 [1,3,7,0,6,0,5,0,9,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step370276 : Forces 13 101 14 [1,3,7,13,6,0,5,0,9,8,12,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step436615 : Forces 13 101 16 [1,3,7,0,6,13,5,0,9,8,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436616 : Forces 13 101 16 [1,3,7,15,6,13,5,0,9,8,12,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step436617 : Forces 13 101 16 [1,3,7,0,6,13,5,15,9,8,12,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step414727 : Forces 13 101 15 [1,3,7,0,6,13,5,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step436615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370277 : Forces 13 101 14 [1,3,7,0,6,13,5,0,9,8,12,2] [] Required := by
  refine advance 10 12 ?_ step414727
  decide +kernel

theorem step370278 : Forces 13 101 14 [1,3,7,0,6,0,5,13,9,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step291313 : Forces 13 101 13 [1,3,7,0,6,0,5,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step370275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370276⟩, True.intro⟩, step370277⟩, True.intro⟩, step370278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201039 : Forces 13 101 12 [1,3,7,0,6,0,5,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step291309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291310⟩, True.intro⟩, step291311⟩, True.intro⟩, step291312⟩, True.intro⟩, True.intro⟩, step291313⟩, True.intro⟩
  decide +kernel

theorem step126744 : Forces 13 101 11 [1,3,7,0,6,0,5,0,9,8,0,2] [] Required := by
  refine advance 0 3 ?_ step201039
  decide +kernel

theorem step69565 : Forces 13 101 10 [1,3,7,0,6,0,5,0,9,8,0,2] [] Required := by
  refine advance 1 3 ?_ step126744
  decide +kernel

theorem step69566 : Forces 13 101 10 [1,3,7,0,6,0,5,0,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32544 : Forces 13 101 9 [1,3,7,0,6,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step69561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69562⟩, True.intro⟩, step69563⟩, True.intro⟩, step69564⟩, step69565⟩, True.intro⟩, step69566⟩, True.intro⟩
  decide +kernel

theorem step32545 : Forces 13 101 9 [1,3,7,0,6,0,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14524 : Forces 13 101 8 [1,3,7,0,6,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32540⟩, True.intro⟩, step32541⟩, True.intro⟩, step32542⟩, step32543⟩, step32544⟩, step32545⟩, True.intro⟩
  decide +kernel

theorem step32546 : Forces 13 101 9 [1,3,0,7,6,0,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32547 : Forces 13 101 9 [1,3,8,7,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step32548 : Forces 13 101 9 [1,3,0,7,6,8,5,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step32549 : Forces 13 101 9 [1,3,0,7,6,0,5,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step69567 : Forces 13 101 10 [1,3,0,7,6,0,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69568 : Forces 13 101 10 [1,3,9,7,6,0,5,0,8,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step69569 : Forces 13 101 10 [1,3,0,7,6,9,5,0,8,0,0,2] [] Required := by
  refine priced 10000 [(351,p 0x32c98a499310714830a4144a083c718838c2),(526,p 0x1964c524a928388418420a2c518828c2),(1404,p 0x2e5294)] ?_
  decide +kernel

theorem step69570 : Forces 13 101 10 [1,3,0,7,6,0,5,9,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step126745 : Forces 13 101 11 [1,3,0,7,6,0,5,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126746 : Forces 13 101 11 [1,3,10,7,6,0,5,0,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step126747 : Forces 13 101 11 [1,3,0,7,6,10,5,0,8,9,0,2] [] Required := by
  refine priced 10000 [(222,p 0x19316a18b499310714830a4144a083c718838c2),(667,p 0xc98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step126748 : Forces 13 101 11 [1,3,0,7,6,0,5,10,8,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201040 : Forces 13 101 12 [1,3,0,7,6,0,5,0,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201041 : Forces 13 101 12 [1,3,11,7,6,0,5,0,8,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step201042 : Forces 13 101 12 [1,3,0,7,6,11,5,0,8,9,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step201043 : Forces 13 101 12 [1,3,0,7,6,0,5,11,8,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step126749 : Forces 13 101 11 [1,3,0,7,6,0,5,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step201040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201041⟩, True.intro⟩, True.intro⟩, step201042⟩, True.intro⟩, step201043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69571 : Forces 13 101 10 [1,3,0,7,6,0,5,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step126745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126746⟩, True.intro⟩, True.intro⟩, step126747⟩, True.intro⟩, step126748⟩, True.intro⟩, True.intro⟩, step126749⟩, True.intro⟩
  decide +kernel

theorem step126750 : Forces 13 101 11 [1,3,0,7,6,0,5,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126751 : Forces 13 101 11 [1,3,10,7,6,0,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step291314 : Forces 13 101 13 [1,3,0,7,6,10,5,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291315 : Forces 13 101 13 [1,3,12,7,6,10,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291316 : Forces 13 101 13 [1,3,0,7,6,10,5,12,8,0,9,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step291317 : Forces 13 101 13 [1,3,0,7,6,10,5,0,8,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step201044 : Forces 13 101 12 [1,3,0,7,6,10,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step291314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291316⟩, True.intro⟩, step291317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126752 : Forces 13 101 11 [1,3,0,7,6,10,5,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201044
  decide +kernel

theorem step126753 : Forces 13 101 11 [1,3,0,7,6,0,5,10,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step291318 : Forces 13 101 13 [1,3,0,7,6,0,5,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291319 : Forces 13 101 13 [1,3,12,7,6,0,5,0,8,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step291320 : Forces 13 101 13 [1,3,0,7,6,12,5,0,8,10,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step291321 : Forces 13 101 13 [1,3,0,7,6,0,5,12,8,10,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step201045 : Forces 13 101 12 [1,3,0,7,6,0,5,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step291318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291319⟩, True.intro⟩, True.intro⟩, step291320⟩, True.intro⟩, step291321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126754 : Forces 13 101 11 [1,3,0,7,6,0,5,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201045
  decide +kernel

theorem step69572 : Forces 13 101 10 [1,3,0,7,6,0,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step126750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126751⟩, True.intro⟩, True.intro⟩, step126752⟩, True.intro⟩, step126753⟩, True.intro⟩, step126754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32550 : Forces 13 101 9 [1,3,0,7,6,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step69567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69568⟩, True.intro⟩, True.intro⟩, step69569⟩, True.intro⟩, step69570⟩, True.intro⟩, step69571⟩, step69572⟩, True.intro⟩
  decide +kernel

theorem step69573 : Forces 13 101 10 [1,3,0,7,6,0,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69574 : Forces 13 101 10 [1,3,9,7,6,0,5,0,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step126755 : Forces 13 101 11 [1,3,0,7,6,9,5,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126756 : Forces 13 101 11 [1,3,10,7,6,9,5,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step126757 : Forces 13 101 11 [1,3,0,7,6,9,5,10,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step126758 : Forces 13 101 11 [1,3,0,7,6,9,5,0,10,8,0,2] [] Required := by
  refine priced 10000 [(222,p 0x19316a18b499310714830a4144a083c718838c2),(667,p 0xc98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step126759 : Forces 13 101 11 [1,3,0,7,6,9,5,0,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step69575 : Forces 13 101 10 [1,3,0,7,6,9,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step126755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126757⟩, step126758⟩, True.intro⟩, step126759⟩, True.intro⟩
  decide +kernel

theorem step126760 : Forces 13 101 11 [1,3,0,7,6,0,5,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126761 : Forces 13 101 11 [1,3,10,7,6,0,5,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step126762 : Forces 13 101 11 [1,3,0,7,6,10,5,9,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step126763 : Forces 13 101 11 [1,3,0,7,6,0,5,9,10,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201046 : Forces 13 101 12 [1,3,0,7,6,0,5,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201047 : Forces 13 101 12 [1,3,11,7,6,0,5,9,0,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step201048 : Forces 13 101 12 [1,3,0,7,6,11,5,9,0,8,10,2] [] Required := by
  refine priced 49 [(1,p 0x326250312714930a4944a483c618830c2),(4,p 0x64a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step201049 : Forces 13 101 12 [1,3,0,7,6,0,5,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step126764 : Forces 13 101 11 [1,3,0,7,6,0,5,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step201046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201047⟩, True.intro⟩, True.intro⟩, step201048⟩, True.intro⟩, True.intro⟩, step201049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69576 : Forces 13 101 10 [1,3,0,7,6,0,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step126760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126761⟩, True.intro⟩, True.intro⟩, step126762⟩, True.intro⟩, True.intro⟩, step126763⟩, True.intro⟩, step126764⟩, True.intro⟩
  decide +kernel

theorem step126765 : Forces 13 101 11 [1,3,0,7,6,0,5,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126766 : Forces 13 101 11 [1,3,10,7,6,0,5,0,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step126767 : Forces 13 101 11 [1,3,0,7,6,10,5,0,9,8,0,2] [] Required := by
  refine priced 42 [(1,p 0x19316a18b499310714830a4144a083c718838c2),(3,p 0xc98b50c5a4a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step126768 : Forces 13 101 11 [1,3,0,7,6,0,5,10,9,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201050 : Forces 13 101 12 [1,3,0,7,6,0,5,0,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201051 : Forces 13 101 12 [1,3,11,7,6,0,5,0,9,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step201052 : Forces 13 101 12 [1,3,0,7,6,11,5,0,9,8,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step201053 : Forces 13 101 12 [1,3,0,7,6,0,5,11,9,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step126769 : Forces 13 101 11 [1,3,0,7,6,0,5,0,9,8,10,2] [] Required := by
  refine splitGap ?_ step201050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201051⟩, True.intro⟩, True.intro⟩, step201052⟩, True.intro⟩, step201053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69577 : Forces 13 101 10 [1,3,0,7,6,0,5,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step126765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126766⟩, True.intro⟩, True.intro⟩, step126767⟩, True.intro⟩, step126768⟩, True.intro⟩, True.intro⟩, step126769⟩, True.intro⟩
  decide +kernel

theorem step126770 : Forces 13 101 11 [1,3,0,7,6,0,5,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126771 : Forces 13 101 11 [1,3,10,7,6,0,5,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step291322 : Forces 13 101 13 [1,3,0,7,6,10,5,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step291323 : Forces 13 101 13 [1,3,12,7,6,10,5,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291324 : Forces 13 101 13 [1,3,0,7,6,10,5,12,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step414728 : Forces 13 101 15 [1,3,0,7,6,10,5,0,12,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414729 : Forces 13 101 15 [1,3,14,7,6,10,5,0,12,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414730 : Forces 13 101 15 [1,3,0,7,6,10,5,14,12,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step370279 : Forces 13 101 14 [1,3,0,7,6,10,5,0,12,8,9,2] [] Required := by
  refine splitGap ?_ step414728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291325 : Forces 13 101 13 [1,3,0,7,6,10,5,0,12,8,9,2] [] Required := by
  refine advance 3 5 ?_ step370279
  decide +kernel

theorem step201054 : Forces 13 101 12 [1,3,0,7,6,10,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step291322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291324⟩, step291325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126772 : Forces 13 101 11 [1,3,0,7,6,10,5,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201054
  decide +kernel

theorem step291326 : Forces 13 101 13 [1,3,0,7,6,0,5,10,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291327 : Forces 13 101 13 [1,3,12,7,6,0,5,10,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291328 : Forces 13 101 13 [1,3,0,7,6,12,5,10,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291329 : Forces 13 101 13 [1,3,0,7,6,0,5,10,12,8,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step201055 : Forces 13 101 12 [1,3,0,7,6,0,5,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step291326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291327⟩, True.intro⟩, True.intro⟩, step291328⟩, True.intro⟩, True.intro⟩, step291329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126773 : Forces 13 101 11 [1,3,0,7,6,0,5,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201055
  decide +kernel

theorem step291330 : Forces 13 101 13 [1,3,0,7,6,0,5,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291331 : Forces 13 101 13 [1,3,12,7,6,0,5,0,10,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291332 : Forces 13 101 13 [1,3,0,7,6,12,5,0,10,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291333 : Forces 13 101 13 [1,3,0,7,6,0,5,12,10,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201056 : Forces 13 101 12 [1,3,0,7,6,0,5,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step291330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291331⟩, True.intro⟩, True.intro⟩, step291332⟩, True.intro⟩, step291333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126774 : Forces 13 101 11 [1,3,0,7,6,0,5,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201056
  decide +kernel

theorem step69578 : Forces 13 101 10 [1,3,0,7,6,0,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step126770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126771⟩, True.intro⟩, True.intro⟩, step126772⟩, True.intro⟩, step126773⟩, step126774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32551 : Forces 13 101 9 [1,3,0,7,6,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step69573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69574⟩, True.intro⟩, True.intro⟩, step69575⟩, True.intro⟩, step69576⟩, step69577⟩, True.intro⟩, step69578⟩, True.intro⟩
  decide +kernel

theorem step69579 : Forces 13 101 10 [1,3,0,7,6,0,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69580 : Forces 13 101 10 [1,3,9,7,6,0,5,0,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step201057 : Forces 13 101 12 [1,3,0,7,6,9,5,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201058 : Forces 13 101 12 [1,3,11,7,6,9,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201059 : Forces 13 101 12 [1,3,0,7,6,9,5,11,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940949c4a4c2c518828c2),(1,p 0x2a4a52),(1,p 0x5294)] ?_
  decide +kernel

theorem step291334 : Forces 13 101 13 [1,3,0,7,6,9,5,0,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291335 : Forces 13 101 13 [1,3,12,7,6,9,5,0,11,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step291336 : Forces 13 101 13 [1,3,0,7,6,9,5,12,11,0,8,2] [] Required := by
  refine priced 9997 [(370,p 0x19314918a40a51c528c3c718838c2),(741,p 0x32529224418820c2),(2963,p 0x5294)] ?_
  decide +kernel

theorem step291337 : Forces 13 101 13 [1,3,0,7,6,9,5,0,11,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step201060 : Forces 13 101 12 [1,3,0,7,6,9,5,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step291334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291336⟩, True.intro⟩, step291337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291338 : Forces 13 101 13 [1,3,0,7,6,9,5,0,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step291339 : Forces 13 101 13 [1,3,12,7,6,9,5,0,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step291340 : Forces 13 101 13 [1,3,0,7,6,9,5,12,0,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x64a4a04a4e2c518828c2),(2,p 0x4a52)] ?_
  decide +kernel

theorem step445995 : Forces 13 101 17 [1,3,0,7,6,9,5,0,12,11,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step445996 : Forces 13 101 17 [1,3,16,7,6,9,5,0,12,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step445997 : Forces 13 101 17 [1,3,0,7,6,9,5,16,12,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step436618 : Forces 13 101 16 [1,3,0,7,6,9,5,0,12,11,8,2] [] Required := by
  refine splitGap ?_ step445995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414731 : Forces 13 101 15 [1,3,0,7,6,9,5,0,12,11,8,2] [] Required := by
  refine advance 4 6 ?_ step436618
  decide +kernel

theorem step370280 : Forces 13 101 14 [1,3,0,7,6,9,5,0,12,11,8,2] [] Required := by
  refine advance 5 7 ?_ step414731
  decide +kernel

theorem step291341 : Forces 13 101 13 [1,3,0,7,6,9,5,0,12,11,8,2] [] Required := by
  refine advance 3 5 ?_ step370280
  decide +kernel

theorem step201061 : Forces 13 101 12 [1,3,0,7,6,9,5,0,0,11,8,2] [] Required := by
  refine splitGap ?_ step291338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291340⟩, step291341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126775 : Forces 13 101 11 [1,3,0,7,6,9,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step201057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201059⟩, step201060⟩, step201061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69581 : Forces 13 101 10 [1,3,0,7,6,9,5,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126775
  decide +kernel

theorem step201062 : Forces 13 101 12 [1,3,0,7,6,0,5,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201063 : Forces 13 101 12 [1,3,11,7,6,0,5,9,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step291342 : Forces 13 101 13 [1,3,0,7,6,11,5,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291343 : Forces 13 101 13 [1,3,12,7,6,11,5,9,0,0,8,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step291344 : Forces 13 101 13 [1,3,0,7,6,11,5,9,12,0,8,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a48c520528e34618830c2),(770,p 0x64c52452902c518828c2),(2051,p 0x5294)] ?_
  decide +kernel

theorem step291345 : Forces 13 101 13 [1,3,0,7,6,11,5,9,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step201064 : Forces 13 101 12 [1,3,0,7,6,11,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step291342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291344⟩, step291345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291346 : Forces 13 101 13 [1,3,0,7,6,0,5,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291347 : Forces 13 101 13 [1,3,12,7,6,0,5,9,11,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step291348 : Forces 13 101 13 [1,3,0,7,6,12,5,9,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step291349 : Forces 13 101 13 [1,3,0,7,6,0,5,9,11,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step201065 : Forces 13 101 12 [1,3,0,7,6,0,5,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step291346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291347⟩, True.intro⟩, True.intro⟩, step291348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291350 : Forces 13 101 13 [1,3,0,7,6,0,5,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291351 : Forces 13 101 13 [1,3,12,7,6,0,5,9,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step436619 : Forces 13 101 16 [1,3,0,7,6,12,5,9,0,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436620 : Forces 13 101 16 [1,3,15,7,6,12,5,9,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step436621 : Forces 13 101 16 [1,3,0,7,6,12,5,9,15,11,8,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step414732 : Forces 13 101 15 [1,3,0,7,6,12,5,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step436619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370281 : Forces 13 101 14 [1,3,0,7,6,12,5,9,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step414732
  decide +kernel

theorem step291352 : Forces 13 101 13 [1,3,0,7,6,12,5,9,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step370281
  decide +kernel

theorem step291353 : Forces 13 101 13 [1,3,0,7,6,0,5,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step201066 : Forces 13 101 12 [1,3,0,7,6,0,5,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step291350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291351⟩, True.intro⟩, True.intro⟩, step291352⟩, True.intro⟩, True.intro⟩, step291353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126776 : Forces 13 101 11 [1,3,0,7,6,0,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step201062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201063⟩, True.intro⟩, True.intro⟩, step201064⟩, True.intro⟩, True.intro⟩, step201065⟩, step201066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69582 : Forces 13 101 10 [1,3,0,7,6,0,5,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126776
  decide +kernel

theorem step201067 : Forces 13 101 12 [1,3,0,7,6,0,5,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201068 : Forces 13 101 12 [1,3,11,7,6,0,5,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step291354 : Forces 13 101 13 [1,3,0,7,6,11,5,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291355 : Forces 13 101 13 [1,3,12,7,6,11,5,0,9,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step291356 : Forces 13 101 13 [1,3,0,7,6,11,5,12,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step291357 : Forces 13 101 13 [1,3,0,7,6,11,5,0,9,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step201069 : Forces 13 101 12 [1,3,0,7,6,11,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step291354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291356⟩, True.intro⟩, step291357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291358 : Forces 13 101 13 [1,3,0,7,6,0,5,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291359 : Forces 13 101 13 [1,3,12,7,6,0,5,11,9,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step291360 : Forces 13 101 13 [1,3,0,7,6,12,5,11,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step291361 : Forces 13 101 13 [1,3,0,7,6,0,5,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step201070 : Forces 13 101 12 [1,3,0,7,6,0,5,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step291358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291359⟩, True.intro⟩, True.intro⟩, step291360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291362 : Forces 13 101 13 [1,3,0,7,6,0,5,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291363 : Forces 13 101 13 [1,3,12,7,6,0,5,0,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step291364 : Forces 13 101 13 [1,3,0,7,6,12,5,0,9,11,8,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step291365 : Forces 13 101 13 [1,3,0,7,6,0,5,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step201071 : Forces 13 101 12 [1,3,0,7,6,0,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step291362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291363⟩, True.intro⟩, True.intro⟩, step291364⟩, True.intro⟩, step291365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126777 : Forces 13 101 11 [1,3,0,7,6,0,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step201067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201068⟩, True.intro⟩, True.intro⟩, step201069⟩, True.intro⟩, step201070⟩, True.intro⟩, step201071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69583 : Forces 13 101 10 [1,3,0,7,6,0,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126777
  decide +kernel

theorem step201072 : Forces 13 101 12 [1,3,0,7,6,0,5,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201073 : Forces 13 101 12 [1,3,11,7,6,0,5,0,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step201074 : Forces 13 101 12 [1,3,0,7,6,11,5,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step291366 : Forces 13 101 13 [1,3,0,7,6,0,5,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291367 : Forces 13 101 13 [1,3,12,7,6,0,5,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291368 : Forces 13 101 13 [1,3,0,7,6,12,5,11,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step414733 : Forces 13 101 15 [1,3,0,7,6,0,5,11,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step414734 : Forces 13 101 15 [1,3,14,7,6,0,5,11,12,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414735 : Forces 13 101 15 [1,3,0,7,6,14,5,11,12,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step370282 : Forces 13 101 14 [1,3,0,7,6,0,5,11,12,9,8,2] [] Required := by
  refine splitGap ?_ step414733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414734⟩, True.intro⟩, True.intro⟩, step414735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291369 : Forces 13 101 13 [1,3,0,7,6,0,5,11,12,9,8,2] [] Required := by
  refine advance 3 5 ?_ step370282
  decide +kernel

theorem step201075 : Forces 13 101 12 [1,3,0,7,6,0,5,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step291366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291367⟩, True.intro⟩, True.intro⟩, step291368⟩, True.intro⟩, True.intro⟩, step291369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291370 : Forces 13 101 13 [1,3,0,7,6,0,5,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291371 : Forces 13 101 13 [1,3,12,7,6,0,5,0,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step291372 : Forces 13 101 13 [1,3,0,7,6,12,5,0,11,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291373 : Forces 13 101 13 [1,3,0,7,6,0,5,12,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201076 : Forces 13 101 12 [1,3,0,7,6,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step291370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291371⟩, True.intro⟩, True.intro⟩, step291372⟩, True.intro⟩, step291373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126778 : Forces 13 101 11 [1,3,0,7,6,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step201072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201073⟩, True.intro⟩, True.intro⟩, step201074⟩, True.intro⟩, step201075⟩, step201076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69584 : Forces 13 101 10 [1,3,0,7,6,0,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126778
  decide +kernel

theorem step32552 : Forces 13 101 9 [1,3,0,7,6,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step69579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69580⟩, True.intro⟩, True.intro⟩, step69581⟩, True.intro⟩, step69582⟩, step69583⟩, step69584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14525 : Forces 13 101 8 [1,3,0,7,6,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32547⟩, True.intro⟩, True.intro⟩, step32548⟩, True.intro⟩, step32549⟩, step32550⟩, step32551⟩, step32552⟩, True.intro⟩
  decide +kernel

end Pure13L101
