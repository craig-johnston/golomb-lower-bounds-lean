import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33265 : Forces 13 101 9 [1,3,0,0,0,0,6,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step129630 : Forces 13 101 11 [1,3,8,0,0,0,6,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step129631 : Forces 13 101 11 [1,3,8,10,0,0,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c52499283913c52902946),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step372900 : Forces 13 101 14 [1,3,8,0,10,0,6,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step416023 : Forces 13 101 15 [1,3,8,13,10,0,6,0,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step416024 : Forces 13 101 15 [1,3,8,13,10,14,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step416025 : Forces 13 101 15 [1,3,8,13,10,0,6,14,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step416026 : Forces 13 101 15 [1,3,8,13,10,0,6,0,5,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step372901 : Forces 13 101 14 [1,3,8,13,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step416023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416024⟩, True.intro⟩, step416025⟩, True.intro⟩, step416026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416027 : Forces 13 101 15 [1,3,8,0,10,13,6,0,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437092 : Forces 13 101 16 [1,3,8,14,10,13,6,0,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437093 : Forces 13 101 16 [1,3,8,14,10,13,6,15,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step437094 : Forces 13 101 16 [1,3,8,14,10,13,6,0,5,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step416028 : Forces 13 101 15 [1,3,8,14,10,13,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step437092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437093⟩, True.intro⟩, step437094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416029 : Forces 13 101 15 [1,3,8,0,10,13,6,14,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step416030 : Forces 13 101 15 [1,3,8,0,10,13,6,0,5,14,7,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step372902 : Forces 13 101 14 [1,3,8,0,10,13,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step416027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416029⟩, True.intro⟩, step416030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416031 : Forces 13 101 15 [1,3,8,0,10,0,6,13,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step416032 : Forces 13 101 15 [1,3,8,14,10,0,6,13,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step416033 : Forces 13 101 15 [1,3,8,0,10,14,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step416034 : Forces 13 101 15 [1,3,8,0,10,0,6,13,5,14,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step372903 : Forces 13 101 14 [1,3,8,0,10,0,6,13,5,0,7,2] [] Required := by
  refine splitGap ?_ step416031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416032⟩, True.intro⟩, step416033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372904 : Forces 13 101 14 [1,3,8,0,10,0,6,0,5,13,7,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102)] ?_
  decide +kernel

theorem step295336 : Forces 13 101 13 [1,3,8,0,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step372900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372901⟩, True.intro⟩, step372902⟩, True.intro⟩, step372903⟩, True.intro⟩, step372904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204484 : Forces 13 101 12 [1,3,8,0,10,0,6,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step295336
  decide +kernel

theorem step129632 : Forces 13 101 11 [1,3,8,0,10,0,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step204484
  decide +kernel

theorem step129633 : Forces 13 101 11 [1,3,8,0,0,10,6,0,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step129634 : Forces 13 101 11 [1,3,8,0,0,0,6,10,5,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x294a1a5922106),(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step129635 : Forces 13 101 11 [1,3,8,0,0,0,6,0,5,10,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x84207962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step71472 : Forces 13 101 10 [1,3,8,0,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129631⟩, step129632⟩, step129633⟩, True.intro⟩, step129634⟩, True.intro⟩, step129635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33266 : Forces 13 101 9 [1,3,8,0,0,0,6,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71472
  decide +kernel

theorem step129636 : Forces 13 101 11 [1,3,0,8,0,0,6,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204485 : Forces 13 101 12 [1,3,10,8,0,0,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step204486 : Forces 13 101 12 [1,3,10,8,11,0,6,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step295337 : Forces 13 101 13 [1,3,10,8,0,11,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295338 : Forces 13 101 13 [1,3,10,8,12,11,6,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step295339 : Forces 13 101 13 [1,3,10,8,0,11,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295340 : Forces 13 101 13 [1,3,10,8,0,11,6,0,5,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step204487 : Forces 13 101 12 [1,3,10,8,0,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295338⟩, True.intro⟩, True.intro⟩, step295339⟩, True.intro⟩, step295340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204488 : Forces 13 101 12 [1,3,10,8,0,0,6,11,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step204489 : Forces 13 101 12 [1,3,10,8,0,0,6,0,5,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step129637 : Forces 13 101 11 [1,3,10,8,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204486⟩, step204487⟩, True.intro⟩, step204488⟩, True.intro⟩, step204489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204490 : Forces 13 101 12 [1,3,0,8,10,0,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step295341 : Forces 13 101 13 [1,3,11,8,10,0,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step295342 : Forces 13 101 13 [1,3,11,8,10,12,6,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step295343 : Forces 13 101 13 [1,3,11,8,10,0,6,12,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step295344 : Forces 13 101 13 [1,3,11,8,10,0,6,0,5,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step204491 : Forces 13 101 12 [1,3,11,8,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295342⟩, True.intro⟩, step295343⟩, True.intro⟩, step295344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295345 : Forces 13 101 13 [1,3,0,8,10,11,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295346 : Forces 13 101 13 [1,3,12,8,10,11,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step295347 : Forces 13 101 13 [1,3,0,8,10,11,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295348 : Forces 13 101 13 [1,3,0,8,10,11,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step204492 : Forces 13 101 12 [1,3,0,8,10,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295347⟩, True.intro⟩, step295348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295349 : Forces 13 101 13 [1,3,0,8,10,0,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295350 : Forces 13 101 13 [1,3,12,8,10,0,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295351 : Forces 13 101 13 [1,3,0,8,10,12,6,11,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step295352 : Forces 13 101 13 [1,3,0,8,10,0,6,11,5,12,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step204493 : Forces 13 101 12 [1,3,0,8,10,0,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295350⟩, True.intro⟩, True.intro⟩, step295351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204494 : Forces 13 101 12 [1,3,0,8,10,0,6,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step129638 : Forces 13 101 11 [1,3,0,8,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204491⟩, True.intro⟩, True.intro⟩, step204492⟩, True.intro⟩, step204493⟩, True.intro⟩, step204494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204495 : Forces 13 101 12 [1,3,0,8,0,10,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295353 : Forces 13 101 13 [1,3,11,8,0,10,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295354 : Forces 13 101 13 [1,3,11,8,12,10,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step295355 : Forces 13 101 13 [1,3,11,8,0,10,6,12,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step295356 : Forces 13 101 13 [1,3,11,8,0,10,6,0,5,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step204496 : Forces 13 101 12 [1,3,11,8,0,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295354⟩, True.intro⟩, True.intro⟩, step295355⟩, True.intro⟩, step295356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295357 : Forces 13 101 13 [1,3,0,8,11,10,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295358 : Forces 13 101 13 [1,3,12,8,11,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step372905 : Forces 13 101 14 [1,3,0,8,11,10,6,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372906 : Forces 13 101 14 [1,3,13,8,11,10,6,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372907 : Forces 13 101 14 [1,3,0,8,11,10,6,12,5,13,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step295359 : Forces 13 101 13 [1,3,0,8,11,10,6,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295360 : Forces 13 101 13 [1,3,0,8,11,10,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step204497 : Forces 13 101 12 [1,3,0,8,11,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295359⟩, True.intro⟩, step295360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204498 : Forces 13 101 12 [1,3,0,8,0,10,6,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204499 : Forces 13 101 12 [1,3,0,8,0,10,6,0,5,11,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129639 : Forces 13 101 11 [1,3,0,8,0,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204496⟩, True.intro⟩, step204497⟩, True.intro⟩, True.intro⟩, step204498⟩, True.intro⟩, step204499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204500 : Forces 13 101 12 [1,3,0,8,0,0,6,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204501 : Forces 13 101 12 [1,3,11,8,0,0,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295361 : Forces 13 101 13 [1,3,0,8,11,0,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295362 : Forces 13 101 13 [1,3,12,8,11,0,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372908 : Forces 13 101 14 [1,3,0,8,11,12,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372909 : Forces 13 101 14 [1,3,13,8,11,12,6,10,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step372910 : Forces 13 101 14 [1,3,0,8,11,12,6,10,5,13,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step295363 : Forces 13 101 13 [1,3,0,8,11,12,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295364 : Forces 13 101 13 [1,3,0,8,11,0,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204502 : Forces 13 101 12 [1,3,0,8,11,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295362⟩, True.intro⟩, True.intro⟩, step295363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295365 : Forces 13 101 13 [1,3,0,8,0,11,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295366 : Forces 13 101 13 [1,3,12,8,0,11,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372911 : Forces 13 101 14 [1,3,0,8,12,11,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372912 : Forces 13 101 14 [1,3,13,8,12,11,6,10,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step372913 : Forces 13 101 14 [1,3,0,8,12,11,6,10,5,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step295367 : Forces 13 101 13 [1,3,0,8,12,11,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295368 : Forces 13 101 13 [1,3,0,8,0,11,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204503 : Forces 13 101 12 [1,3,0,8,0,11,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295366⟩, True.intro⟩, step295367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204504 : Forces 13 101 12 [1,3,0,8,0,0,6,10,5,11,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step129640 : Forces 13 101 11 [1,3,0,8,0,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204501⟩, True.intro⟩, step204502⟩, step204503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204505 : Forces 13 101 12 [1,3,0,8,0,0,6,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step204506 : Forces 13 101 12 [1,3,11,8,0,0,6,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step204507 : Forces 13 101 12 [1,3,0,8,11,0,6,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step204508 : Forces 13 101 12 [1,3,0,8,0,11,6,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step204509 : Forces 13 101 12 [1,3,0,8,0,0,6,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129641 : Forces 13 101 11 [1,3,0,8,0,0,6,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204506⟩, True.intro⟩, step204507⟩, step204508⟩, True.intro⟩, step204509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71473 : Forces 13 101 10 [1,3,0,8,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129637⟩, True.intro⟩, step129638⟩, step129639⟩, True.intro⟩, step129640⟩, True.intro⟩, step129641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33267 : Forces 13 101 9 [1,3,0,8,0,0,6,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71473
  decide +kernel

theorem step129642 : Forces 13 101 11 [1,3,0,0,8,0,6,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204510 : Forces 13 101 12 [1,3,10,0,8,0,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step295369 : Forces 13 101 13 [1,3,10,11,8,0,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step295370 : Forces 13 101 13 [1,3,10,11,8,12,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step437095 : Forces 13 101 16 [1,3,10,11,8,0,6,12,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step437096 : Forces 13 101 16 [1,3,10,11,8,15,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step437097 : Forces 13 101 16 [1,3,10,11,8,0,6,12,5,15,7,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step416035 : Forces 13 101 15 [1,3,10,11,8,0,6,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step437095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372914 : Forces 13 101 14 [1,3,10,11,8,0,6,12,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step416035
  decide +kernel

theorem step295371 : Forces 13 101 13 [1,3,10,11,8,0,6,12,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step372914
  decide +kernel

theorem step295372 : Forces 13 101 13 [1,3,10,11,8,0,6,0,5,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step204511 : Forces 13 101 12 [1,3,10,11,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295370⟩, True.intro⟩, step295371⟩, True.intro⟩, step295372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295373 : Forces 13 101 13 [1,3,10,0,8,11,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step295374 : Forces 13 101 13 [1,3,10,12,8,11,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step295375 : Forces 13 101 13 [1,3,10,0,8,11,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295376 : Forces 13 101 13 [1,3,10,0,8,11,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step204512 : Forces 13 101 12 [1,3,10,0,8,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295375⟩, True.intro⟩, step295376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295377 : Forces 13 101 13 [1,3,10,0,8,0,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step295378 : Forces 13 101 13 [1,3,10,12,8,0,6,11,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step437098 : Forces 13 101 16 [1,3,10,0,8,12,6,11,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437099 : Forces 13 101 16 [1,3,10,15,8,12,6,11,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step437100 : Forces 13 101 16 [1,3,10,0,8,12,6,11,5,15,7,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step416036 : Forces 13 101 15 [1,3,10,0,8,12,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step437098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372915 : Forces 13 101 14 [1,3,10,0,8,12,6,11,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step416036
  decide +kernel

theorem step295379 : Forces 13 101 13 [1,3,10,0,8,12,6,11,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step372915
  decide +kernel

theorem step295380 : Forces 13 101 13 [1,3,10,0,8,0,6,11,5,12,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step204513 : Forces 13 101 12 [1,3,10,0,8,0,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295378⟩, True.intro⟩, step295379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204514 : Forces 13 101 12 [1,3,10,0,8,0,6,0,5,11,7,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step129643 : Forces 13 101 11 [1,3,10,0,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204511⟩, True.intro⟩, step204512⟩, True.intro⟩, step204513⟩, True.intro⟩, step204514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204515 : Forces 13 101 12 [1,3,0,10,8,0,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step295381 : Forces 13 101 13 [1,3,11,10,8,0,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step295382 : Forces 13 101 13 [1,3,11,10,8,12,6,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step295383 : Forces 13 101 13 [1,3,11,10,8,0,6,12,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step295384 : Forces 13 101 13 [1,3,11,10,8,0,6,0,5,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step204516 : Forces 13 101 12 [1,3,11,10,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295382⟩, True.intro⟩, step295383⟩, True.intro⟩, step295384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295385 : Forces 13 101 13 [1,3,0,10,8,11,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295386 : Forces 13 101 13 [1,3,12,10,8,11,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step295387 : Forces 13 101 13 [1,3,0,10,8,11,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295388 : Forces 13 101 13 [1,3,0,10,8,11,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step204517 : Forces 13 101 12 [1,3,0,10,8,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295387⟩, True.intro⟩, step295388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295389 : Forces 13 101 13 [1,3,0,10,8,0,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295390 : Forces 13 101 13 [1,3,12,10,8,0,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295391 : Forces 13 101 13 [1,3,0,10,8,12,6,11,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step295392 : Forces 13 101 13 [1,3,0,10,8,0,6,11,5,12,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step204518 : Forces 13 101 12 [1,3,0,10,8,0,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295390⟩, True.intro⟩, True.intro⟩, step295391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204519 : Forces 13 101 12 [1,3,0,10,8,0,6,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step129644 : Forces 13 101 11 [1,3,0,10,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204516⟩, True.intro⟩, True.intro⟩, step204517⟩, True.intro⟩, step204518⟩, True.intro⟩, step204519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204520 : Forces 13 101 12 [1,3,0,0,8,10,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step295393 : Forces 13 101 13 [1,3,11,0,8,10,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step372916 : Forces 13 101 14 [1,3,11,12,8,10,6,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step372917 : Forces 13 101 14 [1,3,11,12,8,10,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step372918 : Forces 13 101 14 [1,3,11,12,8,10,6,0,5,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step295394 : Forces 13 101 13 [1,3,11,12,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step372916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372917⟩, True.intro⟩, step372918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295395 : Forces 13 101 13 [1,3,11,0,8,10,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step295396 : Forces 13 101 13 [1,3,11,0,8,10,6,0,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step204521 : Forces 13 101 12 [1,3,11,0,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295395⟩, True.intro⟩, step295396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295397 : Forces 13 101 13 [1,3,0,11,8,10,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295398 : Forces 13 101 13 [1,3,12,11,8,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295399 : Forces 13 101 13 [1,3,0,11,8,10,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step295400 : Forces 13 101 13 [1,3,0,11,8,10,6,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step204522 : Forces 13 101 12 [1,3,0,11,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295399⟩, True.intro⟩, step295400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204523 : Forces 13 101 12 [1,3,0,0,8,10,6,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204524 : Forces 13 101 12 [1,3,0,0,8,10,6,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step129645 : Forces 13 101 11 [1,3,0,0,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204521⟩, step204522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204523⟩, True.intro⟩, step204524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204525 : Forces 13 101 12 [1,3,0,0,8,0,6,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204526 : Forces 13 101 12 [1,3,11,0,8,0,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295401 : Forces 13 101 13 [1,3,0,11,8,0,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step295402 : Forces 13 101 13 [1,3,12,11,8,0,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372919 : Forces 13 101 14 [1,3,0,11,8,12,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372920 : Forces 13 101 14 [1,3,13,11,8,12,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372921 : Forces 13 101 14 [1,3,0,11,8,12,6,10,5,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step295403 : Forces 13 101 13 [1,3,0,11,8,12,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295404 : Forces 13 101 13 [1,3,0,11,8,0,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204527 : Forces 13 101 12 [1,3,0,11,8,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295402⟩, True.intro⟩, True.intro⟩, step295403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295405 : Forces 13 101 13 [1,3,0,0,8,11,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295406 : Forces 13 101 13 [1,3,12,0,8,11,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372922 : Forces 13 101 14 [1,3,0,12,8,11,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372923 : Forces 13 101 14 [1,3,13,12,8,11,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372924 : Forces 13 101 14 [1,3,0,12,8,11,6,10,5,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step295407 : Forces 13 101 13 [1,3,0,12,8,11,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295408 : Forces 13 101 13 [1,3,0,0,8,11,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204528 : Forces 13 101 12 [1,3,0,0,8,11,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295406⟩, step295407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204529 : Forces 13 101 12 [1,3,0,0,8,0,6,10,5,11,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step129646 : Forces 13 101 11 [1,3,0,0,8,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204526⟩, step204527⟩, True.intro⟩, step204528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204530 : Forces 13 101 12 [1,3,0,0,8,0,6,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204531 : Forces 13 101 12 [1,3,11,0,8,0,6,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204532 : Forces 13 101 12 [1,3,0,11,8,0,6,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step204533 : Forces 13 101 12 [1,3,0,0,8,11,6,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step204534 : Forces 13 101 12 [1,3,0,0,8,0,6,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129647 : Forces 13 101 11 [1,3,0,0,8,0,6,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204531⟩, step204532⟩, True.intro⟩, step204533⟩, True.intro⟩, step204534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71474 : Forces 13 101 10 [1,3,0,0,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129643⟩, step129644⟩, True.intro⟩, step129645⟩, True.intro⟩, step129646⟩, True.intro⟩, step129647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33268 : Forces 13 101 9 [1,3,0,0,8,0,6,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71474
  decide +kernel

theorem step129648 : Forces 13 101 11 [1,3,0,0,0,8,6,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step129649 : Forces 13 101 11 [1,3,10,0,0,8,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step204535 : Forces 13 101 12 [1,3,0,10,0,8,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step204536 : Forces 13 101 12 [1,3,11,10,0,8,6,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step295409 : Forces 13 101 13 [1,3,0,10,11,8,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295410 : Forces 13 101 13 [1,3,12,10,11,8,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step372925 : Forces 13 101 14 [1,3,0,10,11,8,6,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372926 : Forces 13 101 14 [1,3,13,10,11,8,6,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372927 : Forces 13 101 14 [1,3,0,10,11,8,6,12,5,13,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step295411 : Forces 13 101 13 [1,3,0,10,11,8,6,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295412 : Forces 13 101 13 [1,3,0,10,11,8,6,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204537 : Forces 13 101 12 [1,3,0,10,11,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295411⟩, True.intro⟩, step295412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295413 : Forces 13 101 13 [1,3,0,10,0,8,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295414 : Forces 13 101 13 [1,3,12,10,0,8,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295415 : Forces 13 101 13 [1,3,0,10,12,8,6,11,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step295416 : Forces 13 101 13 [1,3,0,10,0,8,6,11,5,12,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step204538 : Forces 13 101 12 [1,3,0,10,0,8,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295414⟩, True.intro⟩, step295415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295417 : Forces 13 101 13 [1,3,0,10,0,8,6,0,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295418 : Forces 13 101 13 [1,3,12,10,0,8,6,0,5,11,7,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step295419 : Forces 13 101 13 [1,3,0,10,12,8,6,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step295420 : Forces 13 101 13 [1,3,0,10,0,8,6,12,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step204539 : Forces 13 101 12 [1,3,0,10,0,8,6,0,5,11,7,2] [] Required := by
  refine splitGap ?_ step295417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295418⟩, True.intro⟩, step295419⟩, True.intro⟩, True.intro⟩, step295420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129650 : Forces 13 101 11 [1,3,0,10,0,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204536⟩, True.intro⟩, step204537⟩, True.intro⟩, True.intro⟩, step204538⟩, True.intro⟩, step204539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204540 : Forces 13 101 12 [1,3,0,0,10,8,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step204541 : Forces 13 101 12 [1,3,11,0,10,8,6,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step295421 : Forces 13 101 13 [1,3,0,11,10,8,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step372928 : Forces 13 101 14 [1,3,12,11,10,8,6,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step372929 : Forces 13 101 14 [1,3,12,11,10,8,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step372930 : Forces 13 101 14 [1,3,12,11,10,8,6,0,5,13,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step295422 : Forces 13 101 13 [1,3,12,11,10,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step372928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372929⟩, True.intro⟩, step372930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295423 : Forces 13 101 13 [1,3,0,11,10,8,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step295424 : Forces 13 101 13 [1,3,0,11,10,8,6,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204542 : Forces 13 101 12 [1,3,0,11,10,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295423⟩, True.intro⟩, step295424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295425 : Forces 13 101 13 [1,3,0,0,10,8,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295426 : Forces 13 101 13 [1,3,12,0,10,8,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295427 : Forces 13 101 13 [1,3,0,12,10,8,6,11,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step295428 : Forces 13 101 13 [1,3,0,0,10,8,6,11,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step204543 : Forces 13 101 12 [1,3,0,0,10,8,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295426⟩, step295427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204544 : Forces 13 101 12 [1,3,0,0,10,8,6,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step129651 : Forces 13 101 11 [1,3,0,0,10,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204541⟩, step204542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204543⟩, True.intro⟩, step204544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204545 : Forces 13 101 12 [1,3,0,0,0,8,6,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204546 : Forces 13 101 12 [1,3,11,0,0,8,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295429 : Forces 13 101 13 [1,3,0,11,0,8,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295430 : Forces 13 101 13 [1,3,12,11,0,8,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372931 : Forces 13 101 14 [1,3,0,11,12,8,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372932 : Forces 13 101 14 [1,3,13,11,12,8,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372933 : Forces 13 101 14 [1,3,0,11,12,8,6,10,5,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step295431 : Forces 13 101 13 [1,3,0,11,12,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295432 : Forces 13 101 13 [1,3,0,11,0,8,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204547 : Forces 13 101 12 [1,3,0,11,0,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295430⟩, True.intro⟩, step295431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295433 : Forces 13 101 13 [1,3,0,0,11,8,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295434 : Forces 13 101 13 [1,3,12,0,11,8,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372934 : Forces 13 101 14 [1,3,0,12,11,8,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372935 : Forces 13 101 14 [1,3,13,12,11,8,6,10,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372936 : Forces 13 101 14 [1,3,0,12,11,8,6,10,5,13,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step295435 : Forces 13 101 13 [1,3,0,12,11,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295436 : Forces 13 101 13 [1,3,0,0,11,8,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204548 : Forces 13 101 12 [1,3,0,0,11,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295434⟩, step295435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204549 : Forces 13 101 12 [1,3,0,0,0,8,6,10,5,11,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step129652 : Forces 13 101 11 [1,3,0,0,0,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204546⟩, step204547⟩, step204548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204550 : Forces 13 101 12 [1,3,0,0,0,8,6,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step204551 : Forces 13 101 12 [1,3,11,0,0,8,6,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step295437 : Forces 13 101 13 [1,3,0,11,0,8,6,0,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295438 : Forces 13 101 13 [1,3,12,11,0,8,6,0,5,10,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step372937 : Forces 13 101 14 [1,3,0,11,12,8,6,0,5,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step372938 : Forces 13 101 14 [1,3,13,11,12,8,6,0,5,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step372939 : Forces 13 101 14 [1,3,0,11,12,8,6,13,5,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step295439 : Forces 13 101 13 [1,3,0,11,12,8,6,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step372937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295440 : Forces 13 101 13 [1,3,0,11,0,8,6,12,5,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204552 : Forces 13 101 12 [1,3,0,11,0,8,6,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step295437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295438⟩, True.intro⟩, step295439⟩, True.intro⟩, True.intro⟩, step295440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204553 : Forces 13 101 12 [1,3,0,0,11,8,6,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step204554 : Forces 13 101 12 [1,3,0,0,0,8,6,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step129653 : Forces 13 101 11 [1,3,0,0,0,8,6,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204551⟩, step204552⟩, step204553⟩, True.intro⟩, True.intro⟩, step204554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71475 : Forces 13 101 10 [1,3,0,0,0,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129649⟩, step129650⟩, step129651⟩, True.intro⟩, True.intro⟩, step129652⟩, True.intro⟩, step129653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33269 : Forces 13 101 9 [1,3,0,0,0,8,6,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71475
  decide +kernel

theorem step129654 : Forces 13 101 11 [1,3,0,0,0,0,6,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step129655 : Forces 13 101 11 [1,3,10,0,0,0,6,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step204555 : Forces 13 101 12 [1,3,0,10,0,0,6,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step204556 : Forces 13 101 12 [1,3,11,10,0,0,6,8,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step295441 : Forces 13 101 13 [1,3,0,10,11,0,6,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step449703 : Forces 13 101 18 [1,3,12,10,11,0,6,8,5,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449704 : Forces 13 101 18 [1,3,12,10,11,17,6,8,5,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step449705 : Forces 13 101 18 [1,3,12,10,11,0,6,8,5,17,7,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step446140 : Forces 13 101 17 [1,3,12,10,11,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step449703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437101 : Forces 13 101 16 [1,3,12,10,11,0,6,8,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step446140
  decide +kernel

theorem step416037 : Forces 13 101 15 [1,3,12,10,11,0,6,8,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step437101
  decide +kernel

theorem step372940 : Forces 13 101 14 [1,3,12,10,11,0,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416037
  decide +kernel

theorem step295442 : Forces 13 101 13 [1,3,12,10,11,0,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372940
  decide +kernel

theorem step437102 : Forces 13 101 16 [1,3,0,10,11,12,6,8,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437103 : Forces 13 101 16 [1,3,15,10,11,12,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437104 : Forces 13 101 16 [1,3,0,10,11,12,6,8,5,15,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step416038 : Forces 13 101 15 [1,3,0,10,11,12,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step437102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372941 : Forces 13 101 14 [1,3,0,10,11,12,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416038
  decide +kernel

theorem step295443 : Forces 13 101 13 [1,3,0,10,11,12,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372941
  decide +kernel

theorem step295444 : Forces 13 101 13 [1,3,0,10,11,0,6,8,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204557 : Forces 13 101 12 [1,3,0,10,11,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295442⟩, True.intro⟩, True.intro⟩, step295443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295445 : Forces 13 101 13 [1,3,0,10,0,11,6,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295446 : Forces 13 101 13 [1,3,12,10,0,11,6,8,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step437105 : Forces 13 101 16 [1,3,0,10,12,11,6,8,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437106 : Forces 13 101 16 [1,3,15,10,12,11,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437107 : Forces 13 101 16 [1,3,0,10,12,11,6,8,5,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step416039 : Forces 13 101 15 [1,3,0,10,12,11,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step437105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372942 : Forces 13 101 14 [1,3,0,10,12,11,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416039
  decide +kernel

theorem step295447 : Forces 13 101 13 [1,3,0,10,12,11,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372942
  decide +kernel

theorem step295448 : Forces 13 101 13 [1,3,0,10,0,11,6,8,5,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step204558 : Forces 13 101 12 [1,3,0,10,0,11,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295446⟩, True.intro⟩, step295447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204559 : Forces 13 101 12 [1,3,0,10,0,0,6,8,5,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step129656 : Forces 13 101 11 [1,3,0,10,0,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204556⟩, True.intro⟩, step204557⟩, step204558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204560 : Forces 13 101 12 [1,3,0,0,10,0,6,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204561 : Forces 13 101 12 [1,3,11,0,10,0,6,8,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step295449 : Forces 13 101 13 [1,3,0,11,10,0,6,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step449706 : Forces 13 101 18 [1,3,12,11,10,0,6,8,5,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449707 : Forces 13 101 18 [1,3,12,11,10,17,6,8,5,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step449708 : Forces 13 101 18 [1,3,12,11,10,0,6,8,5,17,7,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step446141 : Forces 13 101 17 [1,3,12,11,10,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step449706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437108 : Forces 13 101 16 [1,3,12,11,10,0,6,8,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step446141
  decide +kernel

theorem step416040 : Forces 13 101 15 [1,3,12,11,10,0,6,8,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step437108
  decide +kernel

theorem step372943 : Forces 13 101 14 [1,3,12,11,10,0,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416040
  decide +kernel

theorem step295450 : Forces 13 101 13 [1,3,12,11,10,0,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372943
  decide +kernel

theorem step437109 : Forces 13 101 16 [1,3,0,11,10,12,6,8,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437110 : Forces 13 101 16 [1,3,15,11,10,12,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437111 : Forces 13 101 16 [1,3,0,11,10,12,6,8,5,15,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step416041 : Forces 13 101 15 [1,3,0,11,10,12,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step437109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372944 : Forces 13 101 14 [1,3,0,11,10,12,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416041
  decide +kernel

theorem step295451 : Forces 13 101 13 [1,3,0,11,10,12,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372944
  decide +kernel

theorem step295452 : Forces 13 101 13 [1,3,0,11,10,0,6,8,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204562 : Forces 13 101 12 [1,3,0,11,10,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295450⟩, True.intro⟩, True.intro⟩, step295451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295453 : Forces 13 101 13 [1,3,0,0,10,11,6,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295454 : Forces 13 101 13 [1,3,12,0,10,11,6,8,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step437112 : Forces 13 101 16 [1,3,0,12,10,11,6,8,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437113 : Forces 13 101 16 [1,3,15,12,10,11,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437114 : Forces 13 101 16 [1,3,0,12,10,11,6,8,5,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step416042 : Forces 13 101 15 [1,3,0,12,10,11,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step437112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372945 : Forces 13 101 14 [1,3,0,12,10,11,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416042
  decide +kernel

theorem step295455 : Forces 13 101 13 [1,3,0,12,10,11,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372945
  decide +kernel

theorem step295456 : Forces 13 101 13 [1,3,0,0,10,11,6,8,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step204563 : Forces 13 101 12 [1,3,0,0,10,11,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295454⟩, step295455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204564 : Forces 13 101 12 [1,3,0,0,10,0,6,8,5,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step129657 : Forces 13 101 11 [1,3,0,0,10,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204561⟩, step204562⟩, True.intro⟩, step204563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204565 : Forces 13 101 12 [1,3,0,0,0,10,6,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204566 : Forces 13 101 12 [1,3,11,0,0,10,6,8,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step295457 : Forces 13 101 13 [1,3,0,11,0,10,6,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295458 : Forces 13 101 13 [1,3,12,11,0,10,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step437115 : Forces 13 101 16 [1,3,0,11,12,10,6,8,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437116 : Forces 13 101 16 [1,3,15,11,12,10,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437117 : Forces 13 101 16 [1,3,0,11,12,10,6,8,5,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step416043 : Forces 13 101 15 [1,3,0,11,12,10,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step437115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372946 : Forces 13 101 14 [1,3,0,11,12,10,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416043
  decide +kernel

theorem step295459 : Forces 13 101 13 [1,3,0,11,12,10,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372946
  decide +kernel

theorem step295460 : Forces 13 101 13 [1,3,0,11,0,10,6,8,5,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step204567 : Forces 13 101 12 [1,3,0,11,0,10,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295458⟩, True.intro⟩, step295459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295461 : Forces 13 101 13 [1,3,0,0,11,10,6,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295462 : Forces 13 101 13 [1,3,12,0,11,10,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step437118 : Forces 13 101 16 [1,3,0,12,11,10,6,8,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437119 : Forces 13 101 16 [1,3,15,12,11,10,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437120 : Forces 13 101 16 [1,3,0,12,11,10,6,8,5,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step416044 : Forces 13 101 15 [1,3,0,12,11,10,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step437118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372947 : Forces 13 101 14 [1,3,0,12,11,10,6,8,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416044
  decide +kernel

theorem step295463 : Forces 13 101 13 [1,3,0,12,11,10,6,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372947
  decide +kernel

theorem step295464 : Forces 13 101 13 [1,3,0,0,11,10,6,8,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step204568 : Forces 13 101 12 [1,3,0,0,11,10,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295462⟩, step295463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204569 : Forces 13 101 12 [1,3,0,0,0,10,6,8,5,11,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129658 : Forces 13 101 11 [1,3,0,0,0,10,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204566⟩, step204567⟩, step204568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129659 : Forces 13 101 11 [1,3,0,0,0,0,6,8,5,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step71476 : Forces 13 101 10 [1,3,0,0,0,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step129654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129655⟩, step129656⟩, step129657⟩, step129658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33270 : Forces 13 101 9 [1,3,0,0,0,0,6,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71476
  decide +kernel

theorem step33271 : Forces 13 101 9 [1,3,0,0,0,0,6,0,5,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838f34b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14674 : Forces 13 101 8 [1,3,0,0,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33266⟩, step33267⟩, step33268⟩, step33269⟩, True.intro⟩, step33270⟩, True.intro⟩, step33271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14675 : Forces 13 101 8 [1,3,0,0,0,0,0,6,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step14676 : Forces 13 101 8 [1,3,7,0,0,0,0,6,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

end Pure13L101
