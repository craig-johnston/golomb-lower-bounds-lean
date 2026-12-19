import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60976 : Forces 13 101 10 [1,5,0,0,0,0,8,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step113686 : Forces 13 101 11 [1,5,9,0,0,0,8,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step181487 : Forces 13 101 12 [1,5,9,10,0,0,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step181488 : Forces 13 101 12 [1,5,9,10,11,0,8,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step181489 : Forces 13 101 12 [1,5,9,10,0,11,8,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step181490 : Forces 13 101 12 [1,5,9,10,0,0,8,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step181491 : Forces 13 101 12 [1,5,9,10,0,0,8,0,2,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step113687 : Forces 13 101 11 [1,5,9,10,0,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181488⟩, step181489⟩, True.intro⟩, step181490⟩, True.intro⟩, step181491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181492 : Forces 13 101 12 [1,5,9,0,10,0,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181493 : Forces 13 101 12 [1,5,9,11,10,0,8,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269333 : Forces 13 101 13 [1,5,9,0,10,11,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269334 : Forces 13 101 13 [1,5,9,12,10,11,8,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step269335 : Forces 13 101 13 [1,5,9,0,10,11,8,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269336 : Forces 13 101 13 [1,5,9,0,10,11,8,0,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181494 : Forces 13 101 12 [1,5,9,0,10,11,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269335⟩, True.intro⟩, step269336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269337 : Forces 13 101 13 [1,5,9,0,10,0,8,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step269338 : Forces 13 101 13 [1,5,9,12,10,0,8,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step445174 : Forces 13 101 17 [1,5,9,0,10,12,8,11,2,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445175 : Forces 13 101 17 [1,5,9,16,10,12,8,11,2,0,3,4] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step445176 : Forces 13 101 17 [1,5,9,0,10,12,8,11,2,16,3,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step434124 : Forces 13 101 16 [1,5,9,0,10,12,8,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step445174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408725 : Forces 13 101 15 [1,5,9,0,10,12,8,11,2,0,3,4] [] Required := by
  refine advance 0 3 ?_ step434124
  decide +kernel

theorem step358566 : Forces 13 101 14 [1,5,9,0,10,12,8,11,2,0,3,4] [] Required := by
  refine advance 1 3 ?_ step408725
  decide +kernel

theorem step269339 : Forces 13 101 13 [1,5,9,0,10,12,8,11,2,0,3,4] [] Required := by
  refine advance 7 9 ?_ step358566
  decide +kernel

theorem step269340 : Forces 13 101 13 [1,5,9,0,10,0,8,11,2,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step181495 : Forces 13 101 12 [1,5,9,0,10,0,8,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269338⟩, True.intro⟩, step269339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181496 : Forces 13 101 12 [1,5,9,0,10,0,8,0,2,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step113688 : Forces 13 101 11 [1,5,9,0,10,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181493⟩, True.intro⟩, step181494⟩, True.intro⟩, step181495⟩, True.intro⟩, step181496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181497 : Forces 13 101 12 [1,5,9,0,0,10,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step269341 : Forces 13 101 13 [1,5,9,11,0,10,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step358567 : Forces 13 101 14 [1,5,9,11,12,10,8,0,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358568 : Forces 13 101 14 [1,5,9,11,12,10,8,13,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358569 : Forces 13 101 14 [1,5,9,11,12,10,8,0,2,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step269342 : Forces 13 101 13 [1,5,9,11,12,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step358567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358568⟩, True.intro⟩, step358569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269343 : Forces 13 101 13 [1,5,9,11,0,10,8,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269344 : Forces 13 101 13 [1,5,9,11,0,10,8,0,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181498 : Forces 13 101 12 [1,5,9,11,0,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269342⟩, True.intro⟩, True.intro⟩, step269343⟩, True.intro⟩, step269344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269345 : Forces 13 101 13 [1,5,9,0,11,10,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269346 : Forces 13 101 13 [1,5,9,12,11,10,8,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step269347 : Forces 13 101 13 [1,5,9,0,11,10,8,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269348 : Forces 13 101 13 [1,5,9,0,11,10,8,0,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181499 : Forces 13 101 12 [1,5,9,0,11,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269347⟩, True.intro⟩, step269348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181500 : Forces 13 101 12 [1,5,9,0,0,10,8,11,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e58841842082102),(3,p 0x162108)] ?_
  decide +kernel

theorem step181501 : Forces 13 101 12 [1,5,9,0,0,10,8,0,2,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113689 : Forces 13 101 11 [1,5,9,0,0,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181498⟩, step181499⟩, True.intro⟩, True.intro⟩, step181500⟩, True.intro⟩, step181501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113690 : Forces 13 101 11 [1,5,9,0,0,0,8,10,2,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e6962106),(5000,p 0x6962108)] ?_
  decide +kernel

theorem step113691 : Forces 13 101 11 [1,5,9,0,0,0,8,0,2,10,3,4] [] Required := by
  refine collision 0 3 8 11 15 ?_
  decide +kernel

theorem step60977 : Forces 13 101 10 [1,5,9,0,0,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113687⟩, step113688⟩, step113689⟩, True.intro⟩, step113690⟩, True.intro⟩, step113691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113692 : Forces 13 101 11 [1,5,0,9,0,0,8,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step181502 : Forces 13 101 12 [1,5,10,9,0,0,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step181503 : Forces 13 101 12 [1,5,10,9,11,0,8,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step181504 : Forces 13 101 12 [1,5,10,9,0,11,8,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step181505 : Forces 13 101 12 [1,5,10,9,0,0,8,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step181506 : Forces 13 101 12 [1,5,10,9,0,0,8,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113693 : Forces 13 101 11 [1,5,10,9,0,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181503⟩, step181504⟩, True.intro⟩, step181505⟩, True.intro⟩, step181506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181507 : Forces 13 101 12 [1,5,0,9,10,0,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181508 : Forces 13 101 12 [1,5,11,9,10,0,8,0,2,0,3,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step181509 : Forces 13 101 12 [1,5,0,9,10,11,8,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step181510 : Forces 13 101 12 [1,5,0,9,10,0,8,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step181511 : Forces 13 101 12 [1,5,0,9,10,0,8,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113694 : Forces 13 101 11 [1,5,0,9,10,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181508⟩, True.intro⟩, True.intro⟩, step181509⟩, True.intro⟩, step181510⟩, True.intro⟩, step181511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181512 : Forces 13 101 12 [1,5,0,9,0,10,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step269349 : Forces 13 101 13 [1,5,11,9,0,10,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step358570 : Forces 13 101 14 [1,5,11,9,12,10,8,0,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358571 : Forces 13 101 14 [1,5,11,9,12,10,8,13,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step358572 : Forces 13 101 14 [1,5,11,9,12,10,8,0,2,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step269350 : Forces 13 101 13 [1,5,11,9,12,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step358570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358571⟩, True.intro⟩, step358572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269351 : Forces 13 101 13 [1,5,11,9,0,10,8,12,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step269352 : Forces 13 101 13 [1,5,11,9,0,10,8,0,2,12,3,4] [] Required := by
  refine collision 0 3 8 11 17 ?_
  decide +kernel

theorem step181513 : Forces 13 101 12 [1,5,11,9,0,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269350⟩, True.intro⟩, True.intro⟩, step269351⟩, True.intro⟩, step269352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269353 : Forces 13 101 13 [1,5,0,9,11,10,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269354 : Forces 13 101 13 [1,5,12,9,11,10,8,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step269355 : Forces 13 101 13 [1,5,0,9,11,10,8,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step269356 : Forces 13 101 13 [1,5,0,9,11,10,8,0,2,12,3,4] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step181514 : Forces 13 101 12 [1,5,0,9,11,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269355⟩, True.intro⟩, step269356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269357 : Forces 13 101 13 [1,5,0,9,0,10,8,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269358 : Forces 13 101 13 [1,5,12,9,0,10,8,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step269359 : Forces 13 101 13 [1,5,0,9,12,10,8,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step269360 : Forces 13 101 13 [1,5,0,9,0,10,8,11,2,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step181515 : Forces 13 101 12 [1,5,0,9,0,10,8,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269358⟩, True.intro⟩, step269359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181516 : Forces 13 101 12 [1,5,0,9,0,10,8,0,2,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113695 : Forces 13 101 11 [1,5,0,9,0,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181513⟩, True.intro⟩, step181514⟩, True.intro⟩, True.intro⟩, step181515⟩, True.intro⟩, step181516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113696 : Forces 13 101 11 [1,5,0,9,0,0,8,10,2,0,3,4] [] Required := by
  refine priced 10001 [(556,p 0x19314918a40a51c9a239482c518828c2),(555,p 0xc98a48b52099e31482c418820c2),(1111,p 0x34529418c6)] ?_
  decide +kernel

theorem step113697 : Forces 13 101 11 [1,5,0,9,0,0,8,0,2,10,3,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step60978 : Forces 13 101 10 [1,5,0,9,0,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113693⟩, True.intro⟩, step113694⟩, step113695⟩, True.intro⟩, step113696⟩, True.intro⟩, step113697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113698 : Forces 13 101 11 [1,5,0,0,9,0,8,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181517 : Forces 13 101 12 [1,5,10,0,9,0,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step269361 : Forces 13 101 13 [1,5,10,11,9,0,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269362 : Forces 13 101 13 [1,5,10,11,9,12,8,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step269363 : Forces 13 101 13 [1,5,10,11,9,0,8,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step269364 : Forces 13 101 13 [1,5,10,11,9,0,8,0,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181518 : Forces 13 101 12 [1,5,10,11,9,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269362⟩, True.intro⟩, step269363⟩, True.intro⟩, step269364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269365 : Forces 13 101 13 [1,5,10,0,9,11,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269366 : Forces 13 101 13 [1,5,10,12,9,11,8,0,2,0,3,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step269367 : Forces 13 101 13 [1,5,10,0,9,11,8,12,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step269368 : Forces 13 101 13 [1,5,10,0,9,11,8,0,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181519 : Forces 13 101 12 [1,5,10,0,9,11,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269367⟩, True.intro⟩, step269368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269369 : Forces 13 101 13 [1,5,10,0,9,0,8,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step269370 : Forces 13 101 13 [1,5,10,12,9,0,8,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step269371 : Forces 13 101 13 [1,5,10,0,9,12,8,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step269372 : Forces 13 101 13 [1,5,10,0,9,0,8,11,2,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step181520 : Forces 13 101 12 [1,5,10,0,9,0,8,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269370⟩, True.intro⟩, step269371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181521 : Forces 13 101 12 [1,5,10,0,9,0,8,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113699 : Forces 13 101 11 [1,5,10,0,9,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181518⟩, True.intro⟩, step181519⟩, True.intro⟩, step181520⟩, True.intro⟩, step181521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181522 : Forces 13 101 12 [1,5,0,10,9,0,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step269373 : Forces 13 101 13 [1,5,11,10,9,0,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269374 : Forces 13 101 13 [1,5,11,10,9,12,8,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step358573 : Forces 13 101 14 [1,5,11,10,9,0,8,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step358574 : Forces 13 101 14 [1,5,11,10,9,13,8,12,2,0,3,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step358575 : Forces 13 101 14 [1,5,11,10,9,0,8,12,2,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step269375 : Forces 13 101 13 [1,5,11,10,9,0,8,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269376 : Forces 13 101 13 [1,5,11,10,9,0,8,0,2,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step181523 : Forces 13 101 12 [1,5,11,10,9,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269374⟩, True.intro⟩, step269375⟩, True.intro⟩, step269376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181524 : Forces 13 101 12 [1,5,0,10,9,11,8,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step181525 : Forces 13 101 12 [1,5,0,10,9,0,8,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step181526 : Forces 13 101 12 [1,5,0,10,9,0,8,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113700 : Forces 13 101 11 [1,5,0,10,9,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181523⟩, True.intro⟩, True.intro⟩, step181524⟩, True.intro⟩, step181525⟩, True.intro⟩, step181526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181527 : Forces 13 101 12 [1,5,0,0,9,10,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269377 : Forces 13 101 13 [1,5,11,0,9,10,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358576 : Forces 13 101 14 [1,5,11,12,9,10,8,0,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358577 : Forces 13 101 14 [1,5,11,12,9,10,8,13,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358578 : Forces 13 101 14 [1,5,11,12,9,10,8,0,2,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step269378 : Forces 13 101 13 [1,5,11,12,9,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step358576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358577⟩, True.intro⟩, step358578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358579 : Forces 13 101 14 [1,5,11,0,9,10,8,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358580 : Forces 13 101 14 [1,5,11,13,9,10,8,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step358581 : Forces 13 101 14 [1,5,11,0,9,10,8,12,2,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step269379 : Forces 13 101 13 [1,5,11,0,9,10,8,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269380 : Forces 13 101 13 [1,5,11,0,9,10,8,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181528 : Forces 13 101 12 [1,5,11,0,9,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269379⟩, True.intro⟩, step269380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269381 : Forces 13 101 13 [1,5,0,11,9,10,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269382 : Forces 13 101 13 [1,5,12,11,9,10,8,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step269383 : Forces 13 101 13 [1,5,0,11,9,10,8,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step269384 : Forces 13 101 13 [1,5,0,11,9,10,8,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181529 : Forces 13 101 12 [1,5,0,11,9,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269383⟩, True.intro⟩, step269384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181530 : Forces 13 101 12 [1,5,0,0,9,10,8,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step181531 : Forces 13 101 12 [1,5,0,0,9,10,8,0,2,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113701 : Forces 13 101 11 [1,5,0,0,9,10,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181528⟩, step181529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181530⟩, True.intro⟩, step181531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113702 : Forces 13 101 11 [1,5,0,0,9,0,8,10,2,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step113703 : Forces 13 101 11 [1,5,0,0,9,0,8,0,2,10,3,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step60979 : Forces 13 101 10 [1,5,0,0,9,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113699⟩, step113700⟩, True.intro⟩, step113701⟩, True.intro⟩, step113702⟩, True.intro⟩, step113703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113704 : Forces 13 101 11 [1,5,0,0,0,9,8,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step181532 : Forces 13 101 12 [1,5,10,0,0,9,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step269385 : Forces 13 101 13 [1,5,10,11,0,9,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269386 : Forces 13 101 13 [1,5,10,11,12,9,8,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step358582 : Forces 13 101 14 [1,5,10,11,0,9,8,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step358583 : Forces 13 101 14 [1,5,10,11,13,9,8,12,2,0,3,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step358584 : Forces 13 101 14 [1,5,10,11,0,9,8,12,2,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step269387 : Forces 13 101 13 [1,5,10,11,0,9,8,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269388 : Forces 13 101 13 [1,5,10,11,0,9,8,0,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181533 : Forces 13 101 12 [1,5,10,11,0,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269386⟩, True.intro⟩, True.intro⟩, step269387⟩, True.intro⟩, step269388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269389 : Forces 13 101 13 [1,5,10,0,11,9,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269390 : Forces 13 101 13 [1,5,10,12,11,9,8,0,2,0,3,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step269391 : Forces 13 101 13 [1,5,10,0,11,9,8,12,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step269392 : Forces 13 101 13 [1,5,10,0,11,9,8,0,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181534 : Forces 13 101 12 [1,5,10,0,11,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269391⟩, True.intro⟩, step269392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269393 : Forces 13 101 13 [1,5,10,0,0,9,8,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step269394 : Forces 13 101 13 [1,5,10,12,0,9,8,11,2,0,3,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step269395 : Forces 13 101 13 [1,5,10,0,12,9,8,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step269396 : Forces 13 101 13 [1,5,10,0,0,9,8,11,2,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step181535 : Forces 13 101 12 [1,5,10,0,0,9,8,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269394⟩, step269395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181536 : Forces 13 101 12 [1,5,10,0,0,9,8,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113705 : Forces 13 101 11 [1,5,10,0,0,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181533⟩, step181534⟩, True.intro⟩, True.intro⟩, step181535⟩, True.intro⟩, step181536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181537 : Forces 13 101 12 [1,5,0,10,0,9,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181538 : Forces 13 101 12 [1,5,11,10,0,9,8,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269397 : Forces 13 101 13 [1,5,0,10,11,9,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269398 : Forces 13 101 13 [1,5,12,10,11,9,8,0,2,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step269399 : Forces 13 101 13 [1,5,0,10,11,9,8,12,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step269400 : Forces 13 101 13 [1,5,0,10,11,9,8,0,2,12,3,4] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step181539 : Forces 13 101 12 [1,5,0,10,11,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269399⟩, True.intro⟩, step269400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269401 : Forces 13 101 13 [1,5,0,10,0,9,8,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269402 : Forces 13 101 13 [1,5,12,10,0,9,8,11,2,0,3,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step269403 : Forces 13 101 13 [1,5,0,10,12,9,8,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step269404 : Forces 13 101 13 [1,5,0,10,0,9,8,11,2,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step181540 : Forces 13 101 12 [1,5,0,10,0,9,8,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269402⟩, True.intro⟩, step269403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181541 : Forces 13 101 12 [1,5,0,10,0,9,8,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step113706 : Forces 13 101 11 [1,5,0,10,0,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181538⟩, True.intro⟩, step181539⟩, True.intro⟩, True.intro⟩, step181540⟩, True.intro⟩, step181541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181542 : Forces 13 101 12 [1,5,0,0,10,9,8,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181543 : Forces 13 101 12 [1,5,11,0,10,9,8,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269405 : Forces 13 101 13 [1,5,0,11,10,9,8,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269406 : Forces 13 101 13 [1,5,12,11,10,9,8,0,2,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358585 : Forces 13 101 14 [1,5,0,11,10,9,8,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358586 : Forces 13 101 14 [1,5,13,11,10,9,8,12,2,0,3,4] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step358587 : Forces 13 101 14 [1,5,0,11,10,9,8,12,2,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step269407 : Forces 13 101 13 [1,5,0,11,10,9,8,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269408 : Forces 13 101 13 [1,5,0,11,10,9,8,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181544 : Forces 13 101 12 [1,5,0,11,10,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269407⟩, True.intro⟩, step269408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181545 : Forces 13 101 12 [1,5,0,0,10,9,8,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step181546 : Forces 13 101 12 [1,5,0,0,10,9,8,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step113707 : Forces 13 101 11 [1,5,0,0,10,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181543⟩, step181544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181545⟩, True.intro⟩, step181546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113708 : Forces 13 101 11 [1,5,0,0,0,9,8,10,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a903cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step113709 : Forces 13 101 11 [1,5,0,0,0,9,8,0,2,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step60980 : Forces 13 101 10 [1,5,0,0,0,9,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113705⟩, step113706⟩, step113707⟩, True.intro⟩, True.intro⟩, step113708⟩, True.intro⟩, step113709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60981 : Forces 13 101 10 [1,5,0,0,0,0,8,9,2,0,3,4] [] Required := by
  refine priced 10001 [(455,p 0x326292314818a3934cd2c518828c2),(454,p 0x326292314814a3933cd2c418820c2),(2727,p 0x1a59218c6)] ?_
  decide +kernel

theorem step60982 : Forces 13 101 10 [1,5,0,0,0,0,8,0,2,9,3,4] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step28512 : Forces 13 101 9 [1,5,0,0,0,0,8,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60977⟩, step60978⟩, step60979⟩, step60980⟩, True.intro⟩, step60981⟩, True.intro⟩, step60982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28513 : Forces 13 101 9 [1,5,0,0,0,0,0,8,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904d33cd2c418820c2),(1,p 0x79a59218c6)] ?_
  decide +kernel

theorem step28514 : Forces 13 101 9 [1,5,0,0,0,0,0,0,2,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
