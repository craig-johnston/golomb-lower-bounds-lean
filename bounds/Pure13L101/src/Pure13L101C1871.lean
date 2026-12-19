import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93928 : Forces 13 101 10 [3,1,0,8,0,0,6,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93929 : Forces 13 101 10 [3,1,9,8,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step157845 : Forces 13 101 11 [3,1,0,8,9,0,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step157846 : Forces 13 101 11 [3,1,10,8,9,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step240873 : Forces 13 101 12 [3,1,0,8,9,10,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240874 : Forces 13 101 12 [3,1,11,8,9,10,6,0,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step240875 : Forces 13 101 12 [3,1,0,8,9,10,6,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step336373 : Forces 13 101 13 [3,1,0,8,9,10,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336374 : Forces 13 101 13 [3,1,12,8,9,10,6,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397372 : Forces 13 101 14 [3,1,0,8,9,10,6,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397373 : Forces 13 101 14 [3,1,13,8,9,10,6,12,11,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step429638 : Forces 13 101 15 [3,1,0,8,9,10,6,12,11,13,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step429639 : Forces 13 101 15 [3,1,14,8,9,10,6,12,11,13,2,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step397374 : Forces 13 101 14 [3,1,0,8,9,10,6,12,11,13,2,5] [] Required := by
  refine splitGap ?_ step429638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336375 : Forces 13 101 13 [3,1,0,8,9,10,6,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step397372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336376 : Forces 13 101 13 [3,1,0,8,9,10,6,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240876 : Forces 13 101 12 [3,1,0,8,9,10,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336375⟩, True.intro⟩, step336376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336377 : Forces 13 101 13 [3,1,0,8,9,10,6,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step336378 : Forces 13 101 13 [3,1,12,8,9,10,6,0,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336379 : Forces 13 101 13 [3,1,0,8,9,10,6,12,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step336380 : Forces 13 101 13 [3,1,0,8,9,10,6,0,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step240877 : Forces 13 101 12 [3,1,0,8,9,10,6,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step336377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336379⟩, step336380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157847 : Forces 13 101 11 [3,1,0,8,9,10,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240875⟩, step240876⟩, step240877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240878 : Forces 13 101 12 [3,1,0,8,9,0,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240879 : Forces 13 101 12 [3,1,11,8,9,0,6,10,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step240880 : Forces 13 101 12 [3,1,0,8,9,11,6,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step240881 : Forces 13 101 12 [3,1,0,8,9,0,6,10,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step336381 : Forces 13 101 13 [3,1,0,8,9,0,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step336382 : Forces 13 101 13 [3,1,12,8,9,0,6,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336383 : Forces 13 101 13 [3,1,0,8,9,12,6,10,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336384 : Forces 13 101 13 [3,1,0,8,9,0,6,10,12,11,2,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step240882 : Forces 13 101 12 [3,1,0,8,9,0,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step336381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336382⟩, True.intro⟩, True.intro⟩, step336383⟩, True.intro⟩, True.intro⟩, step336384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157848 : Forces 13 101 11 [3,1,0,8,9,0,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240879⟩, True.intro⟩, True.intro⟩, step240880⟩, True.intro⟩, True.intro⟩, step240881⟩, step240882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240883 : Forces 13 101 12 [3,1,0,8,9,0,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240884 : Forces 13 101 12 [3,1,11,8,9,0,6,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step240885 : Forces 13 101 12 [3,1,0,8,9,11,6,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step240886 : Forces 13 101 12 [3,1,0,8,9,0,6,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step336385 : Forces 13 101 13 [3,1,0,8,9,0,6,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step336386 : Forces 13 101 13 [3,1,12,8,9,0,6,0,10,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336387 : Forces 13 101 13 [3,1,0,8,9,12,6,0,10,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336388 : Forces 13 101 13 [3,1,0,8,9,0,6,12,10,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step240887 : Forces 13 101 12 [3,1,0,8,9,0,6,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step336385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336386⟩, True.intro⟩, True.intro⟩, step336387⟩, True.intro⟩, step336388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157849 : Forces 13 101 11 [3,1,0,8,9,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240884⟩, True.intro⟩, True.intro⟩, step240885⟩, True.intro⟩, step240886⟩, True.intro⟩, step240887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157850 : Forces 13 101 11 [3,1,0,8,9,0,6,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step93930 : Forces 13 101 10 [3,1,0,8,9,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157846⟩, True.intro⟩, True.intro⟩, step157847⟩, True.intro⟩, step157848⟩, step157849⟩, step157850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157851 : Forces 13 101 11 [3,1,0,8,0,9,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step157852 : Forces 13 101 11 [3,1,10,8,0,9,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step240888 : Forces 13 101 12 [3,1,0,8,10,9,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240889 : Forces 13 101 12 [3,1,11,8,10,9,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336389 : Forces 13 101 13 [3,1,0,8,10,9,6,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336390 : Forces 13 101 13 [3,1,12,8,10,9,6,11,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step397375 : Forces 13 101 14 [3,1,0,8,10,9,6,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397376 : Forces 13 101 14 [3,1,13,8,10,9,6,11,12,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step397377 : Forces 13 101 14 [3,1,0,8,10,9,6,11,12,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336391 : Forces 13 101 13 [3,1,0,8,10,9,6,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step397375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336392 : Forces 13 101 13 [3,1,0,8,10,9,6,11,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240890 : Forces 13 101 12 [3,1,0,8,10,9,6,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step336389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336391⟩, step336392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336393 : Forces 13 101 13 [3,1,0,8,10,9,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336394 : Forces 13 101 13 [3,1,12,8,10,9,6,0,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336395 : Forces 13 101 13 [3,1,0,8,10,9,6,12,11,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step336396 : Forces 13 101 13 [3,1,0,8,10,9,6,0,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step240891 : Forces 13 101 12 [3,1,0,8,10,9,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336395⟩, True.intro⟩, step336396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240892 : Forces 13 101 12 [3,1,0,8,10,9,6,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157853 : Forces 13 101 11 [3,1,0,8,10,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240890⟩, step240891⟩, step240892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240893 : Forces 13 101 12 [3,1,0,8,0,9,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240894 : Forces 13 101 12 [3,1,11,8,0,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336397 : Forces 13 101 13 [3,1,0,8,11,9,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336398 : Forces 13 101 13 [3,1,12,8,11,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336399 : Forces 13 101 13 [3,1,0,8,11,9,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336400 : Forces 13 101 13 [3,1,0,8,11,9,6,10,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240895 : Forces 13 101 12 [3,1,0,8,11,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step336397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336399⟩, step336400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336401 : Forces 13 101 13 [3,1,0,8,0,9,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336402 : Forces 13 101 13 [3,1,12,8,0,9,6,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step336403 : Forces 13 101 13 [3,1,0,8,12,9,6,10,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step336404 : Forces 13 101 13 [3,1,0,8,0,9,6,10,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240896 : Forces 13 101 12 [3,1,0,8,0,9,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336402⟩, True.intro⟩, step336403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336405 : Forces 13 101 13 [3,1,0,8,0,9,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336406 : Forces 13 101 13 [3,1,12,8,0,9,6,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429640 : Forces 13 101 15 [3,1,0,8,12,9,6,10,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429641 : Forces 13 101 15 [3,1,14,8,12,9,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429642 : Forces 13 101 15 [3,1,0,8,12,9,6,10,14,11,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step397378 : Forces 13 101 14 [3,1,0,8,12,9,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step429640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336407 : Forces 13 101 13 [3,1,0,8,12,9,6,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397378
  decide +kernel

theorem step336408 : Forces 13 101 13 [3,1,0,8,0,9,6,10,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240897 : Forces 13 101 12 [3,1,0,8,0,9,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step336405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336406⟩, True.intro⟩, step336407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157854 : Forces 13 101 11 [3,1,0,8,0,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240894⟩, True.intro⟩, step240895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240896⟩, step240897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240898 : Forces 13 101 12 [3,1,0,8,0,9,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240899 : Forces 13 101 12 [3,1,11,8,0,9,6,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336409 : Forces 13 101 13 [3,1,0,8,11,9,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336410 : Forces 13 101 13 [3,1,12,8,11,9,6,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step336411 : Forces 13 101 13 [3,1,0,8,11,9,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336412 : Forces 13 101 13 [3,1,0,8,11,9,6,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240900 : Forces 13 101 12 [3,1,0,8,11,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336411⟩, True.intro⟩, step336412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336413 : Forces 13 101 13 [3,1,0,8,0,9,6,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336414 : Forces 13 101 13 [3,1,12,8,0,9,6,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step336415 : Forces 13 101 13 [3,1,0,8,12,9,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step336416 : Forces 13 101 13 [3,1,0,8,0,9,6,11,10,12,2,5] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step240901 : Forces 13 101 12 [3,1,0,8,0,9,6,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step336413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336414⟩, True.intro⟩, step336415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240902 : Forces 13 101 12 [3,1,0,8,0,9,6,0,10,11,2,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157855 : Forces 13 101 11 [3,1,0,8,0,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240899⟩, True.intro⟩, step240900⟩, True.intro⟩, True.intro⟩, step240901⟩, True.intro⟩, step240902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157856 : Forces 13 101 11 [3,1,0,8,0,9,6,0,0,10,2,5] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step93931 : Forces 13 101 10 [3,1,0,8,0,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157852⟩, True.intro⟩, step157853⟩, True.intro⟩, True.intro⟩, step157854⟩, step157855⟩, step157856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157857 : Forces 13 101 11 [3,1,0,8,0,0,6,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157858 : Forces 13 101 11 [3,1,10,8,0,0,6,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step240903 : Forces 13 101 12 [3,1,0,8,10,0,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240904 : Forces 13 101 12 [3,1,11,8,10,0,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336417 : Forces 13 101 13 [3,1,0,8,10,11,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336418 : Forces 13 101 13 [3,1,12,8,10,11,6,9,0,0,2,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step336419 : Forces 13 101 13 [3,1,0,8,10,11,6,9,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step397379 : Forces 13 101 14 [3,1,0,8,10,11,6,9,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397380 : Forces 13 101 14 [3,1,13,8,10,11,6,9,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397381 : Forces 13 101 14 [3,1,0,8,10,11,6,9,13,12,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step336420 : Forces 13 101 13 [3,1,0,8,10,11,6,9,0,12,2,5] [] Required := by
  refine splitGap ?_ step397379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240905 : Forces 13 101 12 [3,1,0,8,10,11,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336419⟩, step336420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240906 : Forces 13 101 12 [3,1,0,8,10,0,6,9,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step240907 : Forces 13 101 12 [3,1,0,8,10,0,6,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157859 : Forces 13 101 11 [3,1,0,8,10,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240904⟩, True.intro⟩, True.intro⟩, step240905⟩, True.intro⟩, True.intro⟩, step240906⟩, step240907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240908 : Forces 13 101 12 [3,1,0,8,0,10,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240909 : Forces 13 101 12 [3,1,11,8,0,10,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336421 : Forces 13 101 13 [3,1,0,8,11,10,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336422 : Forces 13 101 13 [3,1,12,8,11,10,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336423 : Forces 13 101 13 [3,1,0,8,11,10,6,9,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step336424 : Forces 13 101 13 [3,1,0,8,11,10,6,9,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240910 : Forces 13 101 12 [3,1,0,8,11,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336423⟩, step336424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336425 : Forces 13 101 13 [3,1,0,8,0,10,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336426 : Forces 13 101 13 [3,1,12,8,0,10,6,9,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step336427 : Forces 13 101 13 [3,1,0,8,12,10,6,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336428 : Forces 13 101 13 [3,1,0,8,0,10,6,9,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240911 : Forces 13 101 12 [3,1,0,8,0,10,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336426⟩, True.intro⟩, step336427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336429 : Forces 13 101 13 [3,1,0,8,0,10,6,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336430 : Forces 13 101 13 [3,1,12,8,0,10,6,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429643 : Forces 13 101 15 [3,1,0,8,12,10,6,9,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429644 : Forces 13 101 15 [3,1,14,8,12,10,6,9,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429645 : Forces 13 101 15 [3,1,0,8,12,10,6,9,14,11,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step397382 : Forces 13 101 14 [3,1,0,8,12,10,6,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step429643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336431 : Forces 13 101 13 [3,1,0,8,12,10,6,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397382
  decide +kernel

theorem step336432 : Forces 13 101 13 [3,1,0,8,0,10,6,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step240912 : Forces 13 101 12 [3,1,0,8,0,10,6,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step336429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336430⟩, True.intro⟩, step336431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157860 : Forces 13 101 11 [3,1,0,8,0,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240909⟩, True.intro⟩, step240910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240911⟩, step240912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240913 : Forces 13 101 12 [3,1,0,8,0,0,6,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step240914 : Forces 13 101 12 [3,1,11,8,0,0,6,9,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step240915 : Forces 13 101 12 [3,1,0,8,11,0,6,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336433 : Forces 13 101 13 [3,1,0,8,0,11,6,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336434 : Forces 13 101 13 [3,1,12,8,0,11,6,9,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step397383 : Forces 13 101 14 [3,1,0,8,12,11,6,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397384 : Forces 13 101 14 [3,1,13,8,12,11,6,9,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step397385 : Forces 13 101 14 [3,1,0,8,12,11,6,9,10,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336435 : Forces 13 101 13 [3,1,0,8,12,11,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step397383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336436 : Forces 13 101 13 [3,1,0,8,0,11,6,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240916 : Forces 13 101 12 [3,1,0,8,0,11,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step336433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336434⟩, True.intro⟩, step336435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240917 : Forces 13 101 12 [3,1,0,8,0,0,6,9,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157861 : Forces 13 101 11 [3,1,0,8,0,0,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240914⟩, True.intro⟩, step240915⟩, step240916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240918 : Forces 13 101 12 [3,1,0,8,0,0,6,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step240919 : Forces 13 101 12 [3,1,11,8,0,0,6,9,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step397386 : Forces 13 101 14 [3,1,0,8,11,0,6,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397387 : Forces 13 101 14 [3,1,13,8,11,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397388 : Forces 13 101 14 [3,1,0,8,11,13,6,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step397389 : Forces 13 101 14 [3,1,0,8,11,0,6,9,13,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step336437 : Forces 13 101 13 [3,1,0,8,11,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step397386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397387⟩, True.intro⟩, True.intro⟩, step397388⟩, True.intro⟩, True.intro⟩, step397389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240920 : Forces 13 101 12 [3,1,0,8,11,0,6,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336437
  decide +kernel

theorem step240921 : Forces 13 101 12 [3,1,0,8,0,11,6,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step240922 : Forces 13 101 12 [3,1,0,8,0,0,6,9,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157862 : Forces 13 101 11 [3,1,0,8,0,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step240918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240919⟩, True.intro⟩, step240920⟩, step240921⟩, True.intro⟩, True.intro⟩, step240922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93932 : Forces 13 101 10 [3,1,0,8,0,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157858⟩, True.intro⟩, step157859⟩, step157860⟩, True.intro⟩, True.intro⟩, step157861⟩, step157862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157863 : Forces 13 101 11 [3,1,0,8,0,0,6,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157864 : Forces 13 101 11 [3,1,10,8,0,0,6,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step240923 : Forces 13 101 12 [3,1,0,8,10,0,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240924 : Forces 13 101 12 [3,1,11,8,10,0,6,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step336438 : Forces 13 101 13 [3,1,0,8,10,11,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336439 : Forces 13 101 13 [3,1,12,8,10,11,6,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step336440 : Forces 13 101 13 [3,1,0,8,10,11,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step336441 : Forces 13 101 13 [3,1,0,8,10,11,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step240925 : Forces 13 101 12 [3,1,0,8,10,11,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336440⟩, True.intro⟩, step336441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240926 : Forces 13 101 12 [3,1,0,8,10,0,6,11,9,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step240927 : Forces 13 101 12 [3,1,0,8,10,0,6,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step157865 : Forces 13 101 11 [3,1,0,8,10,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240924⟩, True.intro⟩, True.intro⟩, step240925⟩, True.intro⟩, step240926⟩, True.intro⟩, step240927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240928 : Forces 13 101 12 [3,1,0,8,0,10,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240929 : Forces 13 101 12 [3,1,11,8,0,10,6,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step336442 : Forces 13 101 13 [3,1,0,8,11,10,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336443 : Forces 13 101 13 [3,1,12,8,11,10,6,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336444 : Forces 13 101 13 [3,1,0,8,11,10,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step336445 : Forces 13 101 13 [3,1,0,8,11,10,6,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240930 : Forces 13 101 12 [3,1,0,8,11,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336444⟩, True.intro⟩, step336445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336446 : Forces 13 101 13 [3,1,0,8,0,10,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336447 : Forces 13 101 13 [3,1,12,8,0,10,6,11,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step336448 : Forces 13 101 13 [3,1,0,8,12,10,6,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336449 : Forces 13 101 13 [3,1,0,8,0,10,6,11,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step240931 : Forces 13 101 12 [3,1,0,8,0,10,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336447⟩, True.intro⟩, step336448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240932 : Forces 13 101 12 [3,1,0,8,0,10,6,0,9,11,2,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157866 : Forces 13 101 11 [3,1,0,8,0,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240929⟩, True.intro⟩, step240930⟩, True.intro⟩, True.intro⟩, step240931⟩, True.intro⟩, step240932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240933 : Forces 13 101 12 [3,1,0,8,0,0,6,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step240934 : Forces 13 101 12 [3,1,11,8,0,0,6,10,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step240935 : Forces 13 101 12 [3,1,0,8,11,0,6,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336450 : Forces 13 101 13 [3,1,0,8,0,11,6,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336451 : Forces 13 101 13 [3,1,12,8,0,11,6,10,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397390 : Forces 13 101 14 [3,1,0,8,12,11,6,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397391 : Forces 13 101 14 [3,1,13,8,12,11,6,10,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step397392 : Forces 13 101 14 [3,1,0,8,12,11,6,10,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336452 : Forces 13 101 13 [3,1,0,8,12,11,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step397390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336453 : Forces 13 101 13 [3,1,0,8,0,11,6,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240936 : Forces 13 101 12 [3,1,0,8,0,11,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step336450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336451⟩, True.intro⟩, step336452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240937 : Forces 13 101 12 [3,1,0,8,0,0,6,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157867 : Forces 13 101 11 [3,1,0,8,0,0,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step240933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240934⟩, True.intro⟩, step240935⟩, step240936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157868 : Forces 13 101 11 [3,1,0,8,0,0,6,0,9,10,2,5] [] Required := by
  refine priced 9999 [(121,p 0x64c41caa641482c518828c2),(182,p 0x64c41c89e39482c518828c2),(1212,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step93933 : Forces 13 101 10 [3,1,0,8,0,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157864⟩, True.intro⟩, step157865⟩, step157866⟩, True.intro⟩, step157867⟩, True.intro⟩, step157868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157869 : Forces 13 101 11 [3,1,0,8,0,0,6,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157870 : Forces 13 101 11 [3,1,10,8,0,0,6,0,0,9,2,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step336454 : Forces 13 101 13 [3,1,0,8,10,0,6,0,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step336455 : Forces 13 101 13 [3,1,12,8,10,0,6,0,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step336456 : Forces 13 101 13 [3,1,0,8,10,12,6,0,0,9,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step336457 : Forces 13 101 13 [3,1,0,8,10,0,6,12,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step336458 : Forces 13 101 13 [3,1,0,8,10,0,6,0,12,9,2,5] [] Required := by
  refine priced 8 [(1,p 0x2e4a0e44731439882c518820c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step240938 : Forces 13 101 12 [3,1,0,8,10,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step336454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336455⟩, True.intro⟩, True.intro⟩, step336456⟩, True.intro⟩, step336457⟩, step336458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157871 : Forces 13 101 11 [3,1,0,8,10,0,6,0,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step240938
  decide +kernel

theorem step157872 : Forces 13 101 11 [3,1,0,8,0,10,6,0,0,9,2,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step157873 : Forces 13 101 11 [3,1,0,8,0,0,6,10,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step157874 : Forces 13 101 11 [3,1,0,8,0,0,6,0,10,9,2,5] [] Required := by
  refine priced 9999 [(121,p 0x64c41caa641482c518828c2),(182,p 0x64c41c89e39482c518828c2),(1212,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step93934 : Forces 13 101 10 [3,1,0,8,0,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step157869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157870⟩, True.intro⟩, step157871⟩, step157872⟩, True.intro⟩, step157873⟩, step157874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45791 : Forces 13 101 9 [3,1,0,8,0,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93929⟩, True.intro⟩, step93930⟩, step93931⟩, True.intro⟩, step93932⟩, step93933⟩, step93934⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
