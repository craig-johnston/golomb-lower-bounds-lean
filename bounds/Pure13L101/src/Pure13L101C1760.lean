import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44129 : Forces 13 101 9 [2,1,0,7,0,0,6,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44130 : Forces 13 101 9 [2,1,8,7,0,0,6,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154494 : Forces 13 101 11 [2,1,0,7,8,0,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step154495 : Forces 13 101 11 [2,1,10,7,8,0,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step236077 : Forces 13 101 12 [2,1,0,7,8,10,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step236078 : Forces 13 101 12 [2,1,11,7,8,10,6,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step236079 : Forces 13 101 12 [2,1,0,7,8,10,6,11,0,0,4,5] [] Required := by
  refine priced 10000 [(741,p 0x32c96940a49c4a4c2c518828c2),(370,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step331688 : Forces 13 101 13 [2,1,0,7,8,10,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331689 : Forces 13 101 13 [2,1,12,7,8,10,6,0,11,0,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step331690 : Forces 13 101 13 [2,1,0,7,8,10,6,12,11,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331691 : Forces 13 101 13 [2,1,0,7,8,10,6,0,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236080 : Forces 13 101 12 [2,1,0,7,8,10,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331690⟩, True.intro⟩, step331691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236081 : Forces 13 101 12 [2,1,0,7,8,10,6,0,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154496 : Forces 13 101 11 [2,1,0,7,8,10,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step236077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236079⟩, step236080⟩, step236081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236082 : Forces 13 101 12 [2,1,0,7,8,0,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236083 : Forces 13 101 12 [2,1,11,7,8,0,6,10,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step236084 : Forces 13 101 12 [2,1,0,7,8,11,6,10,0,0,4,5] [] Required := by
  refine priced 10000 [(741,p 0x32c96940a49c4a4c2c518828c2),(370,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step236085 : Forces 13 101 12 [2,1,0,7,8,0,6,10,11,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step236086 : Forces 13 101 12 [2,1,0,7,8,0,6,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154497 : Forces 13 101 11 [2,1,0,7,8,0,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step236082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236083⟩, True.intro⟩, True.intro⟩, step236084⟩, True.intro⟩, True.intro⟩, step236085⟩, step236086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236087 : Forces 13 101 12 [2,1,0,7,8,0,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236088 : Forces 13 101 12 [2,1,11,7,8,0,6,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step331692 : Forces 13 101 13 [2,1,0,7,8,11,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331693 : Forces 13 101 13 [2,1,12,7,8,11,6,0,10,0,4,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step331694 : Forces 13 101 13 [2,1,0,7,8,11,6,12,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step331695 : Forces 13 101 13 [2,1,0,7,8,11,6,0,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step236089 : Forces 13 101 12 [2,1,0,7,8,11,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331694⟩, True.intro⟩, step331695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236090 : Forces 13 101 12 [2,1,0,7,8,0,6,11,10,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step236091 : Forces 13 101 12 [2,1,0,7,8,0,6,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step154498 : Forces 13 101 11 [2,1,0,7,8,0,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step236087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236088⟩, True.intro⟩, True.intro⟩, step236089⟩, True.intro⟩, step236090⟩, True.intro⟩, step236091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236092 : Forces 13 101 12 [2,1,0,7,8,0,6,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236093 : Forces 13 101 12 [2,1,11,7,8,0,6,0,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step236094 : Forces 13 101 12 [2,1,0,7,8,11,6,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step331696 : Forces 13 101 13 [2,1,0,7,8,0,6,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331697 : Forces 13 101 13 [2,1,12,7,8,0,6,11,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395512 : Forces 13 101 14 [2,1,0,7,8,12,6,11,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395513 : Forces 13 101 14 [2,1,13,7,8,12,6,11,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395514 : Forces 13 101 14 [2,1,0,7,8,12,6,11,13,10,4,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step331698 : Forces 13 101 13 [2,1,0,7,8,12,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step395512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331699 : Forces 13 101 13 [2,1,0,7,8,0,6,11,12,10,4,5] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step236095 : Forces 13 101 12 [2,1,0,7,8,0,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step331696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331697⟩, True.intro⟩, True.intro⟩, step331698⟩, True.intro⟩, True.intro⟩, step331699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331700 : Forces 13 101 13 [2,1,0,7,8,0,6,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331701 : Forces 13 101 13 [2,1,12,7,8,0,6,0,11,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395515 : Forces 13 101 14 [2,1,0,7,8,12,6,0,11,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step395516 : Forces 13 101 14 [2,1,13,7,8,12,6,0,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395517 : Forces 13 101 14 [2,1,0,7,8,12,6,13,11,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step331702 : Forces 13 101 13 [2,1,0,7,8,12,6,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step395515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331703 : Forces 13 101 13 [2,1,0,7,8,0,6,12,11,10,4,5] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step236096 : Forces 13 101 12 [2,1,0,7,8,0,6,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step331700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331701⟩, True.intro⟩, True.intro⟩, step331702⟩, True.intro⟩, step331703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154499 : Forces 13 101 11 [2,1,0,7,8,0,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step236092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236093⟩, True.intro⟩, True.intro⟩, step236094⟩, True.intro⟩, step236095⟩, step236096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91201 : Forces 13 101 10 [2,1,0,7,8,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154495⟩, True.intro⟩, True.intro⟩, step154496⟩, True.intro⟩, step154497⟩, step154498⟩, step154499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44131 : Forces 13 101 9 [2,1,0,7,8,0,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91201
  decide +kernel

theorem step154500 : Forces 13 101 11 [2,1,0,7,0,8,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154501 : Forces 13 101 11 [2,1,10,7,0,8,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step236097 : Forces 13 101 12 [2,1,0,7,10,8,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step236098 : Forces 13 101 12 [2,1,11,7,10,8,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step236099 : Forces 13 101 12 [2,1,0,7,10,8,6,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step331704 : Forces 13 101 13 [2,1,0,7,10,8,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331705 : Forces 13 101 13 [2,1,12,7,10,8,6,0,11,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step331706 : Forces 13 101 13 [2,1,0,7,10,8,6,12,11,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331707 : Forces 13 101 13 [2,1,0,7,10,8,6,0,11,12,4,5] [] Required := by
  refine priced 6 [(1,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step236100 : Forces 13 101 12 [2,1,0,7,10,8,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331706⟩, True.intro⟩, step331707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331708 : Forces 13 101 13 [2,1,0,7,10,8,6,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step331709 : Forces 13 101 13 [2,1,12,7,10,8,6,0,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331710 : Forces 13 101 13 [2,1,0,7,10,8,6,12,0,11,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331711 : Forces 13 101 13 [2,1,0,7,10,8,6,0,12,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step236101 : Forces 13 101 12 [2,1,0,7,10,8,6,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step331708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331710⟩, step331711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154502 : Forces 13 101 11 [2,1,0,7,10,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step236097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236099⟩, step236100⟩, step236101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236102 : Forces 13 101 12 [2,1,0,7,0,8,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236103 : Forces 13 101 12 [2,1,11,7,0,8,6,10,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331712 : Forces 13 101 13 [2,1,0,7,11,8,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331713 : Forces 13 101 13 [2,1,12,7,11,8,6,10,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step395518 : Forces 13 101 14 [2,1,0,7,11,8,6,10,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395519 : Forces 13 101 14 [2,1,13,7,11,8,6,10,12,0,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step395520 : Forces 13 101 14 [2,1,0,7,11,8,6,10,12,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step331714 : Forces 13 101 13 [2,1,0,7,11,8,6,10,12,0,4,5] [] Required := by
  refine splitGap ?_ step395518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331715 : Forces 13 101 13 [2,1,0,7,11,8,6,10,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236104 : Forces 13 101 12 [2,1,0,7,11,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step331712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331714⟩, step331715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331716 : Forces 13 101 13 [2,1,0,7,0,8,6,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331717 : Forces 13 101 13 [2,1,12,7,0,8,6,10,11,0,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x314a1e2948),(1666,p 0xc528314a)] ?_
  decide +kernel

theorem step331718 : Forces 13 101 13 [2,1,0,7,12,8,6,10,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331719 : Forces 13 101 13 [2,1,0,7,0,8,6,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step236105 : Forces 13 101 12 [2,1,0,7,0,8,6,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step331716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331717⟩, True.intro⟩, step331718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331720 : Forces 13 101 13 [2,1,0,7,0,8,6,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331721 : Forces 13 101 13 [2,1,12,7,0,8,6,10,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331722 : Forces 13 101 13 [2,1,0,7,12,8,6,10,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step395521 : Forces 13 101 14 [2,1,0,7,0,8,6,10,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395522 : Forces 13 101 14 [2,1,13,7,0,8,6,10,12,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step395523 : Forces 13 101 14 [2,1,0,7,13,8,6,10,12,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331723 : Forces 13 101 13 [2,1,0,7,0,8,6,10,12,11,4,5] [] Required := by
  refine splitGap ?_ step395521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395522⟩, True.intro⟩, step395523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236106 : Forces 13 101 12 [2,1,0,7,0,8,6,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step331720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331721⟩, True.intro⟩, step331722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154503 : Forces 13 101 11 [2,1,0,7,0,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step236102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236103⟩, True.intro⟩, step236104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236105⟩, step236106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236107 : Forces 13 101 12 [2,1,0,7,0,8,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236108 : Forces 13 101 12 [2,1,11,7,0,8,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331724 : Forces 13 101 13 [2,1,0,7,11,8,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331725 : Forces 13 101 13 [2,1,12,7,11,8,6,0,10,0,4,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step331726 : Forces 13 101 13 [2,1,0,7,11,8,6,12,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331727 : Forces 13 101 13 [2,1,0,7,11,8,6,0,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step236109 : Forces 13 101 12 [2,1,0,7,11,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331726⟩, True.intro⟩, step331727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331728 : Forces 13 101 13 [2,1,0,7,0,8,6,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331729 : Forces 13 101 13 [2,1,12,7,0,8,6,11,10,0,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x314a1e2948),(1666,p 0xc528314a)] ?_
  decide +kernel

theorem step331730 : Forces 13 101 13 [2,1,0,7,12,8,6,11,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331731 : Forces 13 101 13 [2,1,0,7,0,8,6,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step236110 : Forces 13 101 12 [2,1,0,7,0,8,6,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step331728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331729⟩, True.intro⟩, step331730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236111 : Forces 13 101 12 [2,1,0,7,0,8,6,0,10,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154504 : Forces 13 101 11 [2,1,0,7,0,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step236107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236108⟩, True.intro⟩, step236109⟩, True.intro⟩, True.intro⟩, step236110⟩, True.intro⟩, step236111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154505 : Forces 13 101 11 [2,1,0,7,0,8,6,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91202 : Forces 13 101 10 [2,1,0,7,0,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154501⟩, True.intro⟩, step154502⟩, True.intro⟩, True.intro⟩, step154503⟩, step154504⟩, step154505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44132 : Forces 13 101 9 [2,1,0,7,0,8,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91202
  decide +kernel

theorem step154506 : Forces 13 101 11 [2,1,0,7,0,0,6,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154507 : Forces 13 101 11 [2,1,10,7,0,0,6,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step236112 : Forces 13 101 12 [2,1,0,7,10,0,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236113 : Forces 13 101 12 [2,1,11,7,10,0,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236114 : Forces 13 101 12 [2,1,0,7,10,11,6,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step236115 : Forces 13 101 12 [2,1,0,7,10,0,6,8,11,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step331732 : Forces 13 101 13 [2,1,0,7,10,0,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331733 : Forces 13 101 13 [2,1,12,7,10,0,6,8,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step395524 : Forces 13 101 14 [2,1,0,7,10,12,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395525 : Forces 13 101 14 [2,1,13,7,10,12,6,8,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step395526 : Forces 13 101 14 [2,1,0,7,10,12,6,8,13,11,4,5] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step331734 : Forces 13 101 13 [2,1,0,7,10,12,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step395524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331735 : Forces 13 101 13 [2,1,0,7,10,0,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step236116 : Forces 13 101 12 [2,1,0,7,10,0,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331733⟩, True.intro⟩, True.intro⟩, step331734⟩, True.intro⟩, True.intro⟩, step331735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154508 : Forces 13 101 11 [2,1,0,7,10,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step236112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236113⟩, True.intro⟩, True.intro⟩, step236114⟩, True.intro⟩, True.intro⟩, step236115⟩, step236116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236117 : Forces 13 101 12 [2,1,0,7,0,10,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236118 : Forces 13 101 12 [2,1,11,7,0,10,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step331736 : Forces 13 101 13 [2,1,0,7,11,10,6,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331737 : Forces 13 101 13 [2,1,12,7,11,10,6,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step331738 : Forces 13 101 13 [2,1,0,7,11,10,6,8,12,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step331739 : Forces 13 101 13 [2,1,0,7,11,10,6,8,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236119 : Forces 13 101 12 [2,1,0,7,11,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step331736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331738⟩, step331739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331740 : Forces 13 101 13 [2,1,0,7,0,10,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331741 : Forces 13 101 13 [2,1,12,7,0,10,6,8,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step331742 : Forces 13 101 13 [2,1,0,7,12,10,6,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331743 : Forces 13 101 13 [2,1,0,7,0,10,6,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236120 : Forces 13 101 12 [2,1,0,7,0,10,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331741⟩, True.intro⟩, step331742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331744 : Forces 13 101 13 [2,1,0,7,0,10,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331745 : Forces 13 101 13 [2,1,12,7,0,10,6,8,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step395527 : Forces 13 101 14 [2,1,0,7,12,10,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395528 : Forces 13 101 14 [2,1,13,7,12,10,6,8,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step395529 : Forces 13 101 14 [2,1,0,7,12,10,6,8,13,11,4,5] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step331746 : Forces 13 101 13 [2,1,0,7,12,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step395527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331747 : Forces 13 101 13 [2,1,0,7,0,10,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step236121 : Forces 13 101 12 [2,1,0,7,0,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331745⟩, True.intro⟩, step331746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154509 : Forces 13 101 11 [2,1,0,7,0,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step236117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236118⟩, True.intro⟩, step236119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236120⟩, step236121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236122 : Forces 13 101 12 [2,1,0,7,0,0,6,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step236123 : Forces 13 101 12 [2,1,11,7,0,0,6,8,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step236124 : Forces 13 101 12 [2,1,0,7,11,0,6,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331748 : Forces 13 101 13 [2,1,0,7,0,11,6,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331749 : Forces 13 101 13 [2,1,12,7,0,11,6,8,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step331750 : Forces 13 101 13 [2,1,0,7,12,11,6,8,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step331751 : Forces 13 101 13 [2,1,0,7,0,11,6,8,10,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step236125 : Forces 13 101 12 [2,1,0,7,0,11,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step331748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331749⟩, True.intro⟩, step331750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236126 : Forces 13 101 12 [2,1,0,7,0,0,6,8,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154510 : Forces 13 101 11 [2,1,0,7,0,0,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step236122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236123⟩, True.intro⟩, step236124⟩, step236125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154511 : Forces 13 101 11 [2,1,0,7,0,0,6,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step91203 : Forces 13 101 10 [2,1,0,7,0,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154507⟩, True.intro⟩, step154508⟩, step154509⟩, True.intro⟩, True.intro⟩, step154510⟩, step154511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44133 : Forces 13 101 9 [2,1,0,7,0,0,6,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91203
  decide +kernel

theorem step154512 : Forces 13 101 11 [2,1,0,7,0,0,6,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154513 : Forces 13 101 11 [2,1,10,7,0,0,6,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step236127 : Forces 13 101 12 [2,1,0,7,10,0,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236128 : Forces 13 101 12 [2,1,11,7,10,0,6,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step236129 : Forces 13 101 12 [2,1,0,7,10,11,6,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step236130 : Forces 13 101 12 [2,1,0,7,10,0,6,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step331752 : Forces 13 101 13 [2,1,0,7,10,0,6,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331753 : Forces 13 101 13 [2,1,12,7,10,0,6,0,8,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331754 : Forces 13 101 13 [2,1,0,7,10,12,6,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step331755 : Forces 13 101 13 [2,1,0,7,10,0,6,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step236131 : Forces 13 101 12 [2,1,0,7,10,0,6,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step331752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331753⟩, True.intro⟩, True.intro⟩, step331754⟩, True.intro⟩, step331755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154514 : Forces 13 101 11 [2,1,0,7,10,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step236127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236128⟩, True.intro⟩, True.intro⟩, step236129⟩, True.intro⟩, step236130⟩, True.intro⟩, step236131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236132 : Forces 13 101 12 [2,1,0,7,0,10,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236133 : Forces 13 101 12 [2,1,11,7,0,10,6,0,8,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step331756 : Forces 13 101 13 [2,1,0,7,11,10,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331757 : Forces 13 101 13 [2,1,12,7,11,10,6,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step331758 : Forces 13 101 13 [2,1,0,7,11,10,6,12,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331759 : Forces 13 101 13 [2,1,0,7,11,10,6,0,8,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236134 : Forces 13 101 12 [2,1,0,7,11,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331758⟩, True.intro⟩, step331759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331760 : Forces 13 101 13 [2,1,0,7,0,10,6,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331761 : Forces 13 101 13 [2,1,12,7,0,10,6,11,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step331762 : Forces 13 101 13 [2,1,0,7,12,10,6,11,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331763 : Forces 13 101 13 [2,1,0,7,0,10,6,11,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236135 : Forces 13 101 12 [2,1,0,7,0,10,6,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331761⟩, True.intro⟩, step331762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236136 : Forces 13 101 12 [2,1,0,7,0,10,6,0,8,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154515 : Forces 13 101 11 [2,1,0,7,0,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step236132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236133⟩, True.intro⟩, step236134⟩, True.intro⟩, True.intro⟩, step236135⟩, True.intro⟩, step236136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236137 : Forces 13 101 12 [2,1,0,7,0,0,6,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step236138 : Forces 13 101 12 [2,1,11,7,0,0,6,10,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step236139 : Forces 13 101 12 [2,1,0,7,11,0,6,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331764 : Forces 13 101 13 [2,1,0,7,0,11,6,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331765 : Forces 13 101 13 [2,1,12,7,0,11,6,10,8,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x325a923462902946)] ?_
  decide +kernel

theorem step331766 : Forces 13 101 13 [2,1,0,7,12,11,6,10,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step331767 : Forces 13 101 13 [2,1,0,7,0,11,6,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236140 : Forces 13 101 12 [2,1,0,7,0,11,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step331764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331765⟩, True.intro⟩, step331766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236141 : Forces 13 101 12 [2,1,0,7,0,0,6,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154516 : Forces 13 101 11 [2,1,0,7,0,0,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step236137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236138⟩, True.intro⟩, step236139⟩, step236140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154517 : Forces 13 101 11 [2,1,0,7,0,0,6,0,8,10,4,5] [] Required := by
  refine priced 9996 [(370,p 0x64b41c9a239482c518828c2),(1111,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91204 : Forces 13 101 10 [2,1,0,7,0,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154513⟩, True.intro⟩, step154514⟩, step154515⟩, True.intro⟩, step154516⟩, True.intro⟩, step154517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44134 : Forces 13 101 9 [2,1,0,7,0,0,6,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91204
  decide +kernel

theorem step154518 : Forces 13 101 11 [2,1,0,7,0,0,6,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154519 : Forces 13 101 11 [2,1,10,7,0,0,6,0,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step154520 : Forces 13 101 11 [2,1,0,7,10,0,6,0,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step236142 : Forces 13 101 12 [2,1,0,7,0,10,6,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step236143 : Forces 13 101 12 [2,1,11,7,0,10,6,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395530 : Forces 13 101 14 [2,1,0,7,11,10,6,0,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step395531 : Forces 13 101 14 [2,1,13,7,11,10,6,0,0,8,4,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step428875 : Forces 13 101 15 [2,1,0,7,11,10,6,13,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428876 : Forces 13 101 15 [2,1,14,7,11,10,6,13,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428877 : Forces 13 101 15 [2,1,0,7,11,10,6,13,14,8,4,5] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step395532 : Forces 13 101 14 [2,1,0,7,11,10,6,13,0,8,4,5] [] Required := by
  refine splitGap ?_ step428875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395533 : Forces 13 101 14 [2,1,0,7,11,10,6,0,13,8,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step331768 : Forces 13 101 13 [2,1,0,7,11,10,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step395530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395532⟩, step395533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236144 : Forces 13 101 12 [2,1,0,7,11,10,6,0,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331768
  decide +kernel

theorem step236145 : Forces 13 101 12 [2,1,0,7,0,10,6,11,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step236146 : Forces 13 101 12 [2,1,0,7,0,10,6,0,11,8,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step154521 : Forces 13 101 11 [2,1,0,7,0,10,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step236142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236143⟩, True.intro⟩, step236144⟩, True.intro⟩, True.intro⟩, step236145⟩, step236146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236147 : Forces 13 101 12 [2,1,0,7,0,0,6,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step236148 : Forces 13 101 12 [2,1,11,7,0,0,6,10,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395534 : Forces 13 101 14 [2,1,0,7,11,0,6,10,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395535 : Forces 13 101 14 [2,1,13,7,11,0,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step428878 : Forces 13 101 15 [2,1,0,7,11,13,6,10,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428879 : Forces 13 101 15 [2,1,14,7,11,13,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428880 : Forces 13 101 15 [2,1,0,7,11,13,6,10,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step395536 : Forces 13 101 14 [2,1,0,7,11,13,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step428878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395537 : Forces 13 101 14 [2,1,0,7,11,0,6,10,13,8,4,5] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step331769 : Forces 13 101 13 [2,1,0,7,11,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step395534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395535⟩, True.intro⟩, True.intro⟩, step395536⟩, True.intro⟩, True.intro⟩, step395537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236149 : Forces 13 101 12 [2,1,0,7,11,0,6,10,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331769
  decide +kernel

theorem step236150 : Forces 13 101 12 [2,1,0,7,0,11,6,10,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step236151 : Forces 13 101 12 [2,1,0,7,0,0,6,10,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154522 : Forces 13 101 11 [2,1,0,7,0,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step236147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236148⟩, True.intro⟩, step236149⟩, step236150⟩, True.intro⟩, True.intro⟩, step236151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154523 : Forces 13 101 11 [2,1,0,7,0,0,6,0,10,8,4,5] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step91205 : Forces 13 101 10 [2,1,0,7,0,0,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step154518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154519⟩, True.intro⟩, step154520⟩, step154521⟩, True.intro⟩, step154522⟩, step154523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44135 : Forces 13 101 9 [2,1,0,7,0,0,6,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91205
  decide +kernel

theorem step19674 : Forces 13 101 8 [2,1,0,7,0,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44130⟩, True.intro⟩, step44131⟩, step44132⟩, True.intro⟩, step44133⟩, step44134⟩, step44135⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
