import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90407 : Forces 13 101 10 [1,7,0,0,0,0,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step153605 : Forces 13 101 11 [1,7,9,0,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step235086 : Forces 13 101 12 [1,7,9,10,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step330719 : Forces 13 101 13 [1,7,9,10,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step395265 : Forces 13 101 14 [1,7,9,10,11,12,6,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395266 : Forces 13 101 14 [1,7,9,10,11,12,6,13,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step395267 : Forces 13 101 14 [1,7,9,10,11,12,6,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330720 : Forces 13 101 13 [1,7,9,10,11,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395266⟩, True.intro⟩, step395267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330721 : Forces 13 101 13 [1,7,9,10,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330722 : Forces 13 101 13 [1,7,9,10,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step235087 : Forces 13 101 12 [1,7,9,10,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330720⟩, True.intro⟩, step330721⟩, True.intro⟩, step330722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235088 : Forces 13 101 12 [1,7,9,10,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step235089 : Forces 13 101 12 [1,7,9,10,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step235090 : Forces 13 101 12 [1,7,9,10,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153606 : Forces 13 101 11 [1,7,9,10,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235087⟩, step235088⟩, True.intro⟩, step235089⟩, True.intro⟩, step235090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235091 : Forces 13 101 12 [1,7,9,0,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step330723 : Forces 13 101 13 [1,7,9,11,10,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330724 : Forces 13 101 13 [1,7,9,11,10,12,6,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step330725 : Forces 13 101 13 [1,7,9,11,10,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step330726 : Forces 13 101 13 [1,7,9,11,10,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step235092 : Forces 13 101 12 [1,7,9,11,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330724⟩, True.intro⟩, step330725⟩, True.intro⟩, step330726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235093 : Forces 13 101 12 [1,7,9,0,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step235094 : Forces 13 101 12 [1,7,9,0,10,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step235095 : Forces 13 101 12 [1,7,9,0,10,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153607 : Forces 13 101 11 [1,7,9,0,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235092⟩, True.intro⟩, step235093⟩, True.intro⟩, step235094⟩, True.intro⟩, step235095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153608 : Forces 13 101 11 [1,7,9,0,0,10,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step153609 : Forces 13 101 11 [1,7,9,0,0,0,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step153610 : Forces 13 101 11 [1,7,9,0,0,0,6,0,4,10,3,2] [] Required := by
  refine collision 0 3 8 11 17 ?_
  decide +kernel

theorem step90408 : Forces 13 101 10 [1,7,9,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153606⟩, step153607⟩, step153608⟩, True.intro⟩, step153609⟩, True.intro⟩, step153610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153611 : Forces 13 101 11 [1,7,0,9,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step235096 : Forces 13 101 12 [1,7,10,9,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step330727 : Forces 13 101 13 [1,7,10,9,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330728 : Forces 13 101 13 [1,7,10,9,11,12,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330729 : Forces 13 101 13 [1,7,10,9,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step330730 : Forces 13 101 13 [1,7,10,9,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235097 : Forces 13 101 12 [1,7,10,9,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330728⟩, True.intro⟩, step330729⟩, True.intro⟩, step330730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235098 : Forces 13 101 12 [1,7,10,9,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step235099 : Forces 13 101 12 [1,7,10,9,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step235100 : Forces 13 101 12 [1,7,10,9,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153612 : Forces 13 101 11 [1,7,10,9,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235097⟩, step235098⟩, True.intro⟩, step235099⟩, True.intro⟩, step235100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235101 : Forces 13 101 12 [1,7,0,9,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step235102 : Forces 13 101 12 [1,7,11,9,10,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step330731 : Forces 13 101 13 [1,7,0,9,10,11,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330732 : Forces 13 101 13 [1,7,12,9,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step395268 : Forces 13 101 14 [1,7,0,9,10,11,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395269 : Forces 13 101 14 [1,7,13,9,10,11,6,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step395270 : Forces 13 101 14 [1,7,0,9,10,11,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330733 : Forces 13 101 13 [1,7,0,9,10,11,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330734 : Forces 13 101 13 [1,7,0,9,10,11,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235103 : Forces 13 101 12 [1,7,0,9,10,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330733⟩, True.intro⟩, step330734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330735 : Forces 13 101 13 [1,7,0,9,10,0,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330736 : Forces 13 101 13 [1,7,12,9,10,0,6,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step395271 : Forces 13 101 14 [1,7,0,9,10,12,6,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395272 : Forces 13 101 14 [1,7,13,9,10,12,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step395273 : Forces 13 101 14 [1,7,0,9,10,12,6,11,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330737 : Forces 13 101 13 [1,7,0,9,10,12,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330738 : Forces 13 101 13 [1,7,0,9,10,0,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235104 : Forces 13 101 12 [1,7,0,9,10,0,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330736⟩, True.intro⟩, True.intro⟩, step330737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235105 : Forces 13 101 12 [1,7,0,9,10,0,6,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step153613 : Forces 13 101 11 [1,7,0,9,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235102⟩, True.intro⟩, True.intro⟩, step235103⟩, True.intro⟩, step235104⟩, True.intro⟩, step235105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235106 : Forces 13 101 12 [1,7,0,9,0,10,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330739 : Forces 13 101 13 [1,7,11,9,0,10,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330740 : Forces 13 101 13 [1,7,11,9,12,10,6,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step330741 : Forces 13 101 13 [1,7,11,9,0,10,6,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330742 : Forces 13 101 13 [1,7,11,9,0,10,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step235107 : Forces 13 101 12 [1,7,11,9,0,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330740⟩, True.intro⟩, True.intro⟩, step330741⟩, True.intro⟩, step330742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330743 : Forces 13 101 13 [1,7,0,9,11,10,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330744 : Forces 13 101 13 [1,7,12,9,11,10,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step330745 : Forces 13 101 13 [1,7,0,9,11,10,6,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330746 : Forces 13 101 13 [1,7,0,9,11,10,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step235108 : Forces 13 101 12 [1,7,0,9,11,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330745⟩, True.intro⟩, step330746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330747 : Forces 13 101 13 [1,7,0,9,0,10,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330748 : Forces 13 101 13 [1,7,12,9,0,10,6,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step330749 : Forces 13 101 13 [1,7,0,9,12,10,6,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step330750 : Forces 13 101 13 [1,7,0,9,0,10,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235109 : Forces 13 101 12 [1,7,0,9,0,10,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330748⟩, True.intro⟩, step330749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235110 : Forces 13 101 12 [1,7,0,9,0,10,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153614 : Forces 13 101 11 [1,7,0,9,0,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235107⟩, True.intro⟩, step235108⟩, True.intro⟩, True.intro⟩, step235109⟩, True.intro⟩, step235110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235111 : Forces 13 101 12 [1,7,0,9,0,0,6,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step235112 : Forces 13 101 12 [1,7,11,9,0,0,6,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step235113 : Forces 13 101 12 [1,7,0,9,11,0,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step330751 : Forces 13 101 13 [1,7,0,9,0,11,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330752 : Forces 13 101 13 [1,7,12,9,0,11,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step395274 : Forces 13 101 14 [1,7,0,9,12,11,6,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395275 : Forces 13 101 14 [1,7,13,9,12,11,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step395276 : Forces 13 101 14 [1,7,0,9,12,11,6,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step330753 : Forces 13 101 13 [1,7,0,9,12,11,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330754 : Forces 13 101 13 [1,7,0,9,0,11,6,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235114 : Forces 13 101 12 [1,7,0,9,0,11,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330752⟩, True.intro⟩, step330753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235115 : Forces 13 101 12 [1,7,0,9,0,0,6,10,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step153615 : Forces 13 101 11 [1,7,0,9,0,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235112⟩, True.intro⟩, step235113⟩, step235114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153616 : Forces 13 101 11 [1,7,0,9,0,0,6,0,4,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step90409 : Forces 13 101 10 [1,7,0,9,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153612⟩, True.intro⟩, step153613⟩, step153614⟩, True.intro⟩, step153615⟩, True.intro⟩, step153616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153617 : Forces 13 101 11 [1,7,0,0,9,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step235116 : Forces 13 101 12 [1,7,10,0,9,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step330755 : Forces 13 101 13 [1,7,10,11,9,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330756 : Forces 13 101 13 [1,7,10,11,9,12,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330757 : Forces 13 101 13 [1,7,10,11,9,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step330758 : Forces 13 101 13 [1,7,10,11,9,0,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235117 : Forces 13 101 12 [1,7,10,11,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330756⟩, True.intro⟩, step330757⟩, True.intro⟩, step330758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235118 : Forces 13 101 12 [1,7,10,0,9,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step235119 : Forces 13 101 12 [1,7,10,0,9,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step235120 : Forces 13 101 12 [1,7,10,0,9,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153618 : Forces 13 101 11 [1,7,10,0,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235117⟩, True.intro⟩, step235118⟩, True.intro⟩, step235119⟩, True.intro⟩, step235120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235121 : Forces 13 101 12 [1,7,0,10,9,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step235122 : Forces 13 101 12 [1,7,11,10,9,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step330759 : Forces 13 101 13 [1,7,0,10,9,11,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330760 : Forces 13 101 13 [1,7,12,10,9,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step395277 : Forces 13 101 14 [1,7,0,10,9,11,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395278 : Forces 13 101 14 [1,7,13,10,9,11,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step395279 : Forces 13 101 14 [1,7,0,10,9,11,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330761 : Forces 13 101 13 [1,7,0,10,9,11,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330762 : Forces 13 101 13 [1,7,0,10,9,11,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235123 : Forces 13 101 12 [1,7,0,10,9,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330761⟩, True.intro⟩, step330762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330763 : Forces 13 101 13 [1,7,0,10,9,0,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330764 : Forces 13 101 13 [1,7,12,10,9,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step330765 : Forces 13 101 13 [1,7,0,10,9,12,6,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step330766 : Forces 13 101 13 [1,7,0,10,9,0,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235124 : Forces 13 101 12 [1,7,0,10,9,0,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330764⟩, True.intro⟩, True.intro⟩, step330765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235125 : Forces 13 101 12 [1,7,0,10,9,0,6,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step153619 : Forces 13 101 11 [1,7,0,10,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235122⟩, True.intro⟩, True.intro⟩, step235123⟩, True.intro⟩, step235124⟩, True.intro⟩, step235125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235126 : Forces 13 101 12 [1,7,0,0,9,10,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235127 : Forces 13 101 12 [1,7,11,0,9,10,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step330767 : Forces 13 101 13 [1,7,0,11,9,10,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330768 : Forces 13 101 13 [1,7,12,11,9,10,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step330769 : Forces 13 101 13 [1,7,0,11,9,10,6,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330770 : Forces 13 101 13 [1,7,0,11,9,10,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step235128 : Forces 13 101 12 [1,7,0,11,9,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330769⟩, True.intro⟩, step330770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330771 : Forces 13 101 13 [1,7,0,0,9,10,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330772 : Forces 13 101 13 [1,7,12,0,9,10,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step330773 : Forces 13 101 13 [1,7,0,12,9,10,6,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step330774 : Forces 13 101 13 [1,7,0,0,9,10,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235129 : Forces 13 101 12 [1,7,0,0,9,10,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330772⟩, step330773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235130 : Forces 13 101 12 [1,7,0,0,9,10,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153620 : Forces 13 101 11 [1,7,0,0,9,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235127⟩, step235128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235129⟩, True.intro⟩, step235130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235131 : Forces 13 101 12 [1,7,0,0,9,0,6,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step330775 : Forces 13 101 13 [1,7,11,0,9,0,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395280 : Forces 13 101 14 [1,7,11,12,9,0,6,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step395281 : Forces 13 101 14 [1,7,11,12,9,13,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step395282 : Forces 13 101 14 [1,7,11,12,9,0,6,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330776 : Forces 13 101 13 [1,7,11,12,9,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330777 : Forces 13 101 13 [1,7,11,0,9,12,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330778 : Forces 13 101 13 [1,7,11,0,9,0,6,10,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step235132 : Forces 13 101 12 [1,7,11,0,9,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330776⟩, True.intro⟩, step330777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235133 : Forces 13 101 12 [1,7,0,11,9,0,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step235134 : Forces 13 101 12 [1,7,0,0,9,11,6,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step235135 : Forces 13 101 12 [1,7,0,0,9,0,6,10,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step153621 : Forces 13 101 11 [1,7,0,0,9,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235132⟩, step235133⟩, True.intro⟩, step235134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153622 : Forces 13 101 11 [1,7,0,0,9,0,6,0,4,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90410 : Forces 13 101 10 [1,7,0,0,9,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153618⟩, step153619⟩, True.intro⟩, step153620⟩, True.intro⟩, step153621⟩, True.intro⟩, step153622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153623 : Forces 13 101 11 [1,7,0,0,0,9,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step235136 : Forces 13 101 12 [1,7,10,0,0,9,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step330779 : Forces 13 101 13 [1,7,10,11,0,9,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330780 : Forces 13 101 13 [1,7,10,11,12,9,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step330781 : Forces 13 101 13 [1,7,10,11,0,9,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step330782 : Forces 13 101 13 [1,7,10,11,0,9,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235137 : Forces 13 101 12 [1,7,10,11,0,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330780⟩, True.intro⟩, True.intro⟩, step330781⟩, True.intro⟩, step330782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330783 : Forces 13 101 13 [1,7,10,0,11,9,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395283 : Forces 13 101 14 [1,7,10,12,11,9,6,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395284 : Forces 13 101 14 [1,7,10,12,11,9,6,13,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step395285 : Forces 13 101 14 [1,7,10,12,11,9,6,0,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step330784 : Forces 13 101 13 [1,7,10,12,11,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395284⟩, True.intro⟩, step395285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330785 : Forces 13 101 13 [1,7,10,0,11,9,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step330786 : Forces 13 101 13 [1,7,10,0,11,9,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235138 : Forces 13 101 12 [1,7,10,0,11,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330785⟩, True.intro⟩, step330786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235139 : Forces 13 101 12 [1,7,10,0,0,9,6,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step235140 : Forces 13 101 12 [1,7,10,0,0,9,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153624 : Forces 13 101 11 [1,7,10,0,0,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235137⟩, step235138⟩, True.intro⟩, True.intro⟩, step235139⟩, True.intro⟩, step235140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235141 : Forces 13 101 12 [1,7,0,10,0,9,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step330787 : Forces 13 101 13 [1,7,11,10,0,9,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step330788 : Forces 13 101 13 [1,7,11,10,12,9,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step330789 : Forces 13 101 13 [1,7,11,10,0,9,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step330790 : Forces 13 101 13 [1,7,11,10,0,9,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step235142 : Forces 13 101 12 [1,7,11,10,0,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330788⟩, True.intro⟩, True.intro⟩, step330789⟩, True.intro⟩, step330790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330791 : Forces 13 101 13 [1,7,0,10,11,9,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330792 : Forces 13 101 13 [1,7,12,10,11,9,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step395286 : Forces 13 101 14 [1,7,0,10,11,9,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395287 : Forces 13 101 14 [1,7,13,10,11,9,6,12,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step395288 : Forces 13 101 14 [1,7,0,10,11,9,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330793 : Forces 13 101 13 [1,7,0,10,11,9,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330794 : Forces 13 101 13 [1,7,0,10,11,9,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step235143 : Forces 13 101 12 [1,7,0,10,11,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330793⟩, True.intro⟩, step330794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235144 : Forces 13 101 12 [1,7,0,10,0,9,6,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step235145 : Forces 13 101 12 [1,7,0,10,0,9,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step153625 : Forces 13 101 11 [1,7,0,10,0,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235142⟩, True.intro⟩, step235143⟩, True.intro⟩, True.intro⟩, step235144⟩, True.intro⟩, step235145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235146 : Forces 13 101 12 [1,7,0,0,10,9,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235147 : Forces 13 101 12 [1,7,11,0,10,9,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step330795 : Forces 13 101 13 [1,7,0,11,10,9,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330796 : Forces 13 101 13 [1,7,12,11,10,9,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step395289 : Forces 13 101 14 [1,7,0,11,10,9,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395290 : Forces 13 101 14 [1,7,13,11,10,9,6,12,4,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step395291 : Forces 13 101 14 [1,7,0,11,10,9,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330797 : Forces 13 101 13 [1,7,0,11,10,9,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330798 : Forces 13 101 13 [1,7,0,11,10,9,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step235148 : Forces 13 101 12 [1,7,0,11,10,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330797⟩, True.intro⟩, step330798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235149 : Forces 13 101 12 [1,7,0,0,10,9,6,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step235150 : Forces 13 101 12 [1,7,0,0,10,9,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step153626 : Forces 13 101 11 [1,7,0,0,10,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235147⟩, step235148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235149⟩, True.intro⟩, step235150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235151 : Forces 13 101 12 [1,7,0,0,0,9,6,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step330799 : Forces 13 101 13 [1,7,11,0,0,9,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step395292 : Forces 13 101 14 [1,7,11,12,0,9,6,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step395293 : Forces 13 101 14 [1,7,11,12,13,9,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step395294 : Forces 13 101 14 [1,7,11,12,0,9,6,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330800 : Forces 13 101 13 [1,7,11,12,0,9,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395295 : Forces 13 101 14 [1,7,11,0,12,9,6,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395296 : Forces 13 101 14 [1,7,11,13,12,9,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step395297 : Forces 13 101 14 [1,7,11,0,12,9,6,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step330801 : Forces 13 101 13 [1,7,11,0,12,9,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330802 : Forces 13 101 13 [1,7,11,0,0,9,6,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step235152 : Forces 13 101 12 [1,7,11,0,0,9,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330800⟩, step330801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330803 : Forces 13 101 13 [1,7,0,11,0,9,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330804 : Forces 13 101 13 [1,7,12,11,0,9,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step395298 : Forces 13 101 14 [1,7,0,11,12,9,6,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395299 : Forces 13 101 14 [1,7,13,11,12,9,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step395300 : Forces 13 101 14 [1,7,0,11,12,9,6,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step330805 : Forces 13 101 13 [1,7,0,11,12,9,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330806 : Forces 13 101 13 [1,7,0,11,0,9,6,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step235153 : Forces 13 101 12 [1,7,0,11,0,9,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330804⟩, True.intro⟩, step330805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235154 : Forces 13 101 12 [1,7,0,0,11,9,6,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step235155 : Forces 13 101 12 [1,7,0,0,0,9,6,10,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step153627 : Forces 13 101 11 [1,7,0,0,0,9,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235152⟩, step235153⟩, step235154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153628 : Forces 13 101 11 [1,7,0,0,0,9,6,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90411 : Forces 13 101 10 [1,7,0,0,0,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153624⟩, step153625⟩, step153626⟩, True.intro⟩, True.intro⟩, step153627⟩, True.intro⟩, step153628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153629 : Forces 13 101 11 [1,7,0,0,0,0,6,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step235156 : Forces 13 101 12 [1,7,10,0,0,0,6,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step330807 : Forces 13 101 13 [1,7,10,11,0,0,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step428766 : Forces 13 101 15 [1,7,10,11,12,0,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428767 : Forces 13 101 15 [1,7,10,11,12,14,6,9,4,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step428768 : Forces 13 101 15 [1,7,10,11,12,0,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395301 : Forces 13 101 14 [1,7,10,11,12,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330808 : Forces 13 101 13 [1,7,10,11,12,0,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395301
  decide +kernel

theorem step330809 : Forces 13 101 13 [1,7,10,11,0,12,6,9,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330810 : Forces 13 101 13 [1,7,10,11,0,0,6,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235157 : Forces 13 101 12 [1,7,10,11,0,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330808⟩, step330809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330811 : Forces 13 101 13 [1,7,10,0,11,0,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428769 : Forces 13 101 15 [1,7,10,12,11,0,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428770 : Forces 13 101 15 [1,7,10,12,11,14,6,9,4,0,3,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step428771 : Forces 13 101 15 [1,7,10,12,11,0,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395302 : Forces 13 101 14 [1,7,10,12,11,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330812 : Forces 13 101 13 [1,7,10,12,11,0,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395302
  decide +kernel

theorem step330813 : Forces 13 101 13 [1,7,10,0,11,12,6,9,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330814 : Forces 13 101 13 [1,7,10,0,11,0,6,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235158 : Forces 13 101 12 [1,7,10,0,11,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330812⟩, True.intro⟩, step330813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235159 : Forces 13 101 12 [1,7,10,0,0,11,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step235160 : Forces 13 101 12 [1,7,10,0,0,0,6,9,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153630 : Forces 13 101 11 [1,7,10,0,0,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step235156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235157⟩, step235158⟩, step235159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235161 : Forces 13 101 12 [1,7,0,10,0,0,6,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step235162 : Forces 13 101 12 [1,7,11,10,0,0,6,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step330815 : Forces 13 101 13 [1,7,0,10,11,0,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330816 : Forces 13 101 13 [1,7,12,10,11,0,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step428772 : Forces 13 101 15 [1,7,0,10,11,12,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428773 : Forces 13 101 15 [1,7,14,10,11,12,6,9,4,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step428774 : Forces 13 101 15 [1,7,0,10,11,12,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395303 : Forces 13 101 14 [1,7,0,10,11,12,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330817 : Forces 13 101 13 [1,7,0,10,11,12,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395303
  decide +kernel

theorem step330818 : Forces 13 101 13 [1,7,0,10,11,0,6,9,4,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step235163 : Forces 13 101 12 [1,7,0,10,11,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330816⟩, True.intro⟩, True.intro⟩, step330817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330819 : Forces 13 101 13 [1,7,0,10,0,11,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330820 : Forces 13 101 13 [1,7,12,10,0,11,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step428775 : Forces 13 101 15 [1,7,0,10,12,11,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428776 : Forces 13 101 15 [1,7,14,10,12,11,6,9,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step428777 : Forces 13 101 15 [1,7,0,10,12,11,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395304 : Forces 13 101 14 [1,7,0,10,12,11,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330821 : Forces 13 101 13 [1,7,0,10,12,11,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395304
  decide +kernel

theorem step330822 : Forces 13 101 13 [1,7,0,10,0,11,6,9,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235164 : Forces 13 101 12 [1,7,0,10,0,11,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330820⟩, True.intro⟩, step330821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235165 : Forces 13 101 12 [1,7,0,10,0,0,6,9,4,11,3,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step153631 : Forces 13 101 11 [1,7,0,10,0,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step235161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235162⟩, True.intro⟩, step235163⟩, step235164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235166 : Forces 13 101 12 [1,7,0,0,10,0,6,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step235167 : Forces 13 101 12 [1,7,11,0,10,0,6,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step330823 : Forces 13 101 13 [1,7,0,11,10,0,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330824 : Forces 13 101 13 [1,7,12,11,10,0,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step428778 : Forces 13 101 15 [1,7,0,11,10,12,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428779 : Forces 13 101 15 [1,7,14,11,10,12,6,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step428780 : Forces 13 101 15 [1,7,0,11,10,12,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395305 : Forces 13 101 14 [1,7,0,11,10,12,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330825 : Forces 13 101 13 [1,7,0,11,10,12,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395305
  decide +kernel

theorem step330826 : Forces 13 101 13 [1,7,0,11,10,0,6,9,4,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step235168 : Forces 13 101 12 [1,7,0,11,10,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330824⟩, True.intro⟩, True.intro⟩, step330825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330827 : Forces 13 101 13 [1,7,0,0,10,11,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330828 : Forces 13 101 13 [1,7,12,0,10,11,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step428781 : Forces 13 101 15 [1,7,0,12,10,11,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428782 : Forces 13 101 15 [1,7,14,12,10,11,6,9,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step428783 : Forces 13 101 15 [1,7,0,12,10,11,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395306 : Forces 13 101 14 [1,7,0,12,10,11,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330829 : Forces 13 101 13 [1,7,0,12,10,11,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395306
  decide +kernel

theorem step330830 : Forces 13 101 13 [1,7,0,0,10,11,6,9,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235169 : Forces 13 101 12 [1,7,0,0,10,11,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330828⟩, step330829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235170 : Forces 13 101 12 [1,7,0,0,10,0,6,9,4,11,3,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step153632 : Forces 13 101 11 [1,7,0,0,10,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step235166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235167⟩, step235168⟩, True.intro⟩, step235169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235171 : Forces 13 101 12 [1,7,0,0,0,10,6,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step235172 : Forces 13 101 12 [1,7,11,0,0,10,6,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step330831 : Forces 13 101 13 [1,7,0,11,0,10,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step330832 : Forces 13 101 13 [1,7,12,11,0,10,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step428784 : Forces 13 101 15 [1,7,0,11,12,10,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428785 : Forces 13 101 15 [1,7,14,11,12,10,6,9,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step428786 : Forces 13 101 15 [1,7,0,11,12,10,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395307 : Forces 13 101 14 [1,7,0,11,12,10,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330833 : Forces 13 101 13 [1,7,0,11,12,10,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395307
  decide +kernel

theorem step330834 : Forces 13 101 13 [1,7,0,11,0,10,6,9,4,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step235173 : Forces 13 101 12 [1,7,0,11,0,10,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330832⟩, True.intro⟩, step330833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330835 : Forces 13 101 13 [1,7,0,0,11,10,6,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330836 : Forces 13 101 13 [1,7,12,0,11,10,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step428787 : Forces 13 101 15 [1,7,0,12,11,10,6,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428788 : Forces 13 101 15 [1,7,14,12,11,10,6,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step428789 : Forces 13 101 15 [1,7,0,12,11,10,6,9,4,14,3,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step395308 : Forces 13 101 14 [1,7,0,12,11,10,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330837 : Forces 13 101 13 [1,7,0,12,11,10,6,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step395308
  decide +kernel

theorem step330838 : Forces 13 101 13 [1,7,0,0,11,10,6,9,4,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step235174 : Forces 13 101 12 [1,7,0,0,11,10,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step330835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330836⟩, step330837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235175 : Forces 13 101 12 [1,7,0,0,0,10,6,9,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153633 : Forces 13 101 11 [1,7,0,0,0,10,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step235171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235172⟩, step235173⟩, step235174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153634 : Forces 13 101 11 [1,7,0,0,0,0,6,9,4,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step90412 : Forces 13 101 10 [1,7,0,0,0,0,6,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153630⟩, step153631⟩, step153632⟩, step153633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90413 : Forces 13 101 10 [1,7,0,0,0,0,6,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43448 : Forces 13 101 9 [1,7,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90408⟩, step90409⟩, step90410⟩, step90411⟩, True.intro⟩, step90412⟩, True.intro⟩, step90413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19392 : Forces 13 101 8 [1,7,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43448
  decide +kernel

end Pure13L101
