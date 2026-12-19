import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65620 : Forces 13 101 10 [1,7,0,0,0,4,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step192042 : Forces 13 101 12 [1,7,9,0,0,4,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step280130 : Forces 13 101 13 [1,7,9,11,0,4,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step280131 : Forces 13 101 13 [1,7,9,11,12,4,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step363795 : Forces 13 101 14 [1,7,9,11,0,4,6,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step363796 : Forces 13 101 14 [1,7,9,11,13,4,6,12,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step411500 : Forces 13 101 15 [1,7,9,11,0,4,6,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411501 : Forces 13 101 15 [1,7,9,11,14,4,6,12,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step411502 : Forces 13 101 15 [1,7,9,11,0,4,6,12,13,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363797 : Forces 13 101 14 [1,7,9,11,0,4,6,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step411500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363798 : Forces 13 101 14 [1,7,9,11,0,4,6,12,0,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280132 : Forces 13 101 13 [1,7,9,11,0,4,6,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step363795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363797⟩, step363798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363799 : Forces 13 101 14 [1,7,9,11,0,4,6,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363800 : Forces 13 101 14 [1,7,9,11,13,4,6,0,12,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step411503 : Forces 13 101 15 [1,7,9,11,0,4,6,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411504 : Forces 13 101 15 [1,7,9,11,14,4,6,13,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step411505 : Forces 13 101 15 [1,7,9,11,0,4,6,13,12,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363801 : Forces 13 101 14 [1,7,9,11,0,4,6,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step411503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363802 : Forces 13 101 14 [1,7,9,11,0,4,6,0,12,13,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step280133 : Forces 13 101 13 [1,7,9,11,0,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363800⟩, True.intro⟩, True.intro⟩, step363801⟩, True.intro⟩, step363802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280134 : Forces 13 101 13 [1,7,9,11,0,4,6,0,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192043 : Forces 13 101 12 [1,7,9,11,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280131⟩, True.intro⟩, True.intro⟩, step280132⟩, step280133⟩, step280134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280135 : Forces 13 101 13 [1,7,9,0,11,4,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step280136 : Forces 13 101 13 [1,7,9,12,11,4,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step280137 : Forces 13 101 13 [1,7,9,0,11,4,6,12,0,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step363803 : Forces 13 101 14 [1,7,9,0,11,4,6,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411506 : Forces 13 101 15 [1,7,9,13,11,4,6,0,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411507 : Forces 13 101 15 [1,7,9,13,11,4,6,14,12,0,2,3] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step411508 : Forces 13 101 15 [1,7,9,13,11,4,6,0,12,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363804 : Forces 13 101 14 [1,7,9,13,11,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step411506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411507⟩, True.intro⟩, step411508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363805 : Forces 13 101 14 [1,7,9,0,11,4,6,13,12,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x314a162106)] ?_
  decide +kernel

theorem step363806 : Forces 13 101 14 [1,7,9,0,11,4,6,0,12,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step280138 : Forces 13 101 13 [1,7,9,0,11,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363805⟩, True.intro⟩, step363806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280139 : Forces 13 101 13 [1,7,9,0,11,4,6,0,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192044 : Forces 13 101 12 [1,7,9,0,11,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280137⟩, step280138⟩, step280139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192045 : Forces 13 101 12 [1,7,9,0,0,4,6,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step280140 : Forces 13 101 13 [1,7,9,0,0,4,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step363807 : Forces 13 101 14 [1,7,9,12,0,4,6,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363808 : Forces 13 101 14 [1,7,9,12,13,4,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step411509 : Forces 13 101 15 [1,7,9,12,0,4,6,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411510 : Forces 13 101 15 [1,7,9,12,14,4,6,13,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step411511 : Forces 13 101 15 [1,7,9,12,0,4,6,13,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363809 : Forces 13 101 14 [1,7,9,12,0,4,6,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step411509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363810 : Forces 13 101 14 [1,7,9,12,0,4,6,0,11,13,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step280141 : Forces 13 101 13 [1,7,9,12,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363808⟩, True.intro⟩, True.intro⟩, step363809⟩, True.intro⟩, step363810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280142 : Forces 13 101 13 [1,7,9,0,12,4,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step363811 : Forces 13 101 14 [1,7,9,0,0,4,6,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363812 : Forces 13 101 14 [1,7,9,13,0,4,6,12,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step363813 : Forces 13 101 14 [1,7,9,0,13,4,6,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363814 : Forces 13 101 14 [1,7,9,0,0,4,6,12,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280143 : Forces 13 101 13 [1,7,9,0,0,4,6,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step363811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363812⟩, step363813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280144 : Forces 13 101 13 [1,7,9,0,0,4,6,0,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192046 : Forces 13 101 12 [1,7,9,0,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280141⟩, step280142⟩, True.intro⟩, True.intro⟩, step280143⟩, True.intro⟩, step280144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192047 : Forces 13 101 12 [1,7,9,0,0,4,6,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120599 : Forces 13 101 11 [1,7,9,0,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192043⟩, step192044⟩, True.intro⟩, True.intro⟩, step192045⟩, step192046⟩, step192047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65621 : Forces 13 101 10 [1,7,9,0,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120599
  decide +kernel

theorem step192048 : Forces 13 101 12 [1,7,0,9,0,4,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step280145 : Forces 13 101 13 [1,7,11,9,0,4,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step280146 : Forces 13 101 13 [1,7,11,9,12,4,6,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c),(1,p 0x6554c941c420c)] ?_
  decide +kernel

theorem step280147 : Forces 13 101 13 [1,7,11,9,0,4,6,12,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step363815 : Forces 13 101 14 [1,7,11,9,0,4,6,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363816 : Forces 13 101 14 [1,7,11,9,13,4,6,0,12,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step363817 : Forces 13 101 14 [1,7,11,9,0,4,6,13,12,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step363818 : Forces 13 101 14 [1,7,11,9,0,4,6,0,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280148 : Forces 13 101 13 [1,7,11,9,0,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363816⟩, True.intro⟩, True.intro⟩, step363817⟩, True.intro⟩, step363818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280149 : Forces 13 101 13 [1,7,11,9,0,4,6,0,0,12,2,3] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e3148),(1428,p 0x1344841c314a)] ?_
  decide +kernel

theorem step192049 : Forces 13 101 12 [1,7,11,9,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280146⟩, True.intro⟩, True.intro⟩, step280147⟩, step280148⟩, step280149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280150 : Forces 13 101 13 [1,7,0,9,11,4,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step280151 : Forces 13 101 13 [1,7,12,9,11,4,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step363819 : Forces 13 101 14 [1,7,0,9,11,4,6,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step363820 : Forces 13 101 14 [1,7,13,9,11,4,6,12,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step411512 : Forces 13 101 15 [1,7,0,9,11,4,6,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411513 : Forces 13 101 15 [1,7,14,9,11,4,6,12,13,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step449548 : Forces 13 101 18 [1,7,0,9,11,4,6,12,13,14,2,3] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449549 : Forces 13 101 18 [1,7,17,9,11,4,6,12,13,14,2,3] [] Required := by
  refine collision 1 5 7 12 44 ?_
  decide +kernel

theorem step445676 : Forces 13 101 17 [1,7,0,9,11,4,6,12,13,14,2,3] [] Required := by
  refine splitGap ?_ step449548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435558 : Forces 13 101 16 [1,7,0,9,11,4,6,12,13,14,2,3] [] Required := by
  refine advance 9 11 ?_ step445676
  decide +kernel

theorem step411514 : Forces 13 101 15 [1,7,0,9,11,4,6,12,13,14,2,3] [] Required := by
  refine advance 4 6 ?_ step435558
  decide +kernel

theorem step363821 : Forces 13 101 14 [1,7,0,9,11,4,6,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step411512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363822 : Forces 13 101 14 [1,7,0,9,11,4,6,12,0,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280152 : Forces 13 101 13 [1,7,0,9,11,4,6,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step363819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363821⟩, step363822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363823 : Forces 13 101 14 [1,7,0,9,11,4,6,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363824 : Forces 13 101 14 [1,7,13,9,11,4,6,0,12,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step411515 : Forces 13 101 15 [1,7,0,9,11,4,6,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411516 : Forces 13 101 15 [1,7,14,9,11,4,6,13,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step411517 : Forces 13 101 15 [1,7,0,9,11,4,6,13,12,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363825 : Forces 13 101 14 [1,7,0,9,11,4,6,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step411515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363826 : Forces 13 101 14 [1,7,0,9,11,4,6,0,12,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step280153 : Forces 13 101 13 [1,7,0,9,11,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363825⟩, True.intro⟩, step363826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280154 : Forces 13 101 13 [1,7,0,9,11,4,6,0,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step192050 : Forces 13 101 12 [1,7,0,9,11,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280152⟩, step280153⟩, step280154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280155 : Forces 13 101 13 [1,7,0,9,0,4,6,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step280156 : Forces 13 101 13 [1,7,12,9,0,4,6,11,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step280157 : Forces 13 101 13 [1,7,0,9,12,4,6,11,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step363827 : Forces 13 101 14 [1,7,0,9,0,4,6,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363828 : Forces 13 101 14 [1,7,13,9,0,4,6,11,12,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step363829 : Forces 13 101 14 [1,7,0,9,13,4,6,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step411518 : Forces 13 101 15 [1,7,0,9,0,4,6,11,12,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step411519 : Forces 13 101 15 [1,7,14,9,0,4,6,11,12,13,2,3] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step411520 : Forces 13 101 15 [1,7,0,9,14,4,6,11,12,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step363830 : Forces 13 101 14 [1,7,0,9,0,4,6,11,12,13,2,3] [] Required := by
  refine splitGap ?_ step411518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411519⟩, True.intro⟩, step411520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280158 : Forces 13 101 13 [1,7,0,9,0,4,6,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step363827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363828⟩, True.intro⟩, step363829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280159 : Forces 13 101 13 [1,7,0,9,0,4,6,11,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192051 : Forces 13 101 12 [1,7,0,9,0,4,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step280155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280156⟩, True.intro⟩, step280157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280158⟩, step280159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280160 : Forces 13 101 13 [1,7,0,9,0,4,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step363831 : Forces 13 101 14 [1,7,12,9,0,4,6,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411521 : Forces 13 101 15 [1,7,12,9,13,4,6,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411522 : Forces 13 101 15 [1,7,12,9,13,4,6,14,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step411523 : Forces 13 101 15 [1,7,12,9,13,4,6,0,11,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step363832 : Forces 13 101 14 [1,7,12,9,13,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step411521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411522⟩, True.intro⟩, step411523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363833 : Forces 13 101 14 [1,7,12,9,0,4,6,13,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step363834 : Forces 13 101 14 [1,7,12,9,0,4,6,0,11,13,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step280161 : Forces 13 101 13 [1,7,12,9,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363832⟩, True.intro⟩, True.intro⟩, step363833⟩, True.intro⟩, step363834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363835 : Forces 13 101 14 [1,7,0,9,12,4,6,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363836 : Forces 13 101 14 [1,7,13,9,12,4,6,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step411524 : Forces 13 101 15 [1,7,0,9,12,4,6,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411525 : Forces 13 101 15 [1,7,14,9,12,4,6,13,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step411526 : Forces 13 101 15 [1,7,0,9,12,4,6,13,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363837 : Forces 13 101 14 [1,7,0,9,12,4,6,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step411524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411527 : Forces 13 101 15 [1,7,0,9,12,4,6,0,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step411528 : Forces 13 101 15 [1,7,14,9,12,4,6,0,11,13,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step411529 : Forces 13 101 15 [1,7,0,9,12,4,6,14,11,13,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step363838 : Forces 13 101 14 [1,7,0,9,12,4,6,0,11,13,2,3] [] Required := by
  refine splitGap ?_ step411527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280162 : Forces 13 101 13 [1,7,0,9,12,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step363835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363837⟩, True.intro⟩, step363838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363839 : Forces 13 101 14 [1,7,0,9,0,4,6,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363840 : Forces 13 101 14 [1,7,13,9,0,4,6,12,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step363841 : Forces 13 101 14 [1,7,0,9,13,4,6,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363842 : Forces 13 101 14 [1,7,0,9,0,4,6,12,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280163 : Forces 13 101 13 [1,7,0,9,0,4,6,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step363839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363840⟩, True.intro⟩, step363841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363843 : Forces 13 101 14 [1,7,0,9,0,4,6,0,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step363844 : Forces 13 101 14 [1,7,13,9,0,4,6,0,11,12,2,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step363845 : Forces 13 101 14 [1,7,0,9,13,4,6,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step363846 : Forces 13 101 14 [1,7,0,9,0,4,6,13,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step280164 : Forces 13 101 13 [1,7,0,9,0,4,6,0,11,12,2,3] [] Required := by
  refine splitGap ?_ step363843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363844⟩, True.intro⟩, step363845⟩, True.intro⟩, True.intro⟩, step363846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192052 : Forces 13 101 12 [1,7,0,9,0,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280161⟩, True.intro⟩, step280162⟩, True.intro⟩, True.intro⟩, step280163⟩, True.intro⟩, step280164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192053 : Forces 13 101 12 [1,7,0,9,0,4,6,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step120600 : Forces 13 101 11 [1,7,0,9,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192049⟩, True.intro⟩, step192050⟩, True.intro⟩, True.intro⟩, step192051⟩, step192052⟩, step192053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65622 : Forces 13 101 10 [1,7,0,9,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120600
  decide +kernel

theorem step192054 : Forces 13 101 12 [1,7,0,0,9,4,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step192055 : Forces 13 101 12 [1,7,11,0,9,4,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step280165 : Forces 13 101 13 [1,7,0,11,9,4,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step280166 : Forces 13 101 13 [1,7,12,11,9,4,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step280167 : Forces 13 101 13 [1,7,0,11,9,4,6,12,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step411530 : Forces 13 101 15 [1,7,0,11,9,4,6,0,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step435559 : Forces 13 101 16 [1,7,14,11,9,4,6,0,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435560 : Forces 13 101 16 [1,7,14,11,9,4,6,15,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step435561 : Forces 13 101 16 [1,7,14,11,9,4,6,0,12,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step411531 : Forces 13 101 15 [1,7,14,11,9,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step435559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435560⟩, True.intro⟩, step435561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411532 : Forces 13 101 15 [1,7,0,11,9,4,6,14,12,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step411533 : Forces 13 101 15 [1,7,0,11,9,4,6,0,12,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step363847 : Forces 13 101 14 [1,7,0,11,9,4,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step411530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411532⟩, True.intro⟩, step411533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280168 : Forces 13 101 13 [1,7,0,11,9,4,6,0,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363847
  decide +kernel

theorem step280169 : Forces 13 101 13 [1,7,0,11,9,4,6,0,0,12,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c420c24318818c2),(1666,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step192056 : Forces 13 101 12 [1,7,0,11,9,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step280165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280167⟩, step280168⟩, step280169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192057 : Forces 13 101 12 [1,7,0,0,9,4,6,11,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step280170 : Forces 13 101 13 [1,7,0,0,9,4,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280171 : Forces 13 101 13 [1,7,12,0,9,4,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step411534 : Forces 13 101 15 [1,7,0,12,9,4,6,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411535 : Forces 13 101 15 [1,7,14,12,9,4,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step411536 : Forces 13 101 15 [1,7,0,12,9,4,6,14,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step411537 : Forces 13 101 15 [1,7,0,12,9,4,6,0,11,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step363848 : Forces 13 101 14 [1,7,0,12,9,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step411534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411536⟩, True.intro⟩, step411537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280172 : Forces 13 101 13 [1,7,0,12,9,4,6,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363848
  decide +kernel

theorem step411538 : Forces 13 101 15 [1,7,0,0,9,4,6,12,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411539 : Forces 13 101 15 [1,7,14,0,9,4,6,12,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step411540 : Forces 13 101 15 [1,7,0,14,9,4,6,12,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step411541 : Forces 13 101 15 [1,7,0,0,9,4,6,12,11,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step363849 : Forces 13 101 14 [1,7,0,0,9,4,6,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step411538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411539⟩, step411540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280173 : Forces 13 101 13 [1,7,0,0,9,4,6,12,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363849
  decide +kernel

theorem step280174 : Forces 13 101 13 [1,7,0,0,9,4,6,0,11,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x1121071218c6),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step192058 : Forces 13 101 12 [1,7,0,0,9,4,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280171⟩, step280172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280173⟩, True.intro⟩, step280174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192059 : Forces 13 101 12 [1,7,0,0,9,4,6,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120601 : Forces 13 101 11 [1,7,0,0,9,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192055⟩, step192056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192057⟩, step192058⟩, step192059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65623 : Forces 13 101 10 [1,7,0,0,9,4,6,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120601
  decide +kernel

theorem step192060 : Forces 13 101 12 [1,7,0,0,0,4,6,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step192061 : Forces 13 101 12 [1,7,11,0,0,4,6,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step280175 : Forces 13 101 13 [1,7,0,11,0,4,6,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step280176 : Forces 13 101 13 [1,7,12,11,0,4,6,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step363850 : Forces 13 101 14 [1,7,0,11,12,4,6,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step363851 : Forces 13 101 14 [1,7,13,11,12,4,6,9,0,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step363852 : Forces 13 101 14 [1,7,0,11,12,4,6,9,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363853 : Forces 13 101 14 [1,7,0,11,12,4,6,9,0,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step280177 : Forces 13 101 13 [1,7,0,11,12,4,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step363850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363852⟩, step363853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363854 : Forces 13 101 14 [1,7,0,11,0,4,6,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363855 : Forces 13 101 14 [1,7,13,11,0,4,6,9,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step411542 : Forces 13 101 15 [1,7,0,11,13,4,6,9,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411543 : Forces 13 101 15 [1,7,14,11,13,4,6,9,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step411544 : Forces 13 101 15 [1,7,0,11,13,4,6,9,12,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step363856 : Forces 13 101 14 [1,7,0,11,13,4,6,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step411542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363857 : Forces 13 101 14 [1,7,0,11,0,4,6,9,12,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step280178 : Forces 13 101 13 [1,7,0,11,0,4,6,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step363854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363855⟩, True.intro⟩, step363856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280179 : Forces 13 101 13 [1,7,0,11,0,4,6,9,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x12948629418c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step192062 : Forces 13 101 12 [1,7,0,11,0,4,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280176⟩, True.intro⟩, step280177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280178⟩, step280179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192063 : Forces 13 101 12 [1,7,0,0,11,4,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step280180 : Forces 13 101 13 [1,7,0,0,0,4,6,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step280181 : Forces 13 101 13 [1,7,12,0,0,4,6,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363858 : Forces 13 101 14 [1,7,0,12,0,4,6,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363859 : Forces 13 101 14 [1,7,13,12,0,4,6,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411545 : Forces 13 101 15 [1,7,0,12,13,4,6,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411546 : Forces 13 101 15 [1,7,14,12,13,4,6,9,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step411547 : Forces 13 101 15 [1,7,0,12,13,4,6,9,11,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step363860 : Forces 13 101 14 [1,7,0,12,13,4,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step411545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363861 : Forces 13 101 14 [1,7,0,12,0,4,6,9,11,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step280182 : Forces 13 101 13 [1,7,0,12,0,4,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363859⟩, True.intro⟩, step363860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363862 : Forces 13 101 14 [1,7,0,0,12,4,6,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363863 : Forces 13 101 14 [1,7,13,0,12,4,6,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411548 : Forces 13 101 15 [1,7,0,13,12,4,6,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411549 : Forces 13 101 15 [1,7,14,13,12,4,6,9,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step411550 : Forces 13 101 15 [1,7,0,13,12,4,6,9,11,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step363864 : Forces 13 101 14 [1,7,0,13,12,4,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step411548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363865 : Forces 13 101 14 [1,7,0,0,12,4,6,9,11,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step280183 : Forces 13 101 13 [1,7,0,0,12,4,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363863⟩, step363864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280184 : Forces 13 101 13 [1,7,0,0,0,4,6,9,11,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step192064 : Forces 13 101 12 [1,7,0,0,0,4,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step280180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280181⟩, step280182⟩, step280183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192065 : Forces 13 101 12 [1,7,0,0,0,4,6,9,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x94a469218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step120602 : Forces 13 101 11 [1,7,0,0,0,4,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192061⟩, step192062⟩, step192063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192064⟩, step192065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65624 : Forces 13 101 10 [1,7,0,0,0,4,6,9,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120602
  decide +kernel

theorem step192066 : Forces 13 101 12 [1,7,0,0,0,4,6,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step280185 : Forces 13 101 13 [1,7,11,0,0,4,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step363866 : Forces 13 101 14 [1,7,11,12,0,4,6,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363867 : Forces 13 101 14 [1,7,11,12,13,4,6,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step363868 : Forces 13 101 14 [1,7,11,12,0,4,6,13,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step363869 : Forces 13 101 14 [1,7,11,12,0,4,6,0,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280186 : Forces 13 101 13 [1,7,11,12,0,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363867⟩, True.intro⟩, True.intro⟩, step363868⟩, True.intro⟩, step363869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363870 : Forces 13 101 14 [1,7,11,0,12,4,6,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411551 : Forces 13 101 15 [1,7,11,13,12,4,6,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411552 : Forces 13 101 15 [1,7,11,13,12,4,6,14,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step411553 : Forces 13 101 15 [1,7,11,13,12,4,6,0,9,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step363871 : Forces 13 101 14 [1,7,11,13,12,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step411551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411552⟩, True.intro⟩, step411553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363872 : Forces 13 101 14 [1,7,11,0,12,4,6,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363873 : Forces 13 101 14 [1,7,11,0,12,4,6,0,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280187 : Forces 13 101 13 [1,7,11,0,12,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363872⟩, True.intro⟩, step363873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280188 : Forces 13 101 13 [1,7,11,0,0,4,6,12,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step280189 : Forces 13 101 13 [1,7,11,0,0,4,6,0,9,12,2,3] [] Required := by
  refine priced 5 [(1,p 0x99083884187922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step192067 : Forces 13 101 12 [1,7,11,0,0,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280186⟩, step280187⟩, True.intro⟩, True.intro⟩, step280188⟩, True.intro⟩, step280189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280190 : Forces 13 101 13 [1,7,0,11,0,4,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step363874 : Forces 13 101 14 [1,7,12,11,0,4,6,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363875 : Forces 13 101 14 [1,7,12,11,13,4,6,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step363876 : Forces 13 101 14 [1,7,12,11,0,4,6,13,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step363877 : Forces 13 101 14 [1,7,12,11,0,4,6,0,9,13,2,3] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step280191 : Forces 13 101 13 [1,7,12,11,0,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363875⟩, True.intro⟩, True.intro⟩, step363876⟩, True.intro⟩, step363877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363878 : Forces 13 101 14 [1,7,0,11,12,4,6,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411554 : Forces 13 101 15 [1,7,13,11,12,4,6,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411555 : Forces 13 101 15 [1,7,13,11,12,4,6,14,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step411556 : Forces 13 101 15 [1,7,13,11,12,4,6,0,9,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step363879 : Forces 13 101 14 [1,7,13,11,12,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step411554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411555⟩, True.intro⟩, step411556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363880 : Forces 13 101 14 [1,7,0,11,12,4,6,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step363881 : Forces 13 101 14 [1,7,0,11,12,4,6,0,9,13,2,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step280192 : Forces 13 101 13 [1,7,0,11,12,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363880⟩, True.intro⟩, step363881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363882 : Forces 13 101 14 [1,7,0,11,0,4,6,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363883 : Forces 13 101 14 [1,7,13,11,0,4,6,12,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step411557 : Forces 13 101 15 [1,7,0,11,13,4,6,12,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411558 : Forces 13 101 15 [1,7,14,11,13,4,6,12,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step411559 : Forces 13 101 15 [1,7,0,11,13,4,6,12,9,14,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step363884 : Forces 13 101 14 [1,7,0,11,13,4,6,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step411557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363885 : Forces 13 101 14 [1,7,0,11,0,4,6,12,9,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280193 : Forces 13 101 13 [1,7,0,11,0,4,6,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step363882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363883⟩, True.intro⟩, step363884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363886 : Forces 13 101 14 [1,7,0,11,0,4,6,0,9,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step363887 : Forces 13 101 14 [1,7,13,11,0,4,6,0,9,12,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step363888 : Forces 13 101 14 [1,7,0,11,13,4,6,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step363889 : Forces 13 101 14 [1,7,0,11,0,4,6,13,9,12,2,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step280194 : Forces 13 101 13 [1,7,0,11,0,4,6,0,9,12,2,3] [] Required := by
  refine splitGap ?_ step363886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363887⟩, True.intro⟩, step363888⟩, True.intro⟩, True.intro⟩, step363889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192068 : Forces 13 101 12 [1,7,0,11,0,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280191⟩, True.intro⟩, step280192⟩, True.intro⟩, True.intro⟩, step280193⟩, True.intro⟩, step280194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280195 : Forces 13 101 13 [1,7,0,0,11,4,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step363890 : Forces 13 101 14 [1,7,12,0,11,4,6,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411560 : Forces 13 101 15 [1,7,12,13,11,4,6,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411561 : Forces 13 101 15 [1,7,12,13,11,4,6,14,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step411562 : Forces 13 101 15 [1,7,12,13,11,4,6,0,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step363891 : Forces 13 101 14 [1,7,12,13,11,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step411560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411561⟩, True.intro⟩, step411562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363892 : Forces 13 101 14 [1,7,12,0,11,4,6,13,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step363893 : Forces 13 101 14 [1,7,12,0,11,4,6,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step280196 : Forces 13 101 13 [1,7,12,0,11,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363892⟩, True.intro⟩, step363893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363894 : Forces 13 101 14 [1,7,0,12,11,4,6,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363895 : Forces 13 101 14 [1,7,13,12,11,4,6,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step363896 : Forces 13 101 14 [1,7,0,12,11,4,6,13,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step363897 : Forces 13 101 14 [1,7,0,12,11,4,6,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step280197 : Forces 13 101 13 [1,7,0,12,11,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step363894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363896⟩, True.intro⟩, step363897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280198 : Forces 13 101 13 [1,7,0,0,11,4,6,12,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step280199 : Forces 13 101 13 [1,7,0,0,11,4,6,0,9,12,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step192069 : Forces 13 101 12 [1,7,0,0,11,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280196⟩, step280197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280198⟩, True.intro⟩, step280199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280200 : Forces 13 101 13 [1,7,0,0,0,4,6,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step280201 : Forces 13 101 13 [1,7,12,0,0,4,6,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363898 : Forces 13 101 14 [1,7,0,12,0,4,6,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363899 : Forces 13 101 14 [1,7,13,12,0,4,6,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363900 : Forces 13 101 14 [1,7,0,12,13,4,6,11,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step363901 : Forces 13 101 14 [1,7,0,12,0,4,6,11,9,13,2,3] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step280202 : Forces 13 101 13 [1,7,0,12,0,4,6,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363899⟩, True.intro⟩, step363900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363902 : Forces 13 101 14 [1,7,0,0,12,4,6,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363903 : Forces 13 101 14 [1,7,13,0,12,4,6,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411563 : Forces 13 101 15 [1,7,0,13,12,4,6,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411564 : Forces 13 101 15 [1,7,14,13,12,4,6,11,9,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step411565 : Forces 13 101 15 [1,7,0,13,12,4,6,11,9,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step363904 : Forces 13 101 14 [1,7,0,13,12,4,6,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step411563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363905 : Forces 13 101 14 [1,7,0,0,12,4,6,11,9,13,2,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step280203 : Forces 13 101 13 [1,7,0,0,12,4,6,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363903⟩, step363904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280204 : Forces 13 101 13 [1,7,0,0,0,4,6,11,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192070 : Forces 13 101 12 [1,7,0,0,0,4,6,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step280200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280201⟩, step280202⟩, step280203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192071 : Forces 13 101 12 [1,7,0,0,0,4,6,0,9,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step120603 : Forces 13 101 11 [1,7,0,0,0,4,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192067⟩, step192068⟩, step192069⟩, True.intro⟩, True.intro⟩, step192070⟩, True.intro⟩, step192071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65625 : Forces 13 101 10 [1,7,0,0,0,4,6,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step120603
  decide +kernel

theorem step65626 : Forces 13 101 10 [1,7,0,0,0,4,6,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x1344841c69218c6),(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step30983 : Forces 13 101 9 [1,7,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65621⟩, step65622⟩, step65623⟩, True.intro⟩, True.intro⟩, step65624⟩, step65625⟩, step65626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14129 : Forces 13 101 8 [1,7,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30983
  decide +kernel

end Pure13L101
