import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93907 : Forces 13 101 10 [3,1,0,0,0,6,8,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step93908 : Forces 13 101 10 [3,1,9,0,0,6,8,0,0,0,2,5] [] Required := by
  refine priced 10000 [(1000,p 0x32ca64a0e21061e68841842082102),(333,p 0x32ba64a0e21061e68841842082102),(667,p 0x194d321071a2908),(333,p 0x154d321071a2108),(334,p 0x1321081a2108)] ?_
  decide +kernel

theorem step157767 : Forces 13 101 11 [3,1,0,9,0,6,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step157768 : Forces 13 101 11 [3,1,10,9,0,6,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step240682 : Forces 13 101 12 [3,1,0,9,10,6,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240683 : Forces 13 101 12 [3,1,11,9,10,6,8,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step240684 : Forces 13 101 12 [3,1,0,9,10,6,8,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step336143 : Forces 13 101 13 [3,1,0,9,10,6,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336144 : Forces 13 101 13 [3,1,12,9,10,6,8,0,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step397331 : Forces 13 101 14 [3,1,0,9,10,6,8,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397332 : Forces 13 101 14 [3,1,13,9,10,6,8,12,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step397333 : Forces 13 101 14 [3,1,0,9,10,6,8,12,11,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step336145 : Forces 13 101 13 [3,1,0,9,10,6,8,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step397331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336146 : Forces 13 101 13 [3,1,0,9,10,6,8,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240685 : Forces 13 101 12 [3,1,0,9,10,6,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336145⟩, True.intro⟩, step336146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240686 : Forces 13 101 12 [3,1,0,9,10,6,8,0,0,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step157769 : Forces 13 101 11 [3,1,0,9,10,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240684⟩, step240685⟩, step240686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240687 : Forces 13 101 12 [3,1,0,9,0,6,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240688 : Forces 13 101 12 [3,1,11,9,0,6,8,10,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step336147 : Forces 13 101 13 [3,1,0,9,11,6,8,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336148 : Forces 13 101 13 [3,1,12,9,11,6,8,10,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step397334 : Forces 13 101 14 [3,1,0,9,11,6,8,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397335 : Forces 13 101 14 [3,1,13,9,11,6,8,10,12,0,2,5] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step397336 : Forces 13 101 14 [3,1,0,9,11,6,8,10,12,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336149 : Forces 13 101 13 [3,1,0,9,11,6,8,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step397334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336150 : Forces 13 101 13 [3,1,0,9,11,6,8,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240689 : Forces 13 101 12 [3,1,0,9,11,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step336147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336149⟩, step336150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336151 : Forces 13 101 13 [3,1,0,9,0,6,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336152 : Forces 13 101 13 [3,1,12,9,0,6,8,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step336153 : Forces 13 101 13 [3,1,0,9,12,6,8,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336154 : Forces 13 101 13 [3,1,0,9,0,6,8,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240690 : Forces 13 101 12 [3,1,0,9,0,6,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336152⟩, True.intro⟩, step336153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240691 : Forces 13 101 12 [3,1,0,9,0,6,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157770 : Forces 13 101 11 [3,1,0,9,0,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240688⟩, True.intro⟩, step240689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240690⟩, step240691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240692 : Forces 13 101 12 [3,1,0,9,0,6,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240693 : Forces 13 101 12 [3,1,11,9,0,6,8,0,10,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step336155 : Forces 13 101 13 [3,1,0,9,11,6,8,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336156 : Forces 13 101 13 [3,1,12,9,11,6,8,0,10,0,2,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step336157 : Forces 13 101 13 [3,1,0,9,11,6,8,12,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step336158 : Forces 13 101 13 [3,1,0,9,11,6,8,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240694 : Forces 13 101 12 [3,1,0,9,11,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336157⟩, True.intro⟩, step336158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336159 : Forces 13 101 13 [3,1,0,9,0,6,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336160 : Forces 13 101 13 [3,1,12,9,0,6,8,11,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step336161 : Forces 13 101 13 [3,1,0,9,12,6,8,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336162 : Forces 13 101 13 [3,1,0,9,0,6,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240695 : Forces 13 101 12 [3,1,0,9,0,6,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step336159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336160⟩, True.intro⟩, step336161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240696 : Forces 13 101 12 [3,1,0,9,0,6,8,0,10,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157771 : Forces 13 101 11 [3,1,0,9,0,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240693⟩, True.intro⟩, step240694⟩, True.intro⟩, True.intro⟩, step240695⟩, True.intro⟩, step240696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157772 : Forces 13 101 11 [3,1,0,9,0,6,8,0,0,10,2,5] [] Required := by
  refine priced 10002 [(833,p 0xca64a0e21061e314824418820c2),(834,p 0xba6420e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step93909 : Forces 13 101 10 [3,1,0,9,0,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157768⟩, True.intro⟩, step157769⟩, True.intro⟩, True.intro⟩, step157770⟩, step157771⟩, step157772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157773 : Forces 13 101 11 [3,1,0,0,9,6,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157774 : Forces 13 101 11 [3,1,10,0,9,6,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step240697 : Forces 13 101 12 [3,1,0,10,9,6,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240698 : Forces 13 101 12 [3,1,11,10,9,6,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240699 : Forces 13 101 12 [3,1,0,10,9,6,8,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step336163 : Forces 13 101 13 [3,1,0,10,9,6,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336164 : Forces 13 101 13 [3,1,12,10,9,6,8,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step336165 : Forces 13 101 13 [3,1,0,10,9,6,8,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step336166 : Forces 13 101 13 [3,1,0,10,9,6,8,0,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240700 : Forces 13 101 12 [3,1,0,10,9,6,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step336163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336165⟩, True.intro⟩, step336166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240701 : Forces 13 101 12 [3,1,0,10,9,6,8,0,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x1321080e18c4),(1,p 0x264210)] ?_
  decide +kernel

theorem step157775 : Forces 13 101 11 [3,1,0,10,9,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240699⟩, step240700⟩, step240701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240702 : Forces 13 101 12 [3,1,0,0,9,6,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240703 : Forces 13 101 12 [3,1,11,0,9,6,8,10,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step336167 : Forces 13 101 13 [3,1,0,11,9,6,8,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336168 : Forces 13 101 13 [3,1,12,11,9,6,8,10,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step397337 : Forces 13 101 14 [3,1,0,11,9,6,8,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397338 : Forces 13 101 14 [3,1,13,11,9,6,8,10,12,0,2,5] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step397339 : Forces 13 101 14 [3,1,0,11,9,6,8,10,12,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step336169 : Forces 13 101 13 [3,1,0,11,9,6,8,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step397337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336170 : Forces 13 101 13 [3,1,0,11,9,6,8,10,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240704 : Forces 13 101 12 [3,1,0,11,9,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step336167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336169⟩, step336170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336171 : Forces 13 101 13 [3,1,0,0,9,6,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336172 : Forces 13 101 13 [3,1,12,0,9,6,8,10,11,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step336173 : Forces 13 101 13 [3,1,0,12,9,6,8,10,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336174 : Forces 13 101 13 [3,1,0,0,9,6,8,10,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240705 : Forces 13 101 12 [3,1,0,0,9,6,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step336171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336172⟩, step336173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240706 : Forces 13 101 12 [3,1,0,0,9,6,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157776 : Forces 13 101 11 [3,1,0,0,9,6,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240703⟩, step240704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240705⟩, step240706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240707 : Forces 13 101 12 [3,1,0,0,9,6,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240708 : Forces 13 101 12 [3,1,11,0,9,6,8,0,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step336175 : Forces 13 101 13 [3,1,0,11,9,6,8,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336176 : Forces 13 101 13 [3,1,12,11,9,6,8,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step336177 : Forces 13 101 13 [3,1,0,11,9,6,8,12,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step336178 : Forces 13 101 13 [3,1,0,11,9,6,8,0,10,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240709 : Forces 13 101 12 [3,1,0,11,9,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step336175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336177⟩, True.intro⟩, step336178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336179 : Forces 13 101 13 [3,1,0,0,9,6,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336180 : Forces 13 101 13 [3,1,12,0,9,6,8,11,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step336181 : Forces 13 101 13 [3,1,0,12,9,6,8,11,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336182 : Forces 13 101 13 [3,1,0,0,9,6,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240710 : Forces 13 101 12 [3,1,0,0,9,6,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step336179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336180⟩, step336181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240711 : Forces 13 101 12 [3,1,0,0,9,6,8,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step157777 : Forces 13 101 11 [3,1,0,0,9,6,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240708⟩, step240709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240710⟩, True.intro⟩, step240711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157778 : Forces 13 101 11 [3,1,0,0,9,6,8,0,0,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e990838d1c318818c2),(1,p 0x2a890838d1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step93910 : Forces 13 101 10 [3,1,0,0,9,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157774⟩, step157775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157776⟩, step157777⟩, step157778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157779 : Forces 13 101 11 [3,1,0,0,0,6,8,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157780 : Forces 13 101 11 [3,1,10,0,0,6,8,9,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step240712 : Forces 13 101 12 [3,1,0,10,0,6,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step240713 : Forces 13 101 12 [3,1,11,10,0,6,8,9,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step240714 : Forces 13 101 12 [3,1,0,10,11,6,8,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step336183 : Forces 13 101 13 [3,1,0,10,0,6,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336184 : Forces 13 101 13 [3,1,12,10,0,6,8,9,11,0,2,5] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step336185 : Forces 13 101 13 [3,1,0,10,12,6,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336186 : Forces 13 101 13 [3,1,0,10,0,6,8,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240715 : Forces 13 101 12 [3,1,0,10,0,6,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336184⟩, True.intro⟩, step336185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336187 : Forces 13 101 13 [3,1,0,10,0,6,8,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336188 : Forces 13 101 13 [3,1,12,10,0,6,8,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336189 : Forces 13 101 13 [3,1,0,10,12,6,8,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step336190 : Forces 13 101 13 [3,1,0,10,0,6,8,9,12,11,2,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step240716 : Forces 13 101 12 [3,1,0,10,0,6,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step336187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336188⟩, True.intro⟩, step336189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157781 : Forces 13 101 11 [3,1,0,10,0,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240713⟩, True.intro⟩, step240714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240715⟩, step240716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240717 : Forces 13 101 12 [3,1,0,0,10,6,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240718 : Forces 13 101 12 [3,1,11,0,10,6,8,9,0,0,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step336191 : Forces 13 101 13 [3,1,0,11,10,6,8,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336192 : Forces 13 101 13 [3,1,12,11,10,6,8,9,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step336193 : Forces 13 101 13 [3,1,0,11,10,6,8,9,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336194 : Forces 13 101 13 [3,1,0,11,10,6,8,9,0,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240719 : Forces 13 101 12 [3,1,0,11,10,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step336191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336193⟩, step336194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336195 : Forces 13 101 13 [3,1,0,0,10,6,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336196 : Forces 13 101 13 [3,1,12,0,10,6,8,9,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step336197 : Forces 13 101 13 [3,1,0,12,10,6,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336198 : Forces 13 101 13 [3,1,0,0,10,6,8,9,11,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240720 : Forces 13 101 12 [3,1,0,0,10,6,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step336195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336196⟩, step336197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240721 : Forces 13 101 12 [3,1,0,0,10,6,8,9,0,11,2,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step157782 : Forces 13 101 11 [3,1,0,0,10,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240718⟩, step240719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240720⟩, step240721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240722 : Forces 13 101 12 [3,1,0,0,0,6,8,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240723 : Forces 13 101 12 [3,1,11,0,0,6,8,9,10,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step336199 : Forces 13 101 13 [3,1,0,11,0,6,8,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336200 : Forces 13 101 13 [3,1,12,11,0,6,8,9,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step336201 : Forces 13 101 13 [3,1,0,11,12,6,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336202 : Forces 13 101 13 [3,1,0,11,0,6,8,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240724 : Forces 13 101 12 [3,1,0,11,0,6,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step336199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336200⟩, True.intro⟩, step336201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240725 : Forces 13 101 12 [3,1,0,0,11,6,8,9,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step240726 : Forces 13 101 12 [3,1,0,0,0,6,8,9,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step157783 : Forces 13 101 11 [3,1,0,0,0,6,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240723⟩, step240724⟩, step240725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157784 : Forces 13 101 11 [3,1,0,0,0,6,8,9,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step93911 : Forces 13 101 10 [3,1,0,0,0,6,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157780⟩, step157781⟩, step157782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157783⟩, step157784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157785 : Forces 13 101 11 [3,1,0,0,0,6,8,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157786 : Forces 13 101 11 [3,1,10,0,0,6,8,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step240727 : Forces 13 101 12 [3,1,0,10,0,6,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step240728 : Forces 13 101 12 [3,1,11,10,0,6,8,0,9,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step336203 : Forces 13 101 13 [3,1,0,10,11,6,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336204 : Forces 13 101 13 [3,1,12,10,11,6,8,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336205 : Forces 13 101 13 [3,1,0,10,11,6,8,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336206 : Forces 13 101 13 [3,1,0,10,11,6,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240729 : Forces 13 101 12 [3,1,0,10,11,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336205⟩, True.intro⟩, step336206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336207 : Forces 13 101 13 [3,1,0,10,0,6,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336208 : Forces 13 101 13 [3,1,12,10,0,6,8,11,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step336209 : Forces 13 101 13 [3,1,0,10,12,6,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336210 : Forces 13 101 13 [3,1,0,10,0,6,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240730 : Forces 13 101 12 [3,1,0,10,0,6,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336208⟩, True.intro⟩, step336209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240731 : Forces 13 101 12 [3,1,0,10,0,6,8,0,9,11,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step157787 : Forces 13 101 11 [3,1,0,10,0,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240728⟩, True.intro⟩, step240729⟩, True.intro⟩, True.intro⟩, step240730⟩, True.intro⟩, step240731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240732 : Forces 13 101 12 [3,1,0,0,10,6,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240733 : Forces 13 101 12 [3,1,11,0,10,6,8,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x64c524992838841868841842082102),(1428,p 0x14a5084202108),(1429,p 0x4210)] ?_
  decide +kernel

theorem step336211 : Forces 13 101 13 [3,1,0,11,10,6,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336212 : Forces 13 101 13 [3,1,12,11,10,6,8,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step336213 : Forces 13 101 13 [3,1,0,11,10,6,8,12,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step336214 : Forces 13 101 13 [3,1,0,11,10,6,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step240734 : Forces 13 101 12 [3,1,0,11,10,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step336211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336213⟩, True.intro⟩, step336214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336215 : Forces 13 101 13 [3,1,0,0,10,6,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336216 : Forces 13 101 13 [3,1,12,0,10,6,8,11,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step336217 : Forces 13 101 13 [3,1,0,12,10,6,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step336218 : Forces 13 101 13 [3,1,0,0,10,6,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240735 : Forces 13 101 12 [3,1,0,0,10,6,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step336215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336216⟩, step336217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240736 : Forces 13 101 12 [3,1,0,0,10,6,8,0,9,11,2,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step157788 : Forces 13 101 11 [3,1,0,0,10,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240733⟩, step240734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240735⟩, True.intro⟩, step240736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240737 : Forces 13 101 12 [3,1,0,0,0,6,8,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step240738 : Forces 13 101 12 [3,1,11,0,0,6,8,10,9,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step336219 : Forces 13 101 13 [3,1,0,11,0,6,8,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336220 : Forces 13 101 13 [3,1,12,11,0,6,8,10,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step336221 : Forces 13 101 13 [3,1,0,11,12,6,8,10,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step336222 : Forces 13 101 13 [3,1,0,11,0,6,8,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240739 : Forces 13 101 12 [3,1,0,11,0,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step336219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336220⟩, True.intro⟩, step336221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336223 : Forces 13 101 13 [3,1,0,0,11,6,8,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336224 : Forces 13 101 13 [3,1,12,0,11,6,8,10,9,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step397340 : Forces 13 101 14 [3,1,0,12,11,6,8,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397341 : Forces 13 101 14 [3,1,13,12,11,6,8,10,9,0,2,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step397342 : Forces 13 101 14 [3,1,0,12,11,6,8,10,9,13,2,5] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step336225 : Forces 13 101 13 [3,1,0,12,11,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step397340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336226 : Forces 13 101 13 [3,1,0,0,11,6,8,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240740 : Forces 13 101 12 [3,1,0,0,11,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step336223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336224⟩, step336225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240741 : Forces 13 101 12 [3,1,0,0,0,6,8,10,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157789 : Forces 13 101 11 [3,1,0,0,0,6,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step240737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240738⟩, step240739⟩, step240740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157790 : Forces 13 101 11 [3,1,0,0,0,6,8,0,9,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93912 : Forces 13 101 10 [3,1,0,0,0,6,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157786⟩, step157787⟩, step157788⟩, True.intro⟩, True.intro⟩, step157789⟩, True.intro⟩, step157790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93913 : Forces 13 101 10 [3,1,0,0,0,6,8,0,0,9,2,5] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x4d121071a48e18c4),(1,p 0x132108162108)] ?_
  decide +kernel

theorem step45785 : Forces 13 101 9 [3,1,0,0,0,6,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93908⟩, step93909⟩, step93910⟩, True.intro⟩, True.intro⟩, step93911⟩, step93912⟩, step93913⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
