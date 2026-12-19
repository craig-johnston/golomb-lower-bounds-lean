import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65873 : Forces 13 101 10 [1,6,0,0,0,8,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step120956 : Forces 13 101 11 [1,6,9,0,0,8,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step192778 : Forces 13 101 12 [1,6,9,10,0,8,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step192779 : Forces 13 101 12 [1,6,9,10,11,8,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step192780 : Forces 13 101 12 [1,6,9,10,0,8,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step364320 : Forces 13 101 14 [1,6,9,10,0,8,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364321 : Forces 13 101 14 [1,6,9,10,13,8,4,0,11,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step364322 : Forces 13 101 14 [1,6,9,10,0,8,4,13,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step364323 : Forces 13 101 14 [1,6,9,10,0,8,4,0,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281195 : Forces 13 101 13 [1,6,9,10,0,8,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364321⟩, True.intro⟩, True.intro⟩, step364322⟩, True.intro⟩, step364323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192781 : Forces 13 101 12 [1,6,9,10,0,8,4,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281195
  decide +kernel

theorem step192782 : Forces 13 101 12 [1,6,9,10,0,8,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120957 : Forces 13 101 11 [1,6,9,10,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192779⟩, True.intro⟩, True.intro⟩, step192780⟩, step192781⟩, step192782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192783 : Forces 13 101 12 [1,6,9,0,10,8,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step192784 : Forces 13 101 12 [1,6,9,11,10,8,4,0,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xcb29928389418420a),(1,p 0x6574c841c420c)] ?_
  decide +kernel

theorem step192785 : Forces 13 101 12 [1,6,9,0,10,8,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step364324 : Forces 13 101 14 [1,6,9,0,10,8,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364325 : Forces 13 101 14 [1,6,9,13,10,8,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step411781 : Forces 13 101 15 [1,6,9,0,10,8,4,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411782 : Forces 13 101 15 [1,6,9,14,10,8,4,13,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step411783 : Forces 13 101 15 [1,6,9,0,10,8,4,13,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364326 : Forces 13 101 14 [1,6,9,0,10,8,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step411781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364327 : Forces 13 101 14 [1,6,9,0,10,8,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281196 : Forces 13 101 13 [1,6,9,0,10,8,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364326⟩, True.intro⟩, step364327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192786 : Forces 13 101 12 [1,6,9,0,10,8,4,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281196
  decide +kernel

theorem step192787 : Forces 13 101 12 [1,6,9,0,10,8,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120958 : Forces 13 101 11 [1,6,9,0,10,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192785⟩, step192786⟩, step192787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120959 : Forces 13 101 11 [1,6,9,0,0,8,4,10,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x172529162108),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step192788 : Forces 13 101 12 [1,6,9,0,0,8,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364328 : Forces 13 101 14 [1,6,9,11,0,8,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411784 : Forces 13 101 15 [1,6,9,11,13,8,4,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411785 : Forces 13 101 15 [1,6,9,11,13,8,4,14,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step411786 : Forces 13 101 15 [1,6,9,11,13,8,4,0,10,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step364329 : Forces 13 101 14 [1,6,9,11,13,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411785⟩, True.intro⟩, step411786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364330 : Forces 13 101 14 [1,6,9,11,0,8,4,13,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step364331 : Forces 13 101 14 [1,6,9,11,0,8,4,0,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281197 : Forces 13 101 13 [1,6,9,11,0,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364329⟩, True.intro⟩, True.intro⟩, step364330⟩, True.intro⟩, step364331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192789 : Forces 13 101 12 [1,6,9,11,0,8,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281197
  decide +kernel

theorem step364332 : Forces 13 101 14 [1,6,9,0,11,8,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411787 : Forces 13 101 15 [1,6,9,13,11,8,4,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411788 : Forces 13 101 15 [1,6,9,13,11,8,4,14,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step411789 : Forces 13 101 15 [1,6,9,13,11,8,4,0,10,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364333 : Forces 13 101 14 [1,6,9,13,11,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411788⟩, True.intro⟩, step411789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364334 : Forces 13 101 14 [1,6,9,0,11,8,4,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step364335 : Forces 13 101 14 [1,6,9,0,11,8,4,0,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step281198 : Forces 13 101 13 [1,6,9,0,11,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364334⟩, True.intro⟩, step364335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192790 : Forces 13 101 12 [1,6,9,0,11,8,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281198
  decide +kernel

theorem step192791 : Forces 13 101 12 [1,6,9,0,0,8,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step192792 : Forces 13 101 12 [1,6,9,0,0,8,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120960 : Forces 13 101 11 [1,6,9,0,0,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192789⟩, step192790⟩, True.intro⟩, True.intro⟩, step192791⟩, True.intro⟩, step192792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120961 : Forces 13 101 11 [1,6,9,0,0,8,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65874 : Forces 13 101 10 [1,6,9,0,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120957⟩, step120958⟩, True.intro⟩, True.intro⟩, step120959⟩, step120960⟩, step120961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120962 : Forces 13 101 11 [1,6,0,9,0,8,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step192793 : Forces 13 101 12 [1,6,10,9,0,8,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step192794 : Forces 13 101 12 [1,6,10,9,11,8,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step364336 : Forces 13 101 14 [1,6,10,9,0,8,4,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step364337 : Forces 13 101 14 [1,6,10,9,13,8,4,11,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step411790 : Forces 13 101 15 [1,6,10,9,0,8,4,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411791 : Forces 13 101 15 [1,6,10,9,14,8,4,11,13,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step411792 : Forces 13 101 15 [1,6,10,9,0,8,4,11,13,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step364338 : Forces 13 101 14 [1,6,10,9,0,8,4,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step411790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364339 : Forces 13 101 14 [1,6,10,9,0,8,4,11,0,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281199 : Forces 13 101 13 [1,6,10,9,0,8,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step364336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364338⟩, step364339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192795 : Forces 13 101 12 [1,6,10,9,0,8,4,11,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281199
  decide +kernel

theorem step364340 : Forces 13 101 14 [1,6,10,9,0,8,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364341 : Forces 13 101 14 [1,6,10,9,13,8,4,0,11,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step364342 : Forces 13 101 14 [1,6,10,9,0,8,4,13,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step364343 : Forces 13 101 14 [1,6,10,9,0,8,4,0,11,13,2,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step281200 : Forces 13 101 13 [1,6,10,9,0,8,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364341⟩, True.intro⟩, True.intro⟩, step364342⟩, True.intro⟩, step364343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192796 : Forces 13 101 12 [1,6,10,9,0,8,4,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281200
  decide +kernel

theorem step192797 : Forces 13 101 12 [1,6,10,9,0,8,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120963 : Forces 13 101 11 [1,6,10,9,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192794⟩, True.intro⟩, True.intro⟩, step192795⟩, step192796⟩, step192797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192798 : Forces 13 101 12 [1,6,0,9,10,8,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step192799 : Forces 13 101 12 [1,6,11,9,10,8,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step364344 : Forces 13 101 14 [1,6,0,9,10,8,4,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364345 : Forces 13 101 14 [1,6,13,9,10,8,4,11,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step411793 : Forces 13 101 15 [1,6,0,9,10,8,4,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411794 : Forces 13 101 15 [1,6,14,9,10,8,4,11,13,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step411795 : Forces 13 101 15 [1,6,0,9,10,8,4,11,13,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step364346 : Forces 13 101 14 [1,6,0,9,10,8,4,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step411793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364347 : Forces 13 101 14 [1,6,0,9,10,8,4,11,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281201 : Forces 13 101 13 [1,6,0,9,10,8,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step364344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364346⟩, step364347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192800 : Forces 13 101 12 [1,6,0,9,10,8,4,11,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281201
  decide +kernel

theorem step364348 : Forces 13 101 14 [1,6,0,9,10,8,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364349 : Forces 13 101 14 [1,6,13,9,10,8,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step411796 : Forces 13 101 15 [1,6,0,9,10,8,4,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435663 : Forces 13 101 16 [1,6,14,9,10,8,4,13,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step435664 : Forces 13 101 16 [1,6,14,9,10,8,4,13,11,15,2,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step411797 : Forces 13 101 15 [1,6,14,9,10,8,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step435663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411798 : Forces 13 101 15 [1,6,0,9,10,8,4,13,11,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step364350 : Forces 13 101 14 [1,6,0,9,10,8,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step411796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364351 : Forces 13 101 14 [1,6,0,9,10,8,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281202 : Forces 13 101 13 [1,6,0,9,10,8,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364350⟩, True.intro⟩, step364351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192801 : Forces 13 101 12 [1,6,0,9,10,8,4,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281202
  decide +kernel

theorem step411799 : Forces 13 101 15 [1,6,0,9,10,8,4,0,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step411800 : Forces 13 101 15 [1,6,14,9,10,8,4,0,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x9a2420e)] ?_
  decide +kernel

theorem step411801 : Forces 13 101 15 [1,6,0,9,10,8,4,14,0,11,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step411802 : Forces 13 101 15 [1,6,0,9,10,8,4,0,14,11,2,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step364352 : Forces 13 101 14 [1,6,0,9,10,8,4,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step411799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411801⟩, step411802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281203 : Forces 13 101 13 [1,6,0,9,10,8,4,0,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364352
  decide +kernel

theorem step192802 : Forces 13 101 12 [1,6,0,9,10,8,4,0,0,11,2,3] [] Required := by
  refine advance 5 7 ?_ step281203
  decide +kernel

theorem step120964 : Forces 13 101 11 [1,6,0,9,10,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192800⟩, step192801⟩, step192802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192803 : Forces 13 101 12 [1,6,0,9,0,8,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step364353 : Forces 13 101 14 [1,6,11,9,0,8,4,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step364354 : Forces 13 101 14 [1,6,11,9,13,8,4,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step364355 : Forces 13 101 14 [1,6,11,9,0,8,4,10,13,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step364356 : Forces 13 101 14 [1,6,11,9,0,8,4,10,0,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281204 : Forces 13 101 13 [1,6,11,9,0,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step364353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364355⟩, step364356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192804 : Forces 13 101 12 [1,6,11,9,0,8,4,10,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281204
  decide +kernel

theorem step364357 : Forces 13 101 14 [1,6,0,9,11,8,4,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364358 : Forces 13 101 14 [1,6,13,9,11,8,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step364359 : Forces 13 101 14 [1,6,0,9,11,8,4,10,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step445692 : Forces 13 101 17 [1,6,0,9,11,8,4,10,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445693 : Forces 13 101 17 [1,6,16,9,11,8,4,10,0,13,2,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step449552 : Forces 13 101 18 [1,6,0,9,11,8,4,10,16,13,2,3] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449553 : Forces 13 101 18 [1,6,17,9,11,8,4,10,16,13,2,3] [] Required := by
  refine collision 0 5 7 12 44 ?_
  decide +kernel

theorem step445694 : Forces 13 101 17 [1,6,0,9,11,8,4,10,16,13,2,3] [] Required := by
  refine splitGap ?_ step449552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435665 : Forces 13 101 16 [1,6,0,9,11,8,4,10,0,13,2,3] [] Required := by
  refine splitGap ?_ step445692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411803 : Forces 13 101 15 [1,6,0,9,11,8,4,10,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435665
  decide +kernel

theorem step364360 : Forces 13 101 14 [1,6,0,9,11,8,4,10,0,13,2,3] [] Required := by
  refine advance 6 8 ?_ step411803
  decide +kernel

theorem step281205 : Forces 13 101 13 [1,6,0,9,11,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step364357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364359⟩, step364360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192805 : Forces 13 101 12 [1,6,0,9,11,8,4,10,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281205
  decide +kernel

theorem step364361 : Forces 13 101 14 [1,6,0,9,0,8,4,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364362 : Forces 13 101 14 [1,6,13,9,0,8,4,10,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step364363 : Forces 13 101 14 [1,6,0,9,13,8,4,10,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step445695 : Forces 13 101 17 [1,6,0,9,0,8,4,10,11,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445696 : Forces 13 101 17 [1,6,16,9,0,8,4,10,11,13,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step445697 : Forces 13 101 17 [1,6,0,9,16,8,4,10,11,13,2,3] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step435666 : Forces 13 101 16 [1,6,0,9,0,8,4,10,11,13,2,3] [] Required := by
  refine splitGap ?_ step445695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445696⟩, True.intro⟩, step445697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411804 : Forces 13 101 15 [1,6,0,9,0,8,4,10,11,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435666
  decide +kernel

theorem step364364 : Forces 13 101 14 [1,6,0,9,0,8,4,10,11,13,2,3] [] Required := by
  refine advance 6 8 ?_ step411804
  decide +kernel

theorem step281206 : Forces 13 101 13 [1,6,0,9,0,8,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step364361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364362⟩, True.intro⟩, step364363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192806 : Forces 13 101 12 [1,6,0,9,0,8,4,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281206
  decide +kernel

theorem step192807 : Forces 13 101 12 [1,6,0,9,0,8,4,10,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x12948629418c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step120965 : Forces 13 101 11 [1,6,0,9,0,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192804⟩, True.intro⟩, step192805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192806⟩, step192807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192808 : Forces 13 101 12 [1,6,0,9,0,8,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364365 : Forces 13 101 14 [1,6,11,9,0,8,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411805 : Forces 13 101 15 [1,6,11,9,13,8,4,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411806 : Forces 13 101 15 [1,6,11,9,13,8,4,14,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step411807 : Forces 13 101 15 [1,6,11,9,13,8,4,0,10,14,2,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step364366 : Forces 13 101 14 [1,6,11,9,13,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step411805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411806⟩, True.intro⟩, step411807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364367 : Forces 13 101 14 [1,6,11,9,0,8,4,13,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step364368 : Forces 13 101 14 [1,6,11,9,0,8,4,0,10,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281207 : Forces 13 101 13 [1,6,11,9,0,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364366⟩, True.intro⟩, True.intro⟩, step364367⟩, True.intro⟩, step364368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192809 : Forces 13 101 12 [1,6,11,9,0,8,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281207
  decide +kernel

theorem step364369 : Forces 13 101 14 [1,6,0,9,11,8,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364370 : Forces 13 101 14 [1,6,13,9,11,8,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step364371 : Forces 13 101 14 [1,6,0,9,11,8,4,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step364372 : Forces 13 101 14 [1,6,0,9,11,8,4,0,10,13,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step281208 : Forces 13 101 13 [1,6,0,9,11,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364371⟩, True.intro⟩, step364372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192810 : Forces 13 101 12 [1,6,0,9,11,8,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281208
  decide +kernel

theorem step364373 : Forces 13 101 14 [1,6,0,9,0,8,4,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411808 : Forces 13 101 15 [1,6,13,9,0,8,4,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411809 : Forces 13 101 15 [1,6,13,9,14,8,4,11,10,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step411810 : Forces 13 101 15 [1,6,13,9,0,8,4,11,10,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364374 : Forces 13 101 14 [1,6,13,9,0,8,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step411808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364375 : Forces 13 101 14 [1,6,0,9,13,8,4,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step364376 : Forces 13 101 14 [1,6,0,9,0,8,4,11,10,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281209 : Forces 13 101 13 [1,6,0,9,0,8,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step364373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364374⟩, True.intro⟩, step364375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192811 : Forces 13 101 12 [1,6,0,9,0,8,4,11,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281209
  decide +kernel

theorem step411811 : Forces 13 101 15 [1,6,0,9,0,8,4,0,10,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step411812 : Forces 13 101 15 [1,6,14,9,0,8,4,0,10,11,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step411813 : Forces 13 101 15 [1,6,0,9,14,8,4,0,10,11,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step411814 : Forces 13 101 15 [1,6,0,9,0,8,4,14,10,11,2,3] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step364377 : Forces 13 101 14 [1,6,0,9,0,8,4,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step411811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411812⟩, True.intro⟩, step411813⟩, True.intro⟩, True.intro⟩, step411814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281210 : Forces 13 101 13 [1,6,0,9,0,8,4,0,10,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364377
  decide +kernel

theorem step192812 : Forces 13 101 12 [1,6,0,9,0,8,4,0,10,11,2,3] [] Required := by
  refine advance 5 7 ?_ step281210
  decide +kernel

theorem step120966 : Forces 13 101 11 [1,6,0,9,0,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192809⟩, True.intro⟩, step192810⟩, True.intro⟩, True.intro⟩, step192811⟩, True.intro⟩, step192812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120967 : Forces 13 101 11 [1,6,0,9,0,8,4,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65875 : Forces 13 101 10 [1,6,0,9,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120963⟩, True.intro⟩, step120964⟩, True.intro⟩, True.intro⟩, step120965⟩, step120966⟩, step120967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120968 : Forces 13 101 11 [1,6,0,0,9,8,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step120969 : Forces 13 101 11 [1,6,10,0,9,8,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step192813 : Forces 13 101 12 [1,6,0,10,9,8,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step192814 : Forces 13 101 12 [1,6,11,10,9,8,4,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step364378 : Forces 13 101 14 [1,6,0,10,9,8,4,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364379 : Forces 13 101 14 [1,6,13,10,9,8,4,11,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step411815 : Forces 13 101 15 [1,6,0,10,9,8,4,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411816 : Forces 13 101 15 [1,6,14,10,9,8,4,11,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step411817 : Forces 13 101 15 [1,6,0,10,9,8,4,11,13,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step364380 : Forces 13 101 14 [1,6,0,10,9,8,4,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step411815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364381 : Forces 13 101 14 [1,6,0,10,9,8,4,11,0,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281211 : Forces 13 101 13 [1,6,0,10,9,8,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step364378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364380⟩, step364381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192815 : Forces 13 101 12 [1,6,0,10,9,8,4,11,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281211
  decide +kernel

theorem step364382 : Forces 13 101 14 [1,6,0,10,9,8,4,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364383 : Forces 13 101 14 [1,6,13,10,9,8,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step364384 : Forces 13 101 14 [1,6,0,10,9,8,4,13,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step411818 : Forces 13 101 15 [1,6,0,10,9,8,4,0,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step411819 : Forces 13 101 15 [1,6,14,10,9,8,4,0,11,13,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step411820 : Forces 13 101 15 [1,6,0,10,9,8,4,14,11,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step364385 : Forces 13 101 14 [1,6,0,10,9,8,4,0,11,13,2,3] [] Required := by
  refine splitGap ?_ step411818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281212 : Forces 13 101 13 [1,6,0,10,9,8,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step364382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364384⟩, True.intro⟩, step364385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192816 : Forces 13 101 12 [1,6,0,10,9,8,4,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281212
  decide +kernel

theorem step192817 : Forces 13 101 12 [1,6,0,10,9,8,4,0,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x9a2420e1c318818c2),(1,p 0x1344841c18c6),(2,p 0x4a52)] ?_
  decide +kernel

theorem step120970 : Forces 13 101 11 [1,6,0,10,9,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192815⟩, step192816⟩, step192817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192818 : Forces 13 101 12 [1,6,0,0,9,8,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192819 : Forces 13 101 12 [1,6,11,0,9,8,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step364386 : Forces 13 101 14 [1,6,0,11,9,8,4,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364387 : Forces 13 101 14 [1,6,13,11,9,8,4,10,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step435667 : Forces 13 101 16 [1,6,0,11,9,8,4,10,13,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435668 : Forces 13 101 16 [1,6,15,11,9,8,4,10,13,0,2,3] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step435669 : Forces 13 101 16 [1,6,0,11,9,8,4,10,13,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step411821 : Forces 13 101 15 [1,6,0,11,9,8,4,10,13,0,2,3] [] Required := by
  refine splitGap ?_ step435667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364388 : Forces 13 101 14 [1,6,0,11,9,8,4,10,13,0,2,3] [] Required := by
  refine advance 6 8 ?_ step411821
  decide +kernel

theorem step364389 : Forces 13 101 14 [1,6,0,11,9,8,4,10,0,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step281213 : Forces 13 101 13 [1,6,0,11,9,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step364386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364388⟩, step364389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192820 : Forces 13 101 12 [1,6,0,11,9,8,4,10,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281213
  decide +kernel

theorem step192821 : Forces 13 101 12 [1,6,0,0,9,8,4,10,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step192822 : Forces 13 101 12 [1,6,0,0,9,8,4,10,0,11,2,3] [] Required := by
  refine priced 2 [(2,p 0x25291218c6)] ?_
  decide +kernel

theorem step120971 : Forces 13 101 11 [1,6,0,0,9,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192819⟩, step192820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192821⟩, step192822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192823 : Forces 13 101 12 [1,6,0,0,9,8,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step192824 : Forces 13 101 12 [1,6,11,0,9,8,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step364390 : Forces 13 101 14 [1,6,0,11,9,8,4,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364391 : Forces 13 101 14 [1,6,13,11,9,8,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step364392 : Forces 13 101 14 [1,6,0,11,9,8,4,13,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step364393 : Forces 13 101 14 [1,6,0,11,9,8,4,0,10,13,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step281214 : Forces 13 101 13 [1,6,0,11,9,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step364390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364392⟩, True.intro⟩, step364393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192825 : Forces 13 101 12 [1,6,0,11,9,8,4,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281214
  decide +kernel

theorem step192826 : Forces 13 101 12 [1,6,0,0,9,8,4,11,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step192827 : Forces 13 101 12 [1,6,0,0,9,8,4,0,10,11,2,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step120972 : Forces 13 101 11 [1,6,0,0,9,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192824⟩, step192825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192826⟩, True.intro⟩, step192827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120973 : Forces 13 101 11 [1,6,0,0,9,8,4,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65876 : Forces 13 101 10 [1,6,0,0,9,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120969⟩, step120970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120971⟩, step120972⟩, step120973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120974 : Forces 13 101 11 [1,6,0,0,0,8,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step120975 : Forces 13 101 11 [1,6,10,0,0,8,4,9,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x172529162108),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step192828 : Forces 13 101 12 [1,6,0,10,0,8,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step192829 : Forces 13 101 12 [1,6,11,10,0,8,4,9,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step192830 : Forces 13 101 12 [1,6,0,10,11,8,4,9,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step411822 : Forces 13 101 15 [1,6,0,10,0,8,4,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411823 : Forces 13 101 15 [1,6,14,10,0,8,4,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411824 : Forces 13 101 15 [1,6,0,10,14,8,4,9,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step435670 : Forces 13 101 16 [1,6,0,10,0,8,4,9,11,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435671 : Forces 13 101 16 [1,6,15,10,0,8,4,9,11,14,2,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step435672 : Forces 13 101 16 [1,6,0,10,15,8,4,9,11,14,2,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step411825 : Forces 13 101 15 [1,6,0,10,0,8,4,9,11,14,2,3] [] Required := by
  refine splitGap ?_ step435670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435671⟩, True.intro⟩, step435672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364394 : Forces 13 101 14 [1,6,0,10,0,8,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step411822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411823⟩, True.intro⟩, step411824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281215 : Forces 13 101 13 [1,6,0,10,0,8,4,9,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364394
  decide +kernel

theorem step192831 : Forces 13 101 12 [1,6,0,10,0,8,4,9,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281215
  decide +kernel

theorem step192832 : Forces 13 101 12 [1,6,0,10,0,8,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120976 : Forces 13 101 11 [1,6,0,10,0,8,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192829⟩, True.intro⟩, step192830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192831⟩, step192832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192833 : Forces 13 101 12 [1,6,0,0,10,8,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step192834 : Forces 13 101 12 [1,6,11,0,10,8,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step192835 : Forces 13 101 12 [1,6,0,11,10,8,4,9,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step192836 : Forces 13 101 12 [1,6,0,0,10,8,4,9,11,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x18a50b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step192837 : Forces 13 101 12 [1,6,0,0,10,8,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120977 : Forces 13 101 11 [1,6,0,0,10,8,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192834⟩, step192835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192836⟩, step192837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192838 : Forces 13 101 12 [1,6,0,0,0,8,4,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step192839 : Forces 13 101 12 [1,6,11,0,0,8,4,9,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x314a1a2108),(3334,p 0x162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step411826 : Forces 13 101 15 [1,6,0,11,0,8,4,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step411827 : Forces 13 101 15 [1,6,14,11,0,8,4,9,10,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step435673 : Forces 13 101 16 [1,6,0,11,14,8,4,9,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435674 : Forces 13 101 16 [1,6,15,11,14,8,4,9,10,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step435675 : Forces 13 101 16 [1,6,0,11,14,8,4,9,10,15,2,3] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step411828 : Forces 13 101 15 [1,6,0,11,14,8,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step435673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411829 : Forces 13 101 15 [1,6,0,11,0,8,4,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364395 : Forces 13 101 14 [1,6,0,11,0,8,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step411826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411827⟩, True.intro⟩, step411828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281216 : Forces 13 101 13 [1,6,0,11,0,8,4,9,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364395
  decide +kernel

theorem step192840 : Forces 13 101 12 [1,6,0,11,0,8,4,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281216
  decide +kernel

theorem step192841 : Forces 13 101 12 [1,6,0,0,11,8,4,9,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step192842 : Forces 13 101 12 [1,6,0,0,0,8,4,9,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120978 : Forces 13 101 11 [1,6,0,0,0,8,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step192838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192839⟩, step192840⟩, step192841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120979 : Forces 13 101 11 [1,6,0,0,0,8,4,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65877 : Forces 13 101 10 [1,6,0,0,0,8,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120975⟩, step120976⟩, step120977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120978⟩, step120979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120980 : Forces 13 101 11 [1,6,0,0,0,8,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step192843 : Forces 13 101 12 [1,6,10,0,0,8,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364396 : Forces 13 101 14 [1,6,10,11,0,8,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364397 : Forces 13 101 14 [1,6,10,11,13,8,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step364398 : Forces 13 101 14 [1,6,10,11,0,8,4,13,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step364399 : Forces 13 101 14 [1,6,10,11,0,8,4,0,9,13,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step281217 : Forces 13 101 13 [1,6,10,11,0,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364397⟩, True.intro⟩, True.intro⟩, step364398⟩, True.intro⟩, step364399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192844 : Forces 13 101 12 [1,6,10,11,0,8,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281217
  decide +kernel

theorem step364400 : Forces 13 101 14 [1,6,10,0,11,8,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364401 : Forces 13 101 14 [1,6,10,13,11,8,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364402 : Forces 13 101 14 [1,6,10,0,11,8,4,13,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step364403 : Forces 13 101 14 [1,6,10,0,11,8,4,0,9,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step281218 : Forces 13 101 13 [1,6,10,0,11,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364402⟩, True.intro⟩, step364403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192845 : Forces 13 101 12 [1,6,10,0,11,8,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281218
  decide +kernel

theorem step364404 : Forces 13 101 14 [1,6,10,0,0,8,4,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step364405 : Forces 13 101 14 [1,6,10,13,0,8,4,11,9,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step411830 : Forces 13 101 15 [1,6,10,0,13,8,4,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411831 : Forces 13 101 15 [1,6,10,14,13,8,4,11,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step411832 : Forces 13 101 15 [1,6,10,0,13,8,4,11,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step364406 : Forces 13 101 14 [1,6,10,0,13,8,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step411830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364407 : Forces 13 101 14 [1,6,10,0,0,8,4,11,9,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281219 : Forces 13 101 13 [1,6,10,0,0,8,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step364404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364405⟩, step364406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192846 : Forces 13 101 12 [1,6,10,0,0,8,4,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281219
  decide +kernel

theorem step192847 : Forces 13 101 12 [1,6,10,0,0,8,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120981 : Forces 13 101 11 [1,6,10,0,0,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192844⟩, step192845⟩, True.intro⟩, True.intro⟩, step192846⟩, True.intro⟩, step192847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192848 : Forces 13 101 12 [1,6,0,10,0,8,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364408 : Forces 13 101 14 [1,6,11,10,0,8,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364409 : Forces 13 101 14 [1,6,11,10,13,8,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step364410 : Forces 13 101 14 [1,6,11,10,0,8,4,13,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step364411 : Forces 13 101 14 [1,6,11,10,0,8,4,0,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281220 : Forces 13 101 13 [1,6,11,10,0,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364409⟩, True.intro⟩, True.intro⟩, step364410⟩, True.intro⟩, step364411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192849 : Forces 13 101 12 [1,6,11,10,0,8,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281220
  decide +kernel

theorem step364412 : Forces 13 101 14 [1,6,0,10,11,8,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364413 : Forces 13 101 14 [1,6,13,10,11,8,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step411833 : Forces 13 101 15 [1,6,0,10,11,8,4,13,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411834 : Forces 13 101 15 [1,6,14,10,11,8,4,13,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step411835 : Forces 13 101 15 [1,6,0,10,11,8,4,13,9,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step364414 : Forces 13 101 14 [1,6,0,10,11,8,4,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step411833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411836 : Forces 13 101 15 [1,6,0,10,11,8,4,0,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step411837 : Forces 13 101 15 [1,6,14,10,11,8,4,0,9,13,2,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step411838 : Forces 13 101 15 [1,6,0,10,11,8,4,14,9,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step364415 : Forces 13 101 14 [1,6,0,10,11,8,4,0,9,13,2,3] [] Required := by
  refine splitGap ?_ step411836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281221 : Forces 13 101 13 [1,6,0,10,11,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364414⟩, True.intro⟩, step364415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192850 : Forces 13 101 12 [1,6,0,10,11,8,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281221
  decide +kernel

theorem step364416 : Forces 13 101 14 [1,6,0,10,0,8,4,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364417 : Forces 13 101 14 [1,6,13,10,0,8,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364418 : Forces 13 101 14 [1,6,0,10,13,8,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step364419 : Forces 13 101 14 [1,6,0,10,0,8,4,11,9,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281222 : Forces 13 101 13 [1,6,0,10,0,8,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step364416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364417⟩, True.intro⟩, step364418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192851 : Forces 13 101 12 [1,6,0,10,0,8,4,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281222
  decide +kernel

theorem step411839 : Forces 13 101 15 [1,6,0,10,0,8,4,0,9,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step411840 : Forces 13 101 15 [1,6,14,10,0,8,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step411841 : Forces 13 101 15 [1,6,0,10,14,8,4,0,9,11,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step411842 : Forces 13 101 15 [1,6,0,10,0,8,4,14,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1e294824318818c2)] ?_
  decide +kernel

theorem step364420 : Forces 13 101 14 [1,6,0,10,0,8,4,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step411839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411840⟩, True.intro⟩, step411841⟩, True.intro⟩, True.intro⟩, step411842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281223 : Forces 13 101 13 [1,6,0,10,0,8,4,0,9,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364420
  decide +kernel

theorem step192852 : Forces 13 101 12 [1,6,0,10,0,8,4,0,9,11,2,3] [] Required := by
  refine advance 5 7 ?_ step281223
  decide +kernel

theorem step120982 : Forces 13 101 11 [1,6,0,10,0,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192849⟩, True.intro⟩, step192850⟩, True.intro⟩, True.intro⟩, step192851⟩, True.intro⟩, step192852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192853 : Forces 13 101 12 [1,6,0,0,10,8,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step192854 : Forces 13 101 12 [1,6,11,0,10,8,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step364421 : Forces 13 101 14 [1,6,0,11,10,8,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411843 : Forces 13 101 15 [1,6,13,11,10,8,4,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411844 : Forces 13 101 15 [1,6,13,11,10,8,4,14,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step411845 : Forces 13 101 15 [1,6,13,11,10,8,4,0,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364422 : Forces 13 101 14 [1,6,13,11,10,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step411843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411844⟩, True.intro⟩, step411845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364423 : Forces 13 101 14 [1,6,0,11,10,8,4,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step364424 : Forces 13 101 14 [1,6,0,11,10,8,4,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281224 : Forces 13 101 13 [1,6,0,11,10,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364423⟩, True.intro⟩, step364424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192855 : Forces 13 101 12 [1,6,0,11,10,8,4,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281224
  decide +kernel

theorem step364425 : Forces 13 101 14 [1,6,0,0,10,8,4,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step364426 : Forces 13 101 14 [1,6,13,0,10,8,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364427 : Forces 13 101 14 [1,6,0,13,10,8,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step364428 : Forces 13 101 14 [1,6,0,0,10,8,4,11,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step281225 : Forces 13 101 13 [1,6,0,0,10,8,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step364425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364426⟩, step364427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192856 : Forces 13 101 12 [1,6,0,0,10,8,4,11,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281225
  decide +kernel

theorem step192857 : Forces 13 101 12 [1,6,0,0,10,8,4,0,9,11,2,3] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step120983 : Forces 13 101 11 [1,6,0,0,10,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192854⟩, step192855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192856⟩, True.intro⟩, step192857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192858 : Forces 13 101 12 [1,6,0,0,0,8,4,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step364429 : Forces 13 101 14 [1,6,11,0,0,8,4,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step364430 : Forces 13 101 14 [1,6,11,13,0,8,4,10,9,0,2,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step435676 : Forces 13 101 16 [1,6,11,0,13,8,4,10,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445698 : Forces 13 101 17 [1,6,11,15,13,8,4,10,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step445699 : Forces 13 101 17 [1,6,11,15,13,8,4,10,9,16,2,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step435677 : Forces 13 101 16 [1,6,11,15,13,8,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step445698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435678 : Forces 13 101 16 [1,6,11,0,13,8,4,10,9,15,2,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step411846 : Forces 13 101 15 [1,6,11,0,13,8,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step435676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364431 : Forces 13 101 14 [1,6,11,0,13,8,4,10,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step411846
  decide +kernel

theorem step364432 : Forces 13 101 14 [1,6,11,0,0,8,4,10,9,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step281226 : Forces 13 101 13 [1,6,11,0,0,8,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step364429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364430⟩, step364431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192859 : Forces 13 101 12 [1,6,11,0,0,8,4,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281226
  decide +kernel

theorem step364433 : Forces 13 101 14 [1,6,0,11,0,8,4,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364434 : Forces 13 101 14 [1,6,13,11,0,8,4,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step435679 : Forces 13 101 16 [1,6,0,11,13,8,4,10,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435680 : Forces 13 101 16 [1,6,15,11,13,8,4,10,9,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step435681 : Forces 13 101 16 [1,6,0,11,13,8,4,10,9,15,2,3] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step411847 : Forces 13 101 15 [1,6,0,11,13,8,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step435679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364435 : Forces 13 101 14 [1,6,0,11,13,8,4,10,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step411847
  decide +kernel

theorem step364436 : Forces 13 101 14 [1,6,0,11,0,8,4,10,9,13,2,3] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step281227 : Forces 13 101 13 [1,6,0,11,0,8,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step364433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364434⟩, True.intro⟩, step364435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192860 : Forces 13 101 12 [1,6,0,11,0,8,4,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281227
  decide +kernel

theorem step192861 : Forces 13 101 12 [1,6,0,0,11,8,4,10,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step192862 : Forces 13 101 12 [1,6,0,0,0,8,4,10,9,11,2,3] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step120984 : Forces 13 101 11 [1,6,0,0,0,8,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step192858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192859⟩, step192860⟩, step192861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120985 : Forces 13 101 11 [1,6,0,0,0,8,4,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65878 : Forces 13 101 10 [1,6,0,0,0,8,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120981⟩, step120982⟩, step120983⟩, True.intro⟩, True.intro⟩, step120984⟩, True.intro⟩, step120985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65879 : Forces 13 101 10 [1,6,0,0,0,8,4,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x1344841c69218c6),(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step31105 : Forces 13 101 9 [1,6,0,0,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65874⟩, step65875⟩, step65876⟩, True.intro⟩, True.intro⟩, step65877⟩, step65878⟩, step65879⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
