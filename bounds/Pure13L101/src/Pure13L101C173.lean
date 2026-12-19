import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24468 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step24469 : Forces 13 101 9 [1,2,8,6,0,7,0,0,0,0,5,4] [] Required := by
  refine priced 9999 [(251,p 0x32cb2a92731118a40c51862882942),(171,p 0x32cb2992731118a40c51862882942),(251,p 0x32caa990730f14a40a51852882942),(164,p 0x196534c839878a520528c2944),(178,p 0x6554d320e61e2948),(105,p 0x6554d120e61a2948),(171,p 0x19553448398314a),(181,p 0x19553447398314a),(101,p 0x194d3447398314a),(4,p 0x194d1447398314a),(177,p 0x174d1447398314a),(321,p 0x12948739c294a)] ?_
  decide +kernel

theorem step106101 : Forces 13 101 11 [1,2,0,6,8,7,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step106102 : Forces 13 101 11 [1,2,10,6,8,7,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step171264 : Forces 13 101 12 [1,2,0,6,8,7,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171265 : Forces 13 101 12 [1,2,11,6,8,7,10,0,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step171266 : Forces 13 101 12 [1,2,0,6,8,7,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step258953 : Forces 13 101 13 [1,2,0,6,8,7,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258954 : Forces 13 101 13 [1,2,12,6,8,7,10,0,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step351574 : Forces 13 101 14 [1,2,0,6,8,7,10,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351575 : Forces 13 101 14 [1,2,13,6,8,7,10,12,11,0,5,4] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step351576 : Forces 13 101 14 [1,2,0,6,8,7,10,12,11,13,5,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step258955 : Forces 13 101 13 [1,2,0,6,8,7,10,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step351574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258956 : Forces 13 101 13 [1,2,0,6,8,7,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step171267 : Forces 13 101 12 [1,2,0,6,8,7,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step258953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258955⟩, True.intro⟩, step258956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258957 : Forces 13 101 13 [1,2,0,6,8,7,10,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step258958 : Forces 13 101 13 [1,2,12,6,8,7,10,0,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step351577 : Forces 13 101 14 [1,2,0,6,8,7,10,12,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351578 : Forces 13 101 14 [1,2,13,6,8,7,10,12,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351579 : Forces 13 101 14 [1,2,0,6,8,7,10,12,13,11,5,4] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step258959 : Forces 13 101 13 [1,2,0,6,8,7,10,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step351577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351580 : Forces 13 101 14 [1,2,0,6,8,7,10,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step351581 : Forces 13 101 14 [1,2,13,6,8,7,10,0,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351582 : Forces 13 101 14 [1,2,0,6,8,7,10,13,12,11,5,4] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step258960 : Forces 13 101 13 [1,2,0,6,8,7,10,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step351580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171268 : Forces 13 101 12 [1,2,0,6,8,7,10,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step258957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258959⟩, step258960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106103 : Forces 13 101 11 [1,2,0,6,8,7,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171266⟩, step171267⟩, step171268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171269 : Forces 13 101 12 [1,2,0,6,8,7,0,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171270 : Forces 13 101 12 [1,2,11,6,8,7,0,10,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step171271 : Forces 13 101 12 [1,2,0,6,8,7,11,10,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step171272 : Forces 13 101 12 [1,2,0,6,8,7,0,10,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step258961 : Forces 13 101 13 [1,2,0,6,8,7,0,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258962 : Forces 13 101 13 [1,2,12,6,8,7,0,10,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step351583 : Forces 13 101 14 [1,2,0,6,8,7,12,10,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step351584 : Forces 13 101 14 [1,2,13,6,8,7,12,10,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351585 : Forces 13 101 14 [1,2,0,6,8,7,12,10,13,11,5,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step258963 : Forces 13 101 13 [1,2,0,6,8,7,12,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step351583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351586 : Forces 13 101 14 [1,2,0,6,8,7,0,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step351587 : Forces 13 101 14 [1,2,13,6,8,7,0,10,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351588 : Forces 13 101 14 [1,2,0,6,8,7,13,10,12,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step258964 : Forces 13 101 13 [1,2,0,6,8,7,0,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171273 : Forces 13 101 12 [1,2,0,6,8,7,0,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step258961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258963⟩, True.intro⟩, step258964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106104 : Forces 13 101 11 [1,2,0,6,8,7,0,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171271⟩, True.intro⟩, step171272⟩, step171273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171274 : Forces 13 101 12 [1,2,0,6,8,7,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171275 : Forces 13 101 12 [1,2,11,6,8,7,0,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step258965 : Forces 13 101 13 [1,2,0,6,8,7,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258966 : Forces 13 101 13 [1,2,12,6,8,7,11,0,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step351589 : Forces 13 101 14 [1,2,0,6,8,7,11,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351590 : Forces 13 101 14 [1,2,13,6,8,7,11,12,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step351591 : Forces 13 101 14 [1,2,0,6,8,7,11,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step258967 : Forces 13 101 13 [1,2,0,6,8,7,11,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step351589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258968 : Forces 13 101 13 [1,2,0,6,8,7,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step171276 : Forces 13 101 12 [1,2,0,6,8,7,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step258965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258967⟩, True.intro⟩, step258968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171277 : Forces 13 101 12 [1,2,0,6,8,7,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step171278 : Forces 13 101 12 [1,2,0,6,8,7,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step106105 : Forces 13 101 11 [1,2,0,6,8,7,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171276⟩, step171277⟩, True.intro⟩, step171278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106106 : Forces 13 101 11 [1,2,0,6,8,7,0,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54934 : Forces 13 101 10 [1,2,0,6,8,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106103⟩, step106104⟩, step106105⟩, step106106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24470 : Forces 13 101 9 [1,2,0,6,8,7,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54934
  decide +kernel

theorem step106107 : Forces 13 101 11 [1,2,0,6,0,7,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step106108 : Forces 13 101 11 [1,2,10,6,0,7,8,0,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step171279 : Forces 13 101 12 [1,2,0,6,10,7,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171280 : Forces 13 101 12 [1,2,11,6,10,7,8,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step258969 : Forces 13 101 13 [1,2,0,6,10,7,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258970 : Forces 13 101 13 [1,2,12,6,10,7,8,11,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258971 : Forces 13 101 13 [1,2,0,6,10,7,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258972 : Forces 13 101 13 [1,2,0,6,10,7,8,11,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171281 : Forces 13 101 12 [1,2,0,6,10,7,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step258969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258971⟩, step258972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258973 : Forces 13 101 13 [1,2,0,6,10,7,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258974 : Forces 13 101 13 [1,2,12,6,10,7,8,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258975 : Forces 13 101 13 [1,2,0,6,10,7,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258976 : Forces 13 101 13 [1,2,0,6,10,7,8,0,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171282 : Forces 13 101 12 [1,2,0,6,10,7,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step258973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258975⟩, True.intro⟩, step258976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171283 : Forces 13 101 12 [1,2,0,6,10,7,8,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106109 : Forces 13 101 11 [1,2,0,6,10,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171281⟩, step171282⟩, step171283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171284 : Forces 13 101 12 [1,2,0,6,0,7,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step171285 : Forces 13 101 12 [1,2,11,6,0,7,8,10,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step171286 : Forces 13 101 12 [1,2,0,6,11,7,8,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step258977 : Forces 13 101 13 [1,2,0,6,0,7,8,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258978 : Forces 13 101 13 [1,2,12,6,0,7,8,10,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step258979 : Forces 13 101 13 [1,2,0,6,12,7,8,10,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step258980 : Forces 13 101 13 [1,2,0,6,0,7,8,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171287 : Forces 13 101 12 [1,2,0,6,0,7,8,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step258977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258978⟩, True.intro⟩, step258979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258981 : Forces 13 101 13 [1,2,0,6,0,7,8,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step258982 : Forces 13 101 13 [1,2,12,6,0,7,8,10,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step258983 : Forces 13 101 13 [1,2,0,6,12,7,8,10,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step351592 : Forces 13 101 14 [1,2,0,6,0,7,8,10,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step351593 : Forces 13 101 14 [1,2,13,6,0,7,8,10,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351594 : Forces 13 101 14 [1,2,0,6,13,7,8,10,12,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step258984 : Forces 13 101 13 [1,2,0,6,0,7,8,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step351592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351593⟩, True.intro⟩, step351594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171288 : Forces 13 101 12 [1,2,0,6,0,7,8,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step258981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258982⟩, True.intro⟩, step258983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106110 : Forces 13 101 11 [1,2,0,6,0,7,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171285⟩, True.intro⟩, step171286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171287⟩, step171288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171289 : Forces 13 101 12 [1,2,0,6,0,7,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step171290 : Forces 13 101 12 [1,2,11,6,0,7,8,0,10,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step258985 : Forces 13 101 13 [1,2,0,6,11,7,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258986 : Forces 13 101 13 [1,2,12,6,11,7,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step351595 : Forces 13 101 14 [1,2,0,6,11,7,8,12,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351596 : Forces 13 101 14 [1,2,13,6,11,7,8,12,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step351597 : Forces 13 101 14 [1,2,0,6,11,7,8,12,10,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step258987 : Forces 13 101 13 [1,2,0,6,11,7,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step351595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258988 : Forces 13 101 13 [1,2,0,6,11,7,8,0,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step171291 : Forces 13 101 12 [1,2,0,6,11,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step258985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258987⟩, True.intro⟩, step258988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258989 : Forces 13 101 13 [1,2,0,6,0,7,8,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258990 : Forces 13 101 13 [1,2,12,6,0,7,8,11,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step258991 : Forces 13 101 13 [1,2,0,6,12,7,8,11,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step258992 : Forces 13 101 13 [1,2,0,6,0,7,8,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171292 : Forces 13 101 12 [1,2,0,6,0,7,8,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step258989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258990⟩, True.intro⟩, step258991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258993 : Forces 13 101 13 [1,2,0,6,0,7,8,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step258994 : Forces 13 101 13 [1,2,12,6,0,7,8,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step351598 : Forces 13 101 14 [1,2,0,6,12,7,8,0,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step351599 : Forces 13 101 14 [1,2,13,6,12,7,8,0,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step351600 : Forces 13 101 14 [1,2,0,6,12,7,8,13,10,11,5,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step258995 : Forces 13 101 13 [1,2,0,6,12,7,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step351598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258996 : Forces 13 101 13 [1,2,0,6,0,7,8,12,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step171293 : Forces 13 101 12 [1,2,0,6,0,7,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step258993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258994⟩, True.intro⟩, step258995⟩, True.intro⟩, True.intro⟩, step258996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106111 : Forces 13 101 11 [1,2,0,6,0,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171290⟩, True.intro⟩, step171291⟩, True.intro⟩, True.intro⟩, step171292⟩, True.intro⟩, step171293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106112 : Forces 13 101 11 [1,2,0,6,0,7,8,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54935 : Forces 13 101 10 [1,2,0,6,0,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106108⟩, True.intro⟩, step106109⟩, True.intro⟩, True.intro⟩, step106110⟩, step106111⟩, step106112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24471 : Forces 13 101 9 [1,2,0,6,0,7,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54935
  decide +kernel

theorem step106113 : Forces 13 101 11 [1,2,0,6,0,7,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106114 : Forces 13 101 11 [1,2,10,6,0,7,0,8,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step171294 : Forces 13 101 12 [1,2,0,6,10,7,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171295 : Forces 13 101 12 [1,2,11,6,10,7,0,8,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step258997 : Forces 13 101 13 [1,2,0,6,10,7,11,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258998 : Forces 13 101 13 [1,2,12,6,10,7,11,8,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step351601 : Forces 13 101 14 [1,2,0,6,10,7,11,8,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step351602 : Forces 13 101 14 [1,2,13,6,10,7,11,8,12,0,5,4] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step351603 : Forces 13 101 14 [1,2,0,6,10,7,11,8,12,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step258999 : Forces 13 101 13 [1,2,0,6,10,7,11,8,12,0,5,4] [] Required := by
  refine splitGap ?_ step351601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259000 : Forces 13 101 13 [1,2,0,6,10,7,11,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171296 : Forces 13 101 12 [1,2,0,6,10,7,11,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step258997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258999⟩, step259000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259001 : Forces 13 101 13 [1,2,0,6,10,7,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259002 : Forces 13 101 13 [1,2,12,6,10,7,0,8,11,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step259003 : Forces 13 101 13 [1,2,0,6,10,7,12,8,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259004 : Forces 13 101 13 [1,2,0,6,10,7,0,8,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171297 : Forces 13 101 12 [1,2,0,6,10,7,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259003⟩, True.intro⟩, True.intro⟩, step259004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171298 : Forces 13 101 12 [1,2,0,6,10,7,0,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106115 : Forces 13 101 11 [1,2,0,6,10,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171296⟩, True.intro⟩, step171297⟩, step171298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171299 : Forces 13 101 12 [1,2,0,6,0,7,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step171300 : Forces 13 101 12 [1,2,11,6,0,7,10,8,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step171301 : Forces 13 101 12 [1,2,0,6,11,7,10,8,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step259005 : Forces 13 101 13 [1,2,0,6,0,7,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259006 : Forces 13 101 13 [1,2,12,6,0,7,10,8,11,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step259007 : Forces 13 101 13 [1,2,0,6,12,7,10,8,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step259008 : Forces 13 101 13 [1,2,0,6,0,7,10,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step171302 : Forces 13 101 12 [1,2,0,6,0,7,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step259005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259006⟩, True.intro⟩, step259007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259009 : Forces 13 101 13 [1,2,0,6,0,7,10,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259010 : Forces 13 101 13 [1,2,12,6,0,7,10,8,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259011 : Forces 13 101 13 [1,2,0,6,12,7,10,8,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step259012 : Forces 13 101 13 [1,2,0,6,0,7,10,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171303 : Forces 13 101 12 [1,2,0,6,0,7,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step259009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259010⟩, True.intro⟩, step259011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106116 : Forces 13 101 11 [1,2,0,6,0,7,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171300⟩, True.intro⟩, step171301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171302⟩, step171303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171304 : Forces 13 101 12 [1,2,0,6,0,7,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171305 : Forces 13 101 12 [1,2,11,6,0,7,0,8,10,0,5,4] [] Required := by
  refine priced 8 [(1,p 0xc94a49320e61a3148),(1,p 0xc94a4911ce61a3148)] ?_
  decide +kernel

theorem step171306 : Forces 13 101 12 [1,2,0,6,11,7,0,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step171307 : Forces 13 101 12 [1,2,0,6,0,7,11,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259013 : Forces 13 101 13 [1,2,0,6,0,7,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259014 : Forces 13 101 13 [1,2,12,6,0,7,0,8,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259015 : Forces 13 101 13 [1,2,0,6,12,7,0,8,10,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step259016 : Forces 13 101 13 [1,2,0,6,0,7,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step171308 : Forces 13 101 12 [1,2,0,6,0,7,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step259013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259014⟩, True.intro⟩, step259015⟩, True.intro⟩, step259016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106117 : Forces 13 101 11 [1,2,0,6,0,7,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step171304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171305⟩, True.intro⟩, step171306⟩, True.intro⟩, step171307⟩, True.intro⟩, True.intro⟩, step171308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171309 : Forces 13 101 12 [1,2,0,6,0,7,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171310 : Forces 13 101 12 [1,2,11,6,0,7,0,8,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step259017 : Forces 13 101 13 [1,2,0,6,11,7,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step259018 : Forces 13 101 13 [1,2,12,6,11,7,0,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step259019 : Forces 13 101 13 [1,2,0,6,11,7,12,8,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step351604 : Forces 13 101 14 [1,2,0,6,11,7,0,8,12,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step351605 : Forces 13 101 14 [1,2,13,6,11,7,0,8,12,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step351606 : Forces 13 101 14 [1,2,0,6,11,7,13,8,12,10,5,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step259020 : Forces 13 101 13 [1,2,0,6,11,7,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step351604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171311 : Forces 13 101 12 [1,2,0,6,11,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step259017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259019⟩, True.intro⟩, step259020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171312 : Forces 13 101 12 [1,2,0,6,0,7,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171313 : Forces 13 101 12 [1,2,0,6,0,7,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106118 : Forces 13 101 11 [1,2,0,6,0,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step171309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171310⟩, True.intro⟩, step171311⟩, True.intro⟩, step171312⟩, True.intro⟩, step171313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54936 : Forces 13 101 10 [1,2,0,6,0,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106114⟩, True.intro⟩, step106115⟩, True.intro⟩, step106116⟩, True.intro⟩, step106117⟩, step106118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24472 : Forces 13 101 9 [1,2,0,6,0,7,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54936
  decide +kernel

theorem step106119 : Forces 13 101 11 [1,2,0,6,0,7,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106120 : Forces 13 101 11 [1,2,10,6,0,7,0,0,8,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step171314 : Forces 13 101 12 [1,2,0,6,10,7,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171315 : Forces 13 101 12 [1,2,11,6,10,7,0,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step259021 : Forces 13 101 13 [1,2,0,6,10,7,11,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step259022 : Forces 13 101 13 [1,2,12,6,10,7,11,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step259023 : Forces 13 101 13 [1,2,0,6,10,7,11,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step259024 : Forces 13 101 13 [1,2,0,6,10,7,11,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171316 : Forces 13 101 12 [1,2,0,6,10,7,11,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step259021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259023⟩, True.intro⟩, step259024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259025 : Forces 13 101 13 [1,2,0,6,10,7,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step259026 : Forces 13 101 13 [1,2,12,6,10,7,0,11,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step259027 : Forces 13 101 13 [1,2,0,6,10,7,12,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step259028 : Forces 13 101 13 [1,2,0,6,10,7,0,11,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171317 : Forces 13 101 12 [1,2,0,6,10,7,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259027⟩, True.intro⟩, True.intro⟩, step259028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171318 : Forces 13 101 12 [1,2,0,6,10,7,0,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step106121 : Forces 13 101 11 [1,2,0,6,10,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171316⟩, step171317⟩, True.intro⟩, step171318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171319 : Forces 13 101 12 [1,2,0,6,0,7,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step171320 : Forces 13 101 12 [1,2,11,6,0,7,10,0,8,0,5,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step171321 : Forces 13 101 12 [1,2,0,6,11,7,10,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step259029 : Forces 13 101 13 [1,2,0,6,0,7,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step259030 : Forces 13 101 13 [1,2,12,6,0,7,10,11,8,0,5,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step259031 : Forces 13 101 13 [1,2,0,6,12,7,10,11,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step259032 : Forces 13 101 13 [1,2,0,6,0,7,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171322 : Forces 13 101 12 [1,2,0,6,0,7,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step259029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259030⟩, True.intro⟩, step259031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259033 : Forces 13 101 13 [1,2,0,6,0,7,10,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step259034 : Forces 13 101 13 [1,2,12,6,0,7,10,0,8,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259035 : Forces 13 101 13 [1,2,0,6,12,7,10,0,8,11,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step259036 : Forces 13 101 13 [1,2,0,6,0,7,10,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171323 : Forces 13 101 12 [1,2,0,6,0,7,10,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step259033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259034⟩, True.intro⟩, step259035⟩, True.intro⟩, True.intro⟩, step259036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106122 : Forces 13 101 11 [1,2,0,6,0,7,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171320⟩, True.intro⟩, step171321⟩, True.intro⟩, True.intro⟩, step171322⟩, True.intro⟩, step171323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171324 : Forces 13 101 12 [1,2,0,6,0,7,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171325 : Forces 13 101 12 [1,2,11,6,0,7,0,10,8,0,5,4] [] Required := by
  refine priced 8 [(1,p 0xc94a49320e61a3148),(1,p 0xc94a4911ce61a3148)] ?_
  decide +kernel

theorem step171326 : Forces 13 101 12 [1,2,0,6,11,7,0,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step171327 : Forces 13 101 12 [1,2,0,6,0,7,11,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step259037 : Forces 13 101 13 [1,2,0,6,0,7,0,10,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259038 : Forces 13 101 13 [1,2,12,6,0,7,0,10,8,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step259039 : Forces 13 101 13 [1,2,0,6,12,7,0,10,8,11,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step259040 : Forces 13 101 13 [1,2,0,6,0,7,12,10,8,11,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step171328 : Forces 13 101 12 [1,2,0,6,0,7,0,10,8,11,5,4] [] Required := by
  refine splitGap ?_ step259037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259038⟩, True.intro⟩, step259039⟩, True.intro⟩, step259040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106123 : Forces 13 101 11 [1,2,0,6,0,7,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step171324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171325⟩, True.intro⟩, step171326⟩, True.intro⟩, step171327⟩, True.intro⟩, True.intro⟩, step171328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171329 : Forces 13 101 12 [1,2,0,6,0,7,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171330 : Forces 13 101 12 [1,2,11,6,0,7,0,0,8,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171331 : Forces 13 101 12 [1,2,0,6,11,7,0,0,8,10,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step171332 : Forces 13 101 12 [1,2,0,6,0,7,11,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step171333 : Forces 13 101 12 [1,2,0,6,0,7,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106124 : Forces 13 101 11 [1,2,0,6,0,7,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step171329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171330⟩, True.intro⟩, step171331⟩, True.intro⟩, step171332⟩, step171333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54937 : Forces 13 101 10 [1,2,0,6,0,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106120⟩, True.intro⟩, step106121⟩, True.intro⟩, step106122⟩, step106123⟩, True.intro⟩, step106124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24473 : Forces 13 101 9 [1,2,0,6,0,7,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54937
  decide +kernel

theorem step106125 : Forces 13 101 11 [1,2,0,6,0,7,0,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106126 : Forces 13 101 11 [1,2,10,6,0,7,0,0,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step106127 : Forces 13 101 11 [1,2,0,6,10,7,0,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step106128 : Forces 13 101 11 [1,2,0,6,0,7,10,0,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step171334 : Forces 13 101 12 [1,2,0,6,0,7,0,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171335 : Forces 13 101 12 [1,2,11,6,0,7,0,10,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step171336 : Forces 13 101 12 [1,2,0,6,11,7,0,10,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step259041 : Forces 13 101 13 [1,2,0,6,0,7,11,10,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step259042 : Forces 13 101 13 [1,2,12,6,0,7,11,10,0,8,5,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step259043 : Forces 13 101 13 [1,2,0,6,12,7,11,10,0,8,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step405131 : Forces 13 101 15 [1,2,0,6,0,7,11,10,12,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405132 : Forces 13 101 15 [1,2,14,6,0,7,11,10,12,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405133 : Forces 13 101 15 [1,2,0,6,14,7,11,10,12,8,5,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step351607 : Forces 13 101 14 [1,2,0,6,0,7,11,10,12,8,5,4] [] Required := by
  refine splitGap ?_ step405131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405132⟩, True.intro⟩, step405133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259044 : Forces 13 101 13 [1,2,0,6,0,7,11,10,12,8,5,4] [] Required := by
  refine advance 9 11 ?_ step351607
  decide +kernel

theorem step171337 : Forces 13 101 12 [1,2,0,6,0,7,11,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step259041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259042⟩, True.intro⟩, step259043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step259044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259045 : Forces 13 101 13 [1,2,0,6,0,7,0,10,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259046 : Forces 13 101 13 [1,2,12,6,0,7,0,10,11,8,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step259047 : Forces 13 101 13 [1,2,0,6,12,7,0,10,11,8,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step259048 : Forces 13 101 13 [1,2,0,6,0,7,12,10,11,8,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step171338 : Forces 13 101 12 [1,2,0,6,0,7,0,10,11,8,5,4] [] Required := by
  refine splitGap ?_ step259045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259046⟩, True.intro⟩, step259047⟩, True.intro⟩, step259048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106129 : Forces 13 101 11 [1,2,0,6,0,7,0,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step171334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171335⟩, True.intro⟩, step171336⟩, True.intro⟩, step171337⟩, True.intro⟩, step171338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171339 : Forces 13 101 12 [1,2,0,6,0,7,0,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step171340 : Forces 13 101 12 [1,2,11,6,0,7,0,0,10,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step171341 : Forces 13 101 12 [1,2,0,6,11,7,0,0,10,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171342 : Forces 13 101 12 [1,2,0,6,0,7,11,0,10,8,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step259049 : Forces 13 101 13 [1,2,0,6,0,7,0,11,10,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step259050 : Forces 13 101 13 [1,2,12,6,0,7,0,11,10,8,5,4] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step259051 : Forces 13 101 13 [1,2,0,6,12,7,0,11,10,8,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step259052 : Forces 13 101 13 [1,2,0,6,0,7,12,11,10,8,5,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step171343 : Forces 13 101 12 [1,2,0,6,0,7,0,11,10,8,5,4] [] Required := by
  refine splitGap ?_ step259049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step259050⟩, True.intro⟩, step259051⟩, True.intro⟩, step259052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106130 : Forces 13 101 11 [1,2,0,6,0,7,0,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step171339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171340⟩, True.intro⟩, step171341⟩, True.intro⟩, step171342⟩, step171343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54938 : Forces 13 101 10 [1,2,0,6,0,7,0,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step106125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106126⟩, True.intro⟩, step106127⟩, True.intro⟩, step106128⟩, step106129⟩, step106130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24474 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step54938
  decide +kernel

theorem step11040 : Forces 13 101 8 [1,2,0,6,0,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24469⟩, True.intro⟩, step24470⟩, True.intro⟩, step24471⟩, step24472⟩, step24473⟩, step24474⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
