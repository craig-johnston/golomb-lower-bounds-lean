import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24426 : Forces 13 101 9 [1,2,0,7,0,0,0,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step24427 : Forces 13 101 9 [1,2,8,7,0,0,0,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step24428 : Forces 13 101 9 [1,2,0,7,8,0,0,0,0,5,6,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step54858 : Forces 13 101 10 [1,2,0,7,0,8,0,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54859 : Forces 13 101 10 [1,2,9,7,0,8,0,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258683 : Forces 13 101 13 [1,2,0,7,9,8,0,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step258684 : Forces 13 101 13 [1,2,12,7,9,8,0,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351288 : Forces 13 101 14 [1,2,0,7,9,8,12,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351289 : Forces 13 101 14 [1,2,13,7,9,8,12,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404963 : Forces 13 101 15 [1,2,0,7,9,8,12,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404964 : Forces 13 101 15 [1,2,14,7,9,8,12,13,0,5,6,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step404965 : Forces 13 101 15 [1,2,0,7,9,8,12,13,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351290 : Forces 13 101 14 [1,2,0,7,9,8,12,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step404963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351291 : Forces 13 101 14 [1,2,0,7,9,8,12,0,13,5,6,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step258685 : Forces 13 101 13 [1,2,0,7,9,8,12,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351290⟩, step351291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351292 : Forces 13 101 14 [1,2,0,7,9,8,0,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351293 : Forces 13 101 14 [1,2,13,7,9,8,0,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404966 : Forces 13 101 15 [1,2,0,7,9,8,13,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404967 : Forces 13 101 15 [1,2,14,7,9,8,13,12,0,5,6,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step404968 : Forces 13 101 15 [1,2,0,7,9,8,13,12,14,5,6,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step351294 : Forces 13 101 14 [1,2,0,7,9,8,13,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step404966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351295 : Forces 13 101 14 [1,2,0,7,9,8,0,12,13,5,6,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step258686 : Forces 13 101 13 [1,2,0,7,9,8,0,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351294⟩, True.intro⟩, step351295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258687 : Forces 13 101 13 [1,2,0,7,9,8,0,0,12,5,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step171160 : Forces 13 101 12 [1,2,0,7,9,8,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258685⟩, step258686⟩, step258687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106043 : Forces 13 101 11 [1,2,0,7,9,8,0,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171160
  decide +kernel

theorem step54860 : Forces 13 101 10 [1,2,0,7,9,8,0,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106043
  decide +kernel

theorem step258688 : Forces 13 101 13 [1,2,0,7,0,8,9,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step258689 : Forces 13 101 13 [1,2,12,7,0,8,9,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351296 : Forces 13 101 14 [1,2,0,7,12,8,9,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351297 : Forces 13 101 14 [1,2,13,7,12,8,9,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404969 : Forces 13 101 15 [1,2,0,7,12,8,9,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404970 : Forces 13 101 15 [1,2,14,7,12,8,9,13,0,5,6,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step404971 : Forces 13 101 15 [1,2,0,7,12,8,9,13,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351298 : Forces 13 101 14 [1,2,0,7,12,8,9,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step404969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351299 : Forces 13 101 14 [1,2,0,7,12,8,9,0,13,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x54841c420c24418820c2)] ?_
  decide +kernel

theorem step258690 : Forces 13 101 13 [1,2,0,7,12,8,9,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351298⟩, step351299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351300 : Forces 13 101 14 [1,2,0,7,0,8,9,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351301 : Forces 13 101 14 [1,2,13,7,0,8,9,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351302 : Forces 13 101 14 [1,2,0,7,13,8,9,12,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351303 : Forces 13 101 14 [1,2,0,7,0,8,9,12,13,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258691 : Forces 13 101 13 [1,2,0,7,0,8,9,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351301⟩, True.intro⟩, step351302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258692 : Forces 13 101 13 [1,2,0,7,0,8,9,0,12,5,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step171161 : Forces 13 101 12 [1,2,0,7,0,8,9,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258689⟩, True.intro⟩, step258690⟩, True.intro⟩, True.intro⟩, step258691⟩, step258692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106044 : Forces 13 101 11 [1,2,0,7,0,8,9,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171161
  decide +kernel

theorem step54861 : Forces 13 101 10 [1,2,0,7,0,8,9,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106044
  decide +kernel

theorem step258693 : Forces 13 101 13 [1,2,0,7,0,8,0,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step258694 : Forces 13 101 13 [1,2,12,7,0,8,0,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351304 : Forces 13 101 14 [1,2,0,7,12,8,0,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351305 : Forces 13 101 14 [1,2,13,7,12,8,0,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404972 : Forces 13 101 15 [1,2,0,7,12,8,13,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404973 : Forces 13 101 15 [1,2,14,7,12,8,13,9,0,5,6,4] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step404974 : Forces 13 101 15 [1,2,0,7,12,8,13,9,14,5,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step351306 : Forces 13 101 14 [1,2,0,7,12,8,13,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step404972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351307 : Forces 13 101 14 [1,2,0,7,12,8,0,9,13,5,6,4] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step258695 : Forces 13 101 13 [1,2,0,7,12,8,0,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351306⟩, True.intro⟩, step351307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351308 : Forces 13 101 14 [1,2,0,7,0,8,12,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351309 : Forces 13 101 14 [1,2,13,7,0,8,12,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351310 : Forces 13 101 14 [1,2,0,7,13,8,12,9,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351311 : Forces 13 101 14 [1,2,0,7,0,8,12,9,13,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258696 : Forces 13 101 13 [1,2,0,7,0,8,12,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351309⟩, True.intro⟩, step351310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258697 : Forces 13 101 13 [1,2,0,7,0,8,0,9,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step171162 : Forces 13 101 12 [1,2,0,7,0,8,0,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step258693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258694⟩, True.intro⟩, step258695⟩, True.intro⟩, step258696⟩, True.intro⟩, step258697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106045 : Forces 13 101 11 [1,2,0,7,0,8,0,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171162
  decide +kernel

theorem step54862 : Forces 13 101 10 [1,2,0,7,0,8,0,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106045
  decide +kernel

theorem step54863 : Forces 13 101 10 [1,2,0,7,0,8,0,0,9,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24429 : Forces 13 101 9 [1,2,0,7,0,8,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step54858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54859⟩, True.intro⟩, step54860⟩, True.intro⟩, step54861⟩, step54862⟩, step54863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54864 : Forces 13 101 10 [1,2,0,7,0,0,8,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54865 : Forces 13 101 10 [1,2,9,7,0,0,8,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258698 : Forces 13 101 13 [1,2,0,7,9,0,8,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258699 : Forces 13 101 13 [1,2,12,7,9,0,8,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351312 : Forces 13 101 14 [1,2,0,7,9,12,8,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351313 : Forces 13 101 14 [1,2,13,7,9,12,8,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351314 : Forces 13 101 14 [1,2,0,7,9,12,8,13,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351315 : Forces 13 101 14 [1,2,0,7,9,12,8,0,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258700 : Forces 13 101 13 [1,2,0,7,9,12,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351314⟩, step351315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351316 : Forces 13 101 14 [1,2,0,7,9,0,8,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351317 : Forces 13 101 14 [1,2,13,7,9,0,8,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404975 : Forces 13 101 15 [1,2,0,7,9,13,8,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404976 : Forces 13 101 15 [1,2,14,7,9,13,8,12,0,5,6,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step404977 : Forces 13 101 15 [1,2,0,7,9,13,8,12,14,5,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step351318 : Forces 13 101 14 [1,2,0,7,9,13,8,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step404975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404978 : Forces 13 101 15 [1,2,0,7,9,0,8,12,13,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step404979 : Forces 13 101 15 [1,2,14,7,9,0,8,12,13,5,6,4] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step404980 : Forces 13 101 15 [1,2,0,7,9,14,8,12,13,5,6,4] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step351319 : Forces 13 101 14 [1,2,0,7,9,0,8,12,13,5,6,4] [] Required := by
  refine splitGap ?_ step404978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404979⟩, True.intro⟩, True.intro⟩, step404980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258701 : Forces 13 101 13 [1,2,0,7,9,0,8,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351317⟩, True.intro⟩, True.intro⟩, step351318⟩, True.intro⟩, True.intro⟩, step351319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351320 : Forces 13 101 14 [1,2,0,7,9,0,8,0,12,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step351321 : Forces 13 101 14 [1,2,13,7,9,0,8,0,12,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404981 : Forces 13 101 15 [1,2,0,7,9,13,8,0,12,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step404982 : Forces 13 101 15 [1,2,14,7,9,13,8,0,12,5,6,4] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step404983 : Forces 13 101 15 [1,2,0,7,9,13,8,14,12,5,6,4] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step351322 : Forces 13 101 14 [1,2,0,7,9,13,8,0,12,5,6,4] [] Required := by
  refine splitGap ?_ step404981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351323 : Forces 13 101 14 [1,2,0,7,9,0,8,13,12,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258702 : Forces 13 101 13 [1,2,0,7,9,0,8,0,12,5,6,4] [] Required := by
  refine splitGap ?_ step351320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351321⟩, True.intro⟩, True.intro⟩, step351322⟩, True.intro⟩, step351323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171163 : Forces 13 101 12 [1,2,0,7,9,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258699⟩, True.intro⟩, True.intro⟩, step258700⟩, True.intro⟩, step258701⟩, step258702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106046 : Forces 13 101 11 [1,2,0,7,9,0,8,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171163
  decide +kernel

theorem step54866 : Forces 13 101 10 [1,2,0,7,9,0,8,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106046
  decide +kernel

theorem step258703 : Forces 13 101 13 [1,2,0,7,0,9,8,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step258704 : Forces 13 101 13 [1,2,12,7,0,9,8,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351324 : Forces 13 101 14 [1,2,0,7,12,9,8,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351325 : Forces 13 101 14 [1,2,13,7,12,9,8,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351326 : Forces 13 101 14 [1,2,0,7,12,9,8,13,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351327 : Forces 13 101 14 [1,2,0,7,12,9,8,0,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258705 : Forces 13 101 13 [1,2,0,7,12,9,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351326⟩, step351327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351328 : Forces 13 101 14 [1,2,0,7,0,9,8,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351329 : Forces 13 101 14 [1,2,13,7,0,9,8,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351330 : Forces 13 101 14 [1,2,0,7,13,9,8,12,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351331 : Forces 13 101 14 [1,2,0,7,0,9,8,12,13,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258706 : Forces 13 101 13 [1,2,0,7,0,9,8,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351329⟩, True.intro⟩, step351330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258707 : Forces 13 101 13 [1,2,0,7,0,9,8,0,12,5,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step171164 : Forces 13 101 12 [1,2,0,7,0,9,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258704⟩, True.intro⟩, step258705⟩, True.intro⟩, True.intro⟩, step258706⟩, step258707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106047 : Forces 13 101 11 [1,2,0,7,0,9,8,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171164
  decide +kernel

theorem step54867 : Forces 13 101 10 [1,2,0,7,0,9,8,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106047
  decide +kernel

theorem step258708 : Forces 13 101 13 [1,2,0,7,0,0,8,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step258709 : Forces 13 101 13 [1,2,12,7,0,0,8,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351332 : Forces 13 101 14 [1,2,0,7,12,0,8,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351333 : Forces 13 101 14 [1,2,13,7,12,0,8,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404984 : Forces 13 101 15 [1,2,0,7,12,13,8,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404985 : Forces 13 101 15 [1,2,14,7,12,13,8,9,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404986 : Forces 13 101 15 [1,2,0,7,12,13,8,9,14,5,6,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step351334 : Forces 13 101 14 [1,2,0,7,12,13,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step404984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351335 : Forces 13 101 14 [1,2,0,7,12,0,8,9,13,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step258710 : Forces 13 101 13 [1,2,0,7,12,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351333⟩, True.intro⟩, True.intro⟩, step351334⟩, True.intro⟩, True.intro⟩, step351335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351336 : Forces 13 101 14 [1,2,0,7,0,12,8,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351337 : Forces 13 101 14 [1,2,13,7,0,12,8,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351338 : Forces 13 101 14 [1,2,0,7,13,12,8,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step351339 : Forces 13 101 14 [1,2,0,7,0,12,8,9,13,5,6,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258711 : Forces 13 101 13 [1,2,0,7,0,12,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351337⟩, True.intro⟩, step351338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258712 : Forces 13 101 13 [1,2,0,7,0,0,8,9,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step171165 : Forces 13 101 12 [1,2,0,7,0,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step258708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258709⟩, True.intro⟩, step258710⟩, step258711⟩, True.intro⟩, True.intro⟩, step258712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106048 : Forces 13 101 11 [1,2,0,7,0,0,8,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171165
  decide +kernel

theorem step54868 : Forces 13 101 10 [1,2,0,7,0,0,8,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106048
  decide +kernel

theorem step54869 : Forces 13 101 10 [1,2,0,7,0,0,8,0,9,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24430 : Forces 13 101 9 [1,2,0,7,0,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step54864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54865⟩, True.intro⟩, step54866⟩, step54867⟩, True.intro⟩, step54868⟩, step54869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54870 : Forces 13 101 10 [1,2,0,7,0,0,0,8,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step54871 : Forces 13 101 10 [1,2,9,7,0,0,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258713 : Forces 13 101 13 [1,2,0,7,9,0,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step258714 : Forces 13 101 13 [1,2,12,7,9,0,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351340 : Forces 13 101 14 [1,2,0,7,9,12,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351341 : Forces 13 101 14 [1,2,13,7,9,12,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351342 : Forces 13 101 14 [1,2,0,7,9,12,13,8,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351343 : Forces 13 101 14 [1,2,0,7,9,12,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258715 : Forces 13 101 13 [1,2,0,7,9,12,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351342⟩, True.intro⟩, step351343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351344 : Forces 13 101 14 [1,2,0,7,9,0,12,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351345 : Forces 13 101 14 [1,2,13,7,9,0,12,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404987 : Forces 13 101 15 [1,2,0,7,9,13,12,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404988 : Forces 13 101 15 [1,2,14,7,9,13,12,8,0,5,6,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step404989 : Forces 13 101 15 [1,2,0,7,9,13,12,8,14,5,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step351346 : Forces 13 101 14 [1,2,0,7,9,13,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step404987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351347 : Forces 13 101 14 [1,2,0,7,9,0,12,8,13,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258716 : Forces 13 101 13 [1,2,0,7,9,0,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351345⟩, True.intro⟩, True.intro⟩, step351346⟩, True.intro⟩, True.intro⟩, step351347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258717 : Forces 13 101 13 [1,2,0,7,9,0,0,8,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step171166 : Forces 13 101 12 [1,2,0,7,9,0,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258714⟩, True.intro⟩, True.intro⟩, step258715⟩, step258716⟩, True.intro⟩, step258717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106049 : Forces 13 101 11 [1,2,0,7,9,0,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171166
  decide +kernel

theorem step54872 : Forces 13 101 10 [1,2,0,7,9,0,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106049
  decide +kernel

theorem step258718 : Forces 13 101 13 [1,2,0,7,0,9,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step258719 : Forces 13 101 13 [1,2,12,7,0,9,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351348 : Forces 13 101 14 [1,2,0,7,12,9,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351349 : Forces 13 101 14 [1,2,13,7,12,9,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351350 : Forces 13 101 14 [1,2,0,7,12,9,13,8,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step351351 : Forces 13 101 14 [1,2,0,7,12,9,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258720 : Forces 13 101 13 [1,2,0,7,12,9,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351350⟩, True.intro⟩, step351351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351352 : Forces 13 101 14 [1,2,0,7,0,9,12,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351353 : Forces 13 101 14 [1,2,13,7,0,9,12,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351354 : Forces 13 101 14 [1,2,0,7,13,9,12,8,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351355 : Forces 13 101 14 [1,2,0,7,0,9,12,8,13,5,6,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step258721 : Forces 13 101 13 [1,2,0,7,0,9,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351353⟩, True.intro⟩, step351354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258722 : Forces 13 101 13 [1,2,0,7,0,9,0,8,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step171167 : Forces 13 101 12 [1,2,0,7,0,9,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258719⟩, True.intro⟩, step258720⟩, True.intro⟩, step258721⟩, True.intro⟩, step258722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106050 : Forces 13 101 11 [1,2,0,7,0,9,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171167
  decide +kernel

theorem step54873 : Forces 13 101 10 [1,2,0,7,0,9,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106050
  decide +kernel

theorem step258723 : Forces 13 101 13 [1,2,0,7,0,0,9,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step258724 : Forces 13 101 13 [1,2,12,7,0,0,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351356 : Forces 13 101 14 [1,2,0,7,12,0,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351357 : Forces 13 101 14 [1,2,13,7,12,0,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404990 : Forces 13 101 15 [1,2,0,7,12,13,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404991 : Forces 13 101 15 [1,2,14,7,12,13,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404992 : Forces 13 101 15 [1,2,0,7,12,13,9,8,14,5,6,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step351358 : Forces 13 101 14 [1,2,0,7,12,13,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step404990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351359 : Forces 13 101 14 [1,2,0,7,12,0,9,8,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258725 : Forces 13 101 13 [1,2,0,7,12,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351357⟩, True.intro⟩, True.intro⟩, step351358⟩, True.intro⟩, True.intro⟩, step351359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351360 : Forces 13 101 14 [1,2,0,7,0,12,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351361 : Forces 13 101 14 [1,2,13,7,0,12,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404993 : Forces 13 101 15 [1,2,0,7,13,12,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404994 : Forces 13 101 15 [1,2,14,7,13,12,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404995 : Forces 13 101 15 [1,2,0,7,13,12,9,8,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step351362 : Forces 13 101 14 [1,2,0,7,13,12,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step404993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351363 : Forces 13 101 14 [1,2,0,7,0,12,9,8,13,5,6,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step258726 : Forces 13 101 13 [1,2,0,7,0,12,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351361⟩, True.intro⟩, step351362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258727 : Forces 13 101 13 [1,2,0,7,0,0,9,8,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step171168 : Forces 13 101 12 [1,2,0,7,0,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258724⟩, True.intro⟩, step258725⟩, step258726⟩, True.intro⟩, True.intro⟩, step258727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106051 : Forces 13 101 11 [1,2,0,7,0,0,9,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171168
  decide +kernel

theorem step54874 : Forces 13 101 10 [1,2,0,7,0,0,9,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106051
  decide +kernel

theorem step54875 : Forces 13 101 10 [1,2,0,7,0,0,0,8,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24431 : Forces 13 101 9 [1,2,0,7,0,0,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step54870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54871⟩, True.intro⟩, step54872⟩, step54873⟩, step54874⟩, True.intro⟩, step54875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24432 : Forces 13 101 9 [1,2,0,7,0,0,0,0,8,5,6,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step11031 : Forces 13 101 8 [1,2,0,7,0,0,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step24426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24427⟩, True.intro⟩, step24428⟩, step24429⟩, step24430⟩, step24431⟩, step24432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24433 : Forces 13 101 9 [1,2,0,0,7,0,0,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24434 : Forces 13 101 9 [1,2,8,0,7,0,0,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step24435 : Forces 13 101 9 [1,2,0,8,7,0,0,0,0,5,6,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step24436 : Forces 13 101 9 [1,2,0,0,7,8,0,0,0,5,6,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step54876 : Forces 13 101 10 [1,2,0,0,7,0,8,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54877 : Forces 13 101 10 [1,2,9,0,7,0,8,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258728 : Forces 13 101 13 [1,2,0,9,7,0,8,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258729 : Forces 13 101 13 [1,2,12,9,7,0,8,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351364 : Forces 13 101 14 [1,2,0,9,7,12,8,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351365 : Forces 13 101 14 [1,2,13,9,7,12,8,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404996 : Forces 13 101 15 [1,2,0,9,7,12,8,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404997 : Forces 13 101 15 [1,2,14,9,7,12,8,13,0,5,6,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step404998 : Forces 13 101 15 [1,2,0,9,7,12,8,13,14,5,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step351366 : Forces 13 101 14 [1,2,0,9,7,12,8,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step404996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351367 : Forces 13 101 14 [1,2,0,9,7,12,8,0,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258730 : Forces 13 101 13 [1,2,0,9,7,12,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351366⟩, step351367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351368 : Forces 13 101 14 [1,2,0,9,7,0,8,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351369 : Forces 13 101 14 [1,2,13,9,7,0,8,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351370 : Forces 13 101 14 [1,2,0,9,7,13,8,12,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step404999 : Forces 13 101 15 [1,2,0,9,7,0,8,12,13,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405000 : Forces 13 101 15 [1,2,14,9,7,0,8,12,13,5,6,4] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step405001 : Forces 13 101 15 [1,2,0,9,7,14,8,12,13,5,6,4] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step351371 : Forces 13 101 14 [1,2,0,9,7,0,8,12,13,5,6,4] [] Required := by
  refine splitGap ?_ step404999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405000⟩, True.intro⟩, True.intro⟩, step405001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258731 : Forces 13 101 13 [1,2,0,9,7,0,8,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351369⟩, True.intro⟩, True.intro⟩, step351370⟩, True.intro⟩, True.intro⟩, step351371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351372 : Forces 13 101 14 [1,2,0,9,7,0,8,0,12,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step351373 : Forces 13 101 14 [1,2,13,9,7,0,8,0,12,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405002 : Forces 13 101 15 [1,2,0,9,7,13,8,0,12,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405003 : Forces 13 101 15 [1,2,14,9,7,13,8,0,12,5,6,4] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step405004 : Forces 13 101 15 [1,2,0,9,7,13,8,14,12,5,6,4] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step351374 : Forces 13 101 14 [1,2,0,9,7,13,8,0,12,5,6,4] [] Required := by
  refine splitGap ?_ step405002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405005 : Forces 13 101 15 [1,2,0,9,7,0,8,13,12,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405006 : Forces 13 101 15 [1,2,14,9,7,0,8,13,12,5,6,4] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step405007 : Forces 13 101 15 [1,2,0,9,7,14,8,13,12,5,6,4] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step351375 : Forces 13 101 14 [1,2,0,9,7,0,8,13,12,5,6,4] [] Required := by
  refine splitGap ?_ step405005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405006⟩, True.intro⟩, True.intro⟩, step405007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258732 : Forces 13 101 13 [1,2,0,9,7,0,8,0,12,5,6,4] [] Required := by
  refine splitGap ?_ step351372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351373⟩, True.intro⟩, True.intro⟩, step351374⟩, True.intro⟩, step351375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171169 : Forces 13 101 12 [1,2,0,9,7,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258729⟩, True.intro⟩, True.intro⟩, step258730⟩, True.intro⟩, step258731⟩, step258732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106052 : Forces 13 101 11 [1,2,0,9,7,0,8,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171169
  decide +kernel

theorem step54878 : Forces 13 101 10 [1,2,0,9,7,0,8,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106052
  decide +kernel

theorem step54879 : Forces 13 101 10 [1,2,0,0,7,9,8,0,0,5,6,4] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step258733 : Forces 13 101 13 [1,2,0,0,7,0,8,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step258734 : Forces 13 101 13 [1,2,12,0,7,0,8,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351376 : Forces 13 101 14 [1,2,0,12,7,0,8,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351377 : Forces 13 101 14 [1,2,13,12,7,0,8,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405008 : Forces 13 101 15 [1,2,0,12,7,13,8,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405009 : Forces 13 101 15 [1,2,14,12,7,13,8,9,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405010 : Forces 13 101 15 [1,2,0,12,7,13,8,9,14,5,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step351378 : Forces 13 101 14 [1,2,0,12,7,13,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step405008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351379 : Forces 13 101 14 [1,2,0,12,7,0,8,9,13,5,6,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258735 : Forces 13 101 13 [1,2,0,12,7,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351377⟩, True.intro⟩, True.intro⟩, step351378⟩, True.intro⟩, True.intro⟩, step351379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351380 : Forces 13 101 14 [1,2,0,0,7,12,8,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351381 : Forces 13 101 14 [1,2,13,0,7,12,8,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351382 : Forces 13 101 14 [1,2,0,13,7,12,8,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step351383 : Forces 13 101 14 [1,2,0,0,7,12,8,9,13,5,6,4] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step258736 : Forces 13 101 13 [1,2,0,0,7,12,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351381⟩, step351382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258737 : Forces 13 101 13 [1,2,0,0,7,0,8,9,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step171170 : Forces 13 101 12 [1,2,0,0,7,0,8,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step258733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258734⟩, step258735⟩, True.intro⟩, step258736⟩, True.intro⟩, True.intro⟩, step258737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106053 : Forces 13 101 11 [1,2,0,0,7,0,8,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171170
  decide +kernel

theorem step54880 : Forces 13 101 10 [1,2,0,0,7,0,8,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106053
  decide +kernel

theorem step54881 : Forces 13 101 10 [1,2,0,0,7,0,8,0,9,5,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step24437 : Forces 13 101 9 [1,2,0,0,7,0,8,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step54876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54877⟩, step54878⟩, True.intro⟩, step54879⟩, True.intro⟩, step54880⟩, step54881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54882 : Forces 13 101 10 [1,2,0,0,7,0,0,8,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step54883 : Forces 13 101 10 [1,2,9,0,7,0,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258738 : Forces 13 101 13 [1,2,0,9,7,0,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step258739 : Forces 13 101 13 [1,2,12,9,7,0,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351384 : Forces 13 101 14 [1,2,0,9,7,12,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351385 : Forces 13 101 14 [1,2,13,9,7,12,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405011 : Forces 13 101 15 [1,2,0,9,7,12,13,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405012 : Forces 13 101 15 [1,2,14,9,7,12,13,8,0,5,6,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step405013 : Forces 13 101 15 [1,2,0,9,7,12,13,8,14,5,6,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step351386 : Forces 13 101 14 [1,2,0,9,7,12,13,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step405011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351387 : Forces 13 101 14 [1,2,0,9,7,12,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258740 : Forces 13 101 13 [1,2,0,9,7,12,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351386⟩, True.intro⟩, step351387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351388 : Forces 13 101 14 [1,2,0,9,7,0,12,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351389 : Forces 13 101 14 [1,2,13,9,7,0,12,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351390 : Forces 13 101 14 [1,2,0,9,7,13,12,8,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step351391 : Forces 13 101 14 [1,2,0,9,7,0,12,8,13,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258741 : Forces 13 101 13 [1,2,0,9,7,0,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351389⟩, True.intro⟩, True.intro⟩, step351390⟩, True.intro⟩, True.intro⟩, step351391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258742 : Forces 13 101 13 [1,2,0,9,7,0,0,8,12,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step171171 : Forces 13 101 12 [1,2,0,9,7,0,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258739⟩, True.intro⟩, True.intro⟩, step258740⟩, step258741⟩, True.intro⟩, step258742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106054 : Forces 13 101 11 [1,2,0,9,7,0,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171171
  decide +kernel

theorem step54884 : Forces 13 101 10 [1,2,0,9,7,0,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106054
  decide +kernel

theorem step258743 : Forces 13 101 13 [1,2,0,0,7,9,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step258744 : Forces 13 101 13 [1,2,12,0,7,9,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351392 : Forces 13 101 14 [1,2,0,12,7,9,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351393 : Forces 13 101 14 [1,2,13,12,7,9,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405014 : Forces 13 101 15 [1,2,0,12,7,9,13,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405015 : Forces 13 101 15 [1,2,14,12,7,9,13,8,0,5,6,4] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step405016 : Forces 13 101 15 [1,2,0,12,7,9,13,8,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351394 : Forces 13 101 14 [1,2,0,12,7,9,13,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step405014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351395 : Forces 13 101 14 [1,2,0,12,7,9,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258745 : Forces 13 101 13 [1,2,0,12,7,9,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351394⟩, True.intro⟩, step351395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351396 : Forces 13 101 14 [1,2,0,0,7,9,12,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351397 : Forces 13 101 14 [1,2,13,0,7,9,12,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351398 : Forces 13 101 14 [1,2,0,13,7,9,12,8,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351399 : Forces 13 101 14 [1,2,0,0,7,9,12,8,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step258746 : Forces 13 101 13 [1,2,0,0,7,9,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351397⟩, step351398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258747 : Forces 13 101 13 [1,2,0,0,7,9,0,8,12,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step171172 : Forces 13 101 12 [1,2,0,0,7,9,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258744⟩, step258745⟩, True.intro⟩, True.intro⟩, step258746⟩, True.intro⟩, step258747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106055 : Forces 13 101 11 [1,2,0,0,7,9,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171172
  decide +kernel

theorem step54885 : Forces 13 101 10 [1,2,0,0,7,9,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106055
  decide +kernel

theorem step258748 : Forces 13 101 13 [1,2,0,0,7,0,9,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step258749 : Forces 13 101 13 [1,2,12,0,7,0,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351400 : Forces 13 101 14 [1,2,0,12,7,0,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351401 : Forces 13 101 14 [1,2,13,12,7,0,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405017 : Forces 13 101 15 [1,2,0,12,7,13,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405018 : Forces 13 101 15 [1,2,14,12,7,13,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405019 : Forces 13 101 15 [1,2,0,12,7,13,9,8,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351402 : Forces 13 101 14 [1,2,0,12,7,13,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step405017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351403 : Forces 13 101 14 [1,2,0,12,7,0,9,8,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258750 : Forces 13 101 13 [1,2,0,12,7,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351401⟩, True.intro⟩, True.intro⟩, step351402⟩, True.intro⟩, True.intro⟩, step351403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351404 : Forces 13 101 14 [1,2,0,0,7,12,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351405 : Forces 13 101 14 [1,2,13,0,7,12,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405020 : Forces 13 101 15 [1,2,0,13,7,12,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405021 : Forces 13 101 15 [1,2,14,13,7,12,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405022 : Forces 13 101 15 [1,2,0,13,7,12,9,8,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step351406 : Forces 13 101 14 [1,2,0,13,7,12,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step405020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351407 : Forces 13 101 14 [1,2,0,0,7,12,9,8,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step258751 : Forces 13 101 13 [1,2,0,0,7,12,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351405⟩, step351406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258752 : Forces 13 101 13 [1,2,0,0,7,0,9,8,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step171173 : Forces 13 101 12 [1,2,0,0,7,0,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258749⟩, step258750⟩, True.intro⟩, step258751⟩, True.intro⟩, True.intro⟩, step258752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106056 : Forces 13 101 11 [1,2,0,0,7,0,9,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171173
  decide +kernel

theorem step54886 : Forces 13 101 10 [1,2,0,0,7,0,9,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106056
  decide +kernel

theorem step54887 : Forces 13 101 10 [1,2,0,0,7,0,0,8,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24438 : Forces 13 101 9 [1,2,0,0,7,0,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step54882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54883⟩, step54884⟩, True.intro⟩, step54885⟩, step54886⟩, True.intro⟩, step54887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24439 : Forces 13 101 9 [1,2,0,0,7,0,0,0,8,5,6,4] [] Required := by
  refine priced 10000 [(1333,p 0xaa678e628d24418820c2),(667,p 0xaa678e628d1c318818c2)] ?_
  decide +kernel

theorem step11032 : Forces 13 101 8 [1,2,0,0,7,0,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step24433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24434⟩, step24435⟩, True.intro⟩, step24436⟩, step24437⟩, step24438⟩, step24439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
