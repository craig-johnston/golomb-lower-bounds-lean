import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72621 : Forces 13 101 10 [1,3,0,0,0,0,6,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step72622 : Forces 13 101 10 [1,3,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step131992 : Forces 13 101 11 [1,3,0,9,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131993 : Forces 13 101 11 [1,3,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step207898 : Forces 13 101 12 [1,3,0,9,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step207899 : Forces 13 101 12 [1,3,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299925 : Forces 13 101 13 [1,3,0,9,10,11,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299926 : Forces 13 101 13 [1,3,12,9,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417065 : Forces 13 101 15 [1,3,0,9,10,11,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417066 : Forces 13 101 15 [1,3,14,9,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step417067 : Forces 13 101 15 [1,3,0,9,10,11,6,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375366 : Forces 13 101 14 [1,3,0,9,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step417065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299927 : Forces 13 101 13 [1,3,0,9,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375366
  decide +kernel

theorem step299928 : Forces 13 101 13 [1,3,0,9,10,11,6,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step207900 : Forces 13 101 12 [1,3,0,9,10,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step299925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299927⟩, step299928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299929 : Forces 13 101 13 [1,3,0,9,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299930 : Forces 13 101 13 [1,3,12,9,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417068 : Forces 13 101 15 [1,3,0,9,10,12,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417069 : Forces 13 101 15 [1,3,14,9,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417070 : Forces 13 101 15 [1,3,0,9,10,12,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375367 : Forces 13 101 14 [1,3,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step417068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299931 : Forces 13 101 13 [1,3,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375367
  decide +kernel

theorem step417071 : Forces 13 101 15 [1,3,0,9,10,0,6,11,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417072 : Forces 13 101 15 [1,3,14,9,10,0,6,11,12,8,5,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step417073 : Forces 13 101 15 [1,3,0,9,10,14,6,11,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step375368 : Forces 13 101 14 [1,3,0,9,10,0,6,11,12,8,5,2] [] Required := by
  refine splitGap ?_ step417071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417072⟩, True.intro⟩, True.intro⟩, step417073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299932 : Forces 13 101 13 [1,3,0,9,10,0,6,11,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375368
  decide +kernel

theorem step207901 : Forces 13 101 12 [1,3,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step299929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299930⟩, True.intro⟩, True.intro⟩, step299931⟩, True.intro⟩, True.intro⟩, step299932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207902 : Forces 13 101 12 [1,3,0,9,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step131994 : Forces 13 101 11 [1,3,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step207898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207899⟩, True.intro⟩, True.intro⟩, step207900⟩, True.intro⟩, step207901⟩, step207902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207903 : Forces 13 101 12 [1,3,0,9,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step207904 : Forces 13 101 12 [1,3,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299933 : Forces 13 101 13 [1,3,0,9,11,10,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299934 : Forces 13 101 13 [1,3,12,9,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417074 : Forces 13 101 15 [1,3,0,9,11,10,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417075 : Forces 13 101 15 [1,3,14,9,11,10,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step417076 : Forces 13 101 15 [1,3,0,9,11,10,6,12,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step375369 : Forces 13 101 14 [1,3,0,9,11,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step417074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299935 : Forces 13 101 13 [1,3,0,9,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375369
  decide +kernel

theorem step299936 : Forces 13 101 13 [1,3,0,9,11,10,6,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step207905 : Forces 13 101 12 [1,3,0,9,11,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step299933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299935⟩, step299936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299937 : Forces 13 101 13 [1,3,0,9,0,10,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299938 : Forces 13 101 13 [1,3,12,9,0,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417077 : Forces 13 101 15 [1,3,0,9,12,10,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417078 : Forces 13 101 15 [1,3,14,9,12,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417079 : Forces 13 101 15 [1,3,0,9,12,10,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step375370 : Forces 13 101 14 [1,3,0,9,12,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step417077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299939 : Forces 13 101 13 [1,3,0,9,12,10,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375370
  decide +kernel

theorem step299940 : Forces 13 101 13 [1,3,0,9,0,10,6,11,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step207906 : Forces 13 101 12 [1,3,0,9,0,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step299937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299938⟩, True.intro⟩, step299939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299941 : Forces 13 101 13 [1,3,0,9,0,10,6,0,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299942 : Forces 13 101 13 [1,3,12,9,0,10,6,0,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417080 : Forces 13 101 15 [1,3,0,9,12,10,6,0,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step417081 : Forces 13 101 15 [1,3,14,9,12,10,6,0,11,8,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step417082 : Forces 13 101 15 [1,3,0,9,12,10,6,14,11,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step375371 : Forces 13 101 14 [1,3,0,9,12,10,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step417080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299943 : Forces 13 101 13 [1,3,0,9,12,10,6,0,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375371
  decide +kernel

theorem step417083 : Forces 13 101 15 [1,3,0,9,0,10,6,12,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417084 : Forces 13 101 15 [1,3,14,9,0,10,6,12,11,8,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step417085 : Forces 13 101 15 [1,3,0,9,14,10,6,12,11,8,5,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step375372 : Forces 13 101 14 [1,3,0,9,0,10,6,12,11,8,5,2] [] Required := by
  refine splitGap ?_ step417083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417084⟩, True.intro⟩, step417085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299944 : Forces 13 101 13 [1,3,0,9,0,10,6,12,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375372
  decide +kernel

theorem step207907 : Forces 13 101 12 [1,3,0,9,0,10,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step299941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299942⟩, True.intro⟩, step299943⟩, True.intro⟩, True.intro⟩, step299944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131995 : Forces 13 101 11 [1,3,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step207903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207904⟩, True.intro⟩, step207905⟩, True.intro⟩, True.intro⟩, step207906⟩, step207907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207908 : Forces 13 101 12 [1,3,0,9,0,0,6,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step207909 : Forces 13 101 12 [1,3,11,9,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299945 : Forces 13 101 13 [1,3,0,9,11,0,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299946 : Forces 13 101 13 [1,3,12,9,11,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417086 : Forces 13 101 15 [1,3,0,9,11,12,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417087 : Forces 13 101 15 [1,3,14,9,11,12,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step417088 : Forces 13 101 15 [1,3,0,9,11,12,6,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step375373 : Forces 13 101 14 [1,3,0,9,11,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step417086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299947 : Forces 13 101 13 [1,3,0,9,11,12,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375373
  decide +kernel

theorem step299948 : Forces 13 101 13 [1,3,0,9,11,0,6,10,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step207910 : Forces 13 101 12 [1,3,0,9,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step299945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299946⟩, True.intro⟩, True.intro⟩, step299947⟩, True.intro⟩, True.intro⟩, step299948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299949 : Forces 13 101 13 [1,3,0,9,0,11,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step299950 : Forces 13 101 13 [1,3,12,9,0,11,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417089 : Forces 13 101 15 [1,3,0,9,12,11,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417090 : Forces 13 101 15 [1,3,14,9,12,11,6,10,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step417091 : Forces 13 101 15 [1,3,0,9,12,11,6,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step375374 : Forces 13 101 14 [1,3,0,9,12,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step417089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299951 : Forces 13 101 13 [1,3,0,9,12,11,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375374
  decide +kernel

theorem step299952 : Forces 13 101 13 [1,3,0,9,0,11,6,10,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step207911 : Forces 13 101 12 [1,3,0,9,0,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step299949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299950⟩, True.intro⟩, step299951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299953 : Forces 13 101 13 [1,3,0,9,0,0,6,10,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step299954 : Forces 13 101 13 [1,3,12,9,0,0,6,10,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299955 : Forces 13 101 13 [1,3,0,9,12,0,6,10,11,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step417092 : Forces 13 101 15 [1,3,0,9,0,12,6,10,11,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417093 : Forces 13 101 15 [1,3,14,9,0,12,6,10,11,8,5,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step417094 : Forces 13 101 15 [1,3,0,9,14,12,6,10,11,8,5,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step375375 : Forces 13 101 14 [1,3,0,9,0,12,6,10,11,8,5,2] [] Required := by
  refine splitGap ?_ step417092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417093⟩, True.intro⟩, step417094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299956 : Forces 13 101 13 [1,3,0,9,0,12,6,10,11,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375375
  decide +kernel

theorem step207912 : Forces 13 101 12 [1,3,0,9,0,0,6,10,11,8,5,2] [] Required := by
  refine splitGap ?_ step299953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299954⟩, True.intro⟩, step299955⟩, step299956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131996 : Forces 13 101 11 [1,3,0,9,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step207908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207909⟩, True.intro⟩, step207910⟩, step207911⟩, True.intro⟩, True.intro⟩, step207912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207913 : Forces 13 101 12 [1,3,0,9,0,0,6,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207914 : Forces 13 101 12 [1,3,11,9,0,0,6,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299957 : Forces 13 101 13 [1,3,0,9,11,0,6,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299958 : Forces 13 101 13 [1,3,12,9,11,0,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299959 : Forces 13 101 13 [1,3,0,9,11,12,6,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step299960 : Forces 13 101 13 [1,3,0,9,11,0,6,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step207915 : Forces 13 101 12 [1,3,0,9,11,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step299957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299958⟩, True.intro⟩, True.intro⟩, step299959⟩, True.intro⟩, step299960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299961 : Forces 13 101 13 [1,3,0,9,0,11,6,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step299962 : Forces 13 101 13 [1,3,12,9,0,11,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299963 : Forces 13 101 13 [1,3,0,9,12,11,6,0,10,8,5,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step299964 : Forces 13 101 13 [1,3,0,9,0,11,6,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step207916 : Forces 13 101 12 [1,3,0,9,0,11,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step299961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299962⟩, True.intro⟩, step299963⟩, True.intro⟩, True.intro⟩, step299964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299965 : Forces 13 101 13 [1,3,0,9,0,0,6,11,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step299966 : Forces 13 101 13 [1,3,12,9,0,0,6,11,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299967 : Forces 13 101 13 [1,3,0,9,12,0,6,11,10,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299968 : Forces 13 101 13 [1,3,0,9,0,12,6,11,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step207917 : Forces 13 101 12 [1,3,0,9,0,0,6,11,10,8,5,2] [] Required := by
  refine splitGap ?_ step299965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299966⟩, True.intro⟩, step299967⟩, step299968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131997 : Forces 13 101 11 [1,3,0,9,0,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step207913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207914⟩, True.intro⟩, step207915⟩, step207916⟩, True.intro⟩, step207917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72623 : Forces 13 101 10 [1,3,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step131992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131993⟩, True.intro⟩, step131994⟩, step131995⟩, True.intro⟩, step131996⟩, step131997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131998 : Forces 13 101 11 [1,3,0,0,9,0,6,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131999 : Forces 13 101 11 [1,3,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step207918 : Forces 13 101 12 [1,3,0,10,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step207919 : Forces 13 101 12 [1,3,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299969 : Forces 13 101 13 [1,3,0,10,9,11,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299970 : Forces 13 101 13 [1,3,12,10,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417095 : Forces 13 101 15 [1,3,0,10,9,11,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417096 : Forces 13 101 15 [1,3,14,10,9,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step417097 : Forces 13 101 15 [1,3,0,10,9,11,6,12,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375376 : Forces 13 101 14 [1,3,0,10,9,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step417095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299971 : Forces 13 101 13 [1,3,0,10,9,11,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375376
  decide +kernel

theorem step299972 : Forces 13 101 13 [1,3,0,10,9,11,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step207920 : Forces 13 101 12 [1,3,0,10,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step299969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299971⟩, step299972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299973 : Forces 13 101 13 [1,3,0,10,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299974 : Forces 13 101 13 [1,3,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417098 : Forces 13 101 15 [1,3,0,10,9,12,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417099 : Forces 13 101 15 [1,3,14,10,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417100 : Forces 13 101 15 [1,3,0,10,9,12,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375377 : Forces 13 101 14 [1,3,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step417098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299975 : Forces 13 101 13 [1,3,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375377
  decide +kernel

theorem step417101 : Forces 13 101 15 [1,3,0,10,9,0,6,11,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417102 : Forces 13 101 15 [1,3,14,10,9,0,6,11,12,8,5,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step417103 : Forces 13 101 15 [1,3,0,10,9,14,6,11,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step375378 : Forces 13 101 14 [1,3,0,10,9,0,6,11,12,8,5,2] [] Required := by
  refine splitGap ?_ step417101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417102⟩, True.intro⟩, True.intro⟩, step417103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299976 : Forces 13 101 13 [1,3,0,10,9,0,6,11,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375378
  decide +kernel

theorem step207921 : Forces 13 101 12 [1,3,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step299973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299974⟩, True.intro⟩, True.intro⟩, step299975⟩, True.intro⟩, True.intro⟩, step299976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207922 : Forces 13 101 12 [1,3,0,10,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step132000 : Forces 13 101 11 [1,3,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step207918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207919⟩, True.intro⟩, True.intro⟩, step207920⟩, True.intro⟩, step207921⟩, step207922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207923 : Forces 13 101 12 [1,3,0,0,9,10,6,0,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step207924 : Forces 13 101 12 [1,3,11,0,9,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299977 : Forces 13 101 13 [1,3,0,11,9,10,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step299978 : Forces 13 101 13 [1,3,12,11,9,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417104 : Forces 13 101 15 [1,3,0,11,9,10,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417105 : Forces 13 101 15 [1,3,14,11,9,10,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step449759 : Forces 13 101 18 [1,3,0,11,9,10,6,12,14,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449760 : Forces 13 101 18 [1,3,17,11,9,10,6,12,14,8,5,2] [] Required := by
  refine collision 0 5 7 12 41 ?_
  decide +kernel

theorem step446262 : Forces 13 101 17 [1,3,0,11,9,10,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step449759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437770 : Forces 13 101 16 [1,3,0,11,9,10,6,12,14,8,5,2] [] Required := by
  refine advance 5 7 ?_ step446262
  decide +kernel

theorem step417106 : Forces 13 101 15 [1,3,0,11,9,10,6,12,14,8,5,2] [] Required := by
  refine advance 9 12 ?_ step437770
  decide +kernel

theorem step375379 : Forces 13 101 14 [1,3,0,11,9,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step417104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299979 : Forces 13 101 13 [1,3,0,11,9,10,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375379
  decide +kernel

theorem step299980 : Forces 13 101 13 [1,3,0,11,9,10,6,0,12,8,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step207925 : Forces 13 101 12 [1,3,0,11,9,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step299977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299979⟩, step299980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299981 : Forces 13 101 13 [1,3,0,0,9,10,6,11,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step299982 : Forces 13 101 13 [1,3,12,0,9,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417107 : Forces 13 101 15 [1,3,0,12,9,10,6,11,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417108 : Forces 13 101 15 [1,3,14,12,9,10,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417109 : Forces 13 101 15 [1,3,0,12,9,10,6,11,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step375380 : Forces 13 101 14 [1,3,0,12,9,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step417107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299983 : Forces 13 101 13 [1,3,0,12,9,10,6,11,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375380
  decide +kernel

theorem step299984 : Forces 13 101 13 [1,3,0,0,9,10,6,11,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step207926 : Forces 13 101 12 [1,3,0,0,9,10,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step299981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299982⟩, step299983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207927 : Forces 13 101 12 [1,3,0,0,9,10,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step132001 : Forces 13 101 11 [1,3,0,0,9,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step207923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207924⟩, step207925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207926⟩, step207927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207928 : Forces 13 101 12 [1,3,0,0,9,0,6,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step207929 : Forces 13 101 12 [1,3,11,0,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299985 : Forces 13 101 13 [1,3,0,11,9,0,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step299986 : Forces 13 101 13 [1,3,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417110 : Forces 13 101 15 [1,3,0,11,9,12,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417111 : Forces 13 101 15 [1,3,14,11,9,12,6,10,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step417112 : Forces 13 101 15 [1,3,0,11,9,12,6,10,14,8,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step375381 : Forces 13 101 14 [1,3,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step417110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299987 : Forces 13 101 13 [1,3,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375381
  decide +kernel

theorem step299988 : Forces 13 101 13 [1,3,0,11,9,0,6,10,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step207930 : Forces 13 101 12 [1,3,0,11,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step299985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299986⟩, True.intro⟩, True.intro⟩, step299987⟩, True.intro⟩, True.intro⟩, step299988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299989 : Forces 13 101 13 [1,3,0,0,9,11,6,10,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step299990 : Forces 13 101 13 [1,3,12,0,9,11,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417113 : Forces 13 101 15 [1,3,0,12,9,11,6,10,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417114 : Forces 13 101 15 [1,3,14,12,9,11,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step417115 : Forces 13 101 15 [1,3,0,12,9,11,6,10,14,8,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step375382 : Forces 13 101 14 [1,3,0,12,9,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step417113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299991 : Forces 13 101 13 [1,3,0,12,9,11,6,10,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375382
  decide +kernel

theorem step299992 : Forces 13 101 13 [1,3,0,0,9,11,6,10,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step207931 : Forces 13 101 12 [1,3,0,0,9,11,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step299989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299990⟩, step299991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step299992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step299993 : Forces 13 101 13 [1,3,0,0,9,0,6,10,11,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step299994 : Forces 13 101 13 [1,3,12,0,9,0,6,10,11,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299995 : Forces 13 101 13 [1,3,0,12,9,0,6,10,11,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step299996 : Forces 13 101 13 [1,3,0,0,9,12,6,10,11,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step207932 : Forces 13 101 12 [1,3,0,0,9,0,6,10,11,8,5,2] [] Required := by
  refine splitGap ?_ step299993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299994⟩, step299995⟩, True.intro⟩, step299996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132002 : Forces 13 101 11 [1,3,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step207928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207929⟩, step207930⟩, True.intro⟩, step207931⟩, True.intro⟩, True.intro⟩, step207932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207933 : Forces 13 101 12 [1,3,0,0,9,0,6,0,10,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207934 : Forces 13 101 12 [1,3,11,0,9,0,6,0,10,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step299997 : Forces 13 101 13 [1,3,0,11,9,0,6,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step299998 : Forces 13 101 13 [1,3,12,11,9,0,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step299999 : Forces 13 101 13 [1,3,0,11,9,12,6,0,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step300000 : Forces 13 101 13 [1,3,0,11,9,0,6,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step207935 : Forces 13 101 12 [1,3,0,11,9,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step299997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step299998⟩, True.intro⟩, True.intro⟩, step299999⟩, True.intro⟩, step300000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300001 : Forces 13 101 13 [1,3,0,0,9,11,6,0,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step300002 : Forces 13 101 13 [1,3,12,0,9,11,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417116 : Forces 13 101 15 [1,3,0,12,9,11,6,0,10,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step417117 : Forces 13 101 15 [1,3,14,12,9,11,6,0,10,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step417118 : Forces 13 101 15 [1,3,0,12,9,11,6,14,10,8,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step375383 : Forces 13 101 14 [1,3,0,12,9,11,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step417116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300003 : Forces 13 101 13 [1,3,0,12,9,11,6,0,10,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375383
  decide +kernel

theorem step300004 : Forces 13 101 13 [1,3,0,0,9,11,6,12,10,8,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step207936 : Forces 13 101 12 [1,3,0,0,9,11,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step300001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300002⟩, step300003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300005 : Forces 13 101 13 [1,3,0,0,9,0,6,11,10,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step300006 : Forces 13 101 13 [1,3,12,0,9,0,6,11,10,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300007 : Forces 13 101 13 [1,3,0,12,9,0,6,11,10,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step300008 : Forces 13 101 13 [1,3,0,0,9,12,6,11,10,8,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step207937 : Forces 13 101 12 [1,3,0,0,9,0,6,11,10,8,5,2] [] Required := by
  refine splitGap ?_ step300005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300006⟩, step300007⟩, True.intro⟩, step300008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132003 : Forces 13 101 11 [1,3,0,0,9,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step207933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207934⟩, step207935⟩, True.intro⟩, step207936⟩, True.intro⟩, step207937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72624 : Forces 13 101 10 [1,3,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step131998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131999⟩, step132000⟩, True.intro⟩, step132001⟩, True.intro⟩, step132002⟩, step132003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72625 : Forces 13 101 10 [1,3,0,0,0,9,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step72626 : Forces 13 101 10 [1,3,0,0,0,0,6,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step132004 : Forces 13 101 11 [1,3,0,0,0,0,6,0,9,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step132005 : Forces 13 101 11 [1,3,10,0,0,0,6,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step207938 : Forces 13 101 12 [1,3,0,10,0,0,6,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step207939 : Forces 13 101 12 [1,3,11,10,0,0,6,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300009 : Forces 13 101 13 [1,3,0,10,11,0,6,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300010 : Forces 13 101 13 [1,3,12,10,11,0,6,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417119 : Forces 13 101 15 [1,3,0,10,11,12,6,0,9,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step417120 : Forces 13 101 15 [1,3,14,10,11,12,6,0,9,8,5,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step417121 : Forces 13 101 15 [1,3,0,10,11,12,6,14,9,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step375384 : Forces 13 101 14 [1,3,0,10,11,12,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step417119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300011 : Forces 13 101 13 [1,3,0,10,11,12,6,0,9,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375384
  decide +kernel

theorem step300012 : Forces 13 101 13 [1,3,0,10,11,0,6,12,9,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step207940 : Forces 13 101 12 [1,3,0,10,11,0,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step300009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300010⟩, True.intro⟩, True.intro⟩, step300011⟩, True.intro⟩, step300012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207941 : Forces 13 101 12 [1,3,0,10,0,11,6,0,9,8,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step207942 : Forces 13 101 12 [1,3,0,10,0,0,6,11,9,8,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132006 : Forces 13 101 11 [1,3,0,10,0,0,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step207938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207939⟩, True.intro⟩, step207940⟩, step207941⟩, True.intro⟩, step207942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207943 : Forces 13 101 12 [1,3,0,0,10,0,6,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step207944 : Forces 13 101 12 [1,3,11,0,10,0,6,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300013 : Forces 13 101 13 [1,3,0,11,10,0,6,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step300014 : Forces 13 101 13 [1,3,12,11,10,0,6,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300015 : Forces 13 101 13 [1,3,0,11,10,12,6,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step300016 : Forces 13 101 13 [1,3,0,11,10,0,6,12,9,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step207945 : Forces 13 101 12 [1,3,0,11,10,0,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step300013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300014⟩, True.intro⟩, True.intro⟩, step300015⟩, True.intro⟩, step300016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207946 : Forces 13 101 12 [1,3,0,0,10,11,6,0,9,8,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step207947 : Forces 13 101 12 [1,3,0,0,10,0,6,11,9,8,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132007 : Forces 13 101 11 [1,3,0,0,10,0,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step207943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207944⟩, step207945⟩, True.intro⟩, step207946⟩, True.intro⟩, step207947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207948 : Forces 13 101 12 [1,3,0,0,0,10,6,0,9,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step207949 : Forces 13 101 12 [1,3,11,0,0,10,6,0,9,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300017 : Forces 13 101 13 [1,3,0,11,0,10,6,0,9,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step300018 : Forces 13 101 13 [1,3,12,11,0,10,6,0,9,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300019 : Forces 13 101 13 [1,3,0,11,12,10,6,0,9,8,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step300020 : Forces 13 101 13 [1,3,0,11,0,10,6,12,9,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step207950 : Forces 13 101 12 [1,3,0,11,0,10,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step300017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300018⟩, True.intro⟩, step300019⟩, True.intro⟩, True.intro⟩, step300020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207951 : Forces 13 101 12 [1,3,0,0,11,10,6,0,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step207952 : Forces 13 101 12 [1,3,0,0,0,10,6,11,9,8,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step132008 : Forces 13 101 11 [1,3,0,0,0,10,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step207948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207949⟩, step207950⟩, step207951⟩, True.intro⟩, True.intro⟩, step207952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132009 : Forces 13 101 11 [1,3,0,0,0,0,6,10,9,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step72627 : Forces 13 101 10 [1,3,0,0,0,0,6,0,9,8,5,2] [] Required := by
  refine splitGap ?_ step132004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132005⟩, step132006⟩, step132007⟩, step132008⟩, True.intro⟩, step132009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33663 : Forces 13 101 9 [1,3,0,0,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step72621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72622⟩, step72623⟩, step72624⟩, step72625⟩, True.intro⟩, step72626⟩, step72627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33664 : Forces 13 101 9 [1,3,0,0,0,0,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step33665 : Forces 13 101 9 [1,3,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x1525291e6962108)] ?_
  decide +kernel

end Pure13L101
