import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46206 : Forces 13 101 9 [3,1,0,6,0,5,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46207 : Forces 13 101 9 [3,1,8,6,0,5,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step46208 : Forces 13 101 9 [3,1,0,6,8,5,0,0,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x32cb2a92730839441c834618830c2),(1,p 0x32caa890730739439c82c518820c2),(3,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step159197 : Forces 13 101 11 [3,1,0,6,0,5,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159198 : Forces 13 101 11 [3,1,10,6,0,5,8,0,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step243195 : Forces 13 101 12 [3,1,0,6,10,5,8,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step243196 : Forces 13 101 12 [3,1,11,6,10,5,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338939 : Forces 13 101 13 [3,1,0,6,10,5,8,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338940 : Forces 13 101 13 [3,1,12,6,10,5,8,11,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step338941 : Forces 13 101 13 [3,1,0,6,10,5,8,11,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step338942 : Forces 13 101 13 [3,1,0,6,10,5,8,11,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step243197 : Forces 13 101 12 [3,1,0,6,10,5,8,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step338939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338941⟩, step338942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338943 : Forces 13 101 13 [3,1,0,6,10,5,8,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338944 : Forces 13 101 13 [3,1,12,6,10,5,8,0,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step338945 : Forces 13 101 13 [3,1,0,6,10,5,8,12,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step338946 : Forces 13 101 13 [3,1,0,6,10,5,8,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step243198 : Forces 13 101 12 [3,1,0,6,10,5,8,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step338943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338945⟩, True.intro⟩, step338946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338947 : Forces 13 101 13 [3,1,0,6,10,5,8,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step338948 : Forces 13 101 13 [3,1,12,6,10,5,8,0,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step338949 : Forces 13 101 13 [3,1,0,6,10,5,8,12,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step338950 : Forces 13 101 13 [3,1,0,6,10,5,8,0,12,11,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step243199 : Forces 13 101 12 [3,1,0,6,10,5,8,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step338947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338949⟩, step338950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159199 : Forces 13 101 11 [3,1,0,6,10,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step243195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243197⟩, step243198⟩, step243199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243200 : Forces 13 101 12 [3,1,0,6,0,5,8,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243201 : Forces 13 101 12 [3,1,11,6,0,5,8,10,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step338951 : Forces 13 101 13 [3,1,0,6,11,5,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338952 : Forces 13 101 13 [3,1,12,6,11,5,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step338953 : Forces 13 101 13 [3,1,0,6,11,5,8,10,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step430004 : Forces 13 101 15 [3,1,0,6,11,5,8,10,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430005 : Forces 13 101 15 [3,1,14,6,11,5,8,10,0,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step430006 : Forces 13 101 15 [3,1,0,6,11,5,8,10,14,12,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step398385 : Forces 13 101 14 [3,1,0,6,11,5,8,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step430004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338954 : Forces 13 101 13 [3,1,0,6,11,5,8,10,0,12,7,2] [] Required := by
  refine advance 5 7 ?_ step398385
  decide +kernel

theorem step243202 : Forces 13 101 12 [3,1,0,6,11,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step338951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338953⟩, step338954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338955 : Forces 13 101 13 [3,1,0,6,0,5,8,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338956 : Forces 13 101 13 [3,1,12,6,0,5,8,10,11,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step338957 : Forces 13 101 13 [3,1,0,6,12,5,8,10,11,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step338958 : Forces 13 101 13 [3,1,0,6,0,5,8,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step243203 : Forces 13 101 12 [3,1,0,6,0,5,8,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step338955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338956⟩, True.intro⟩, step338957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243204 : Forces 13 101 12 [3,1,0,6,0,5,8,10,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step159200 : Forces 13 101 11 [3,1,0,6,0,5,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step243200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243201⟩, True.intro⟩, step243202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243203⟩, step243204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243205 : Forces 13 101 12 [3,1,0,6,0,5,8,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243206 : Forces 13 101 12 [3,1,11,6,0,5,8,0,10,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step338959 : Forces 13 101 13 [3,1,0,6,11,5,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338960 : Forces 13 101 13 [3,1,12,6,11,5,8,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step338961 : Forces 13 101 13 [3,1,0,6,11,5,8,12,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step338962 : Forces 13 101 13 [3,1,0,6,11,5,8,0,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step243207 : Forces 13 101 12 [3,1,0,6,11,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step338959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338961⟩, True.intro⟩, step338962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338963 : Forces 13 101 13 [3,1,0,6,0,5,8,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338964 : Forces 13 101 13 [3,1,12,6,0,5,8,11,10,0,7,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step430007 : Forces 13 101 15 [3,1,0,6,12,5,8,11,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430008 : Forces 13 101 15 [3,1,14,6,12,5,8,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step430009 : Forces 13 101 15 [3,1,0,6,12,5,8,11,10,14,7,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step398386 : Forces 13 101 14 [3,1,0,6,12,5,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step430007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338965 : Forces 13 101 13 [3,1,0,6,12,5,8,11,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step398386
  decide +kernel

theorem step338966 : Forces 13 101 13 [3,1,0,6,0,5,8,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step243208 : Forces 13 101 12 [3,1,0,6,0,5,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step338963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338964⟩, True.intro⟩, step338965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338967 : Forces 13 101 13 [3,1,0,6,0,5,8,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step338968 : Forces 13 101 13 [3,1,12,6,0,5,8,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step338969 : Forces 13 101 13 [3,1,0,6,12,5,8,0,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step338970 : Forces 13 101 13 [3,1,0,6,0,5,8,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243209 : Forces 13 101 12 [3,1,0,6,0,5,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step338967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338968⟩, True.intro⟩, step338969⟩, True.intro⟩, True.intro⟩, step338970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159201 : Forces 13 101 11 [3,1,0,6,0,5,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step243205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243206⟩, True.intro⟩, step243207⟩, True.intro⟩, True.intro⟩, step243208⟩, True.intro⟩, step243209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243210 : Forces 13 101 12 [3,1,0,6,0,5,8,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step243211 : Forces 13 101 12 [3,1,11,6,0,5,8,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step243212 : Forces 13 101 12 [3,1,0,6,11,5,8,0,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step243213 : Forces 13 101 12 [3,1,0,6,0,5,8,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step338971 : Forces 13 101 13 [3,1,0,6,0,5,8,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step338972 : Forces 13 101 13 [3,1,12,6,0,5,8,0,11,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step338973 : Forces 13 101 13 [3,1,0,6,12,5,8,0,11,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step430010 : Forces 13 101 15 [3,1,0,6,0,5,8,12,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430011 : Forces 13 101 15 [3,1,14,6,0,5,8,12,11,10,7,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step430012 : Forces 13 101 15 [3,1,0,6,14,5,8,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step398387 : Forces 13 101 14 [3,1,0,6,0,5,8,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step430010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430011⟩, True.intro⟩, step430012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338974 : Forces 13 101 13 [3,1,0,6,0,5,8,12,11,10,7,2] [] Required := by
  refine advance 5 7 ?_ step398387
  decide +kernel

theorem step243214 : Forces 13 101 12 [3,1,0,6,0,5,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step338971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338972⟩, True.intro⟩, step338973⟩, True.intro⟩, True.intro⟩, step338974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159202 : Forces 13 101 11 [3,1,0,6,0,5,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step243210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243211⟩, True.intro⟩, step243212⟩, True.intro⟩, True.intro⟩, step243213⟩, step243214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94809 : Forces 13 101 10 [3,1,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159198⟩, True.intro⟩, step159199⟩, True.intro⟩, True.intro⟩, step159200⟩, step159201⟩, step159202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46209 : Forces 13 101 9 [3,1,0,6,0,5,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94809
  decide +kernel

theorem step159203 : Forces 13 101 11 [3,1,0,6,0,5,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159204 : Forces 13 101 11 [3,1,10,6,0,5,0,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step243215 : Forces 13 101 12 [3,1,0,6,10,5,0,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step243216 : Forces 13 101 12 [3,1,11,6,10,5,0,8,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step243217 : Forces 13 101 12 [3,1,0,6,10,5,11,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step243218 : Forces 13 101 12 [3,1,0,6,10,5,0,8,11,0,7,2] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step338975 : Forces 13 101 13 [3,1,0,6,10,5,0,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338976 : Forces 13 101 13 [3,1,12,6,10,5,0,8,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step338977 : Forces 13 101 13 [3,1,0,6,10,5,12,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step338978 : Forces 13 101 13 [3,1,0,6,10,5,0,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step243219 : Forces 13 101 12 [3,1,0,6,10,5,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step338975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338977⟩, True.intro⟩, step338978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159205 : Forces 13 101 11 [3,1,0,6,10,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step243215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243217⟩, True.intro⟩, step243218⟩, step243219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243220 : Forces 13 101 12 [3,1,0,6,0,5,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243221 : Forces 13 101 12 [3,1,11,6,0,5,10,8,0,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step338979 : Forces 13 101 13 [3,1,0,6,11,5,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338980 : Forces 13 101 13 [3,1,12,6,11,5,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step338981 : Forces 13 101 13 [3,1,0,6,11,5,10,8,12,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step398388 : Forces 13 101 14 [3,1,0,6,11,5,10,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398389 : Forces 13 101 14 [3,1,13,6,11,5,10,8,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step398390 : Forces 13 101 14 [3,1,0,6,11,5,10,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338982 : Forces 13 101 13 [3,1,0,6,11,5,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step398388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243222 : Forces 13 101 12 [3,1,0,6,11,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step338979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338981⟩, step338982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338983 : Forces 13 101 13 [3,1,0,6,0,5,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338984 : Forces 13 101 13 [3,1,12,6,0,5,10,8,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step338985 : Forces 13 101 13 [3,1,0,6,12,5,10,8,11,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step338986 : Forces 13 101 13 [3,1,0,6,0,5,10,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step243223 : Forces 13 101 12 [3,1,0,6,0,5,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step338983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338984⟩, True.intro⟩, step338985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243224 : Forces 13 101 12 [3,1,0,6,0,5,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step159206 : Forces 13 101 11 [3,1,0,6,0,5,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step243220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243221⟩, True.intro⟩, step243222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243223⟩, step243224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243225 : Forces 13 101 12 [3,1,0,6,0,5,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243226 : Forces 13 101 12 [3,1,11,6,0,5,0,8,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step338987 : Forces 13 101 13 [3,1,0,6,11,5,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338988 : Forces 13 101 13 [3,1,12,6,11,5,0,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step338989 : Forces 13 101 13 [3,1,0,6,11,5,12,8,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step338990 : Forces 13 101 13 [3,1,0,6,11,5,0,8,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step243227 : Forces 13 101 12 [3,1,0,6,11,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step338987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338989⟩, True.intro⟩, True.intro⟩, step338990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338991 : Forces 13 101 13 [3,1,0,6,0,5,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step338992 : Forces 13 101 13 [3,1,12,6,0,5,11,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step338993 : Forces 13 101 13 [3,1,0,6,12,5,11,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step338994 : Forces 13 101 13 [3,1,0,6,0,5,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step243228 : Forces 13 101 12 [3,1,0,6,0,5,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step338991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338992⟩, True.intro⟩, step338993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243229 : Forces 13 101 12 [3,1,0,6,0,5,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step159207 : Forces 13 101 11 [3,1,0,6,0,5,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step243225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243226⟩, True.intro⟩, step243227⟩, True.intro⟩, step243228⟩, True.intro⟩, True.intro⟩, step243229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243230 : Forces 13 101 12 [3,1,0,6,0,5,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243231 : Forces 13 101 12 [3,1,11,6,0,5,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step243232 : Forces 13 101 12 [3,1,0,6,11,5,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step243233 : Forces 13 101 12 [3,1,0,6,0,5,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step243234 : Forces 13 101 12 [3,1,0,6,0,5,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159208 : Forces 13 101 11 [3,1,0,6,0,5,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step243230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243231⟩, True.intro⟩, step243232⟩, True.intro⟩, step243233⟩, True.intro⟩, step243234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94810 : Forces 13 101 10 [3,1,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step159203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159204⟩, True.intro⟩, step159205⟩, True.intro⟩, step159206⟩, True.intro⟩, step159207⟩, step159208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46210 : Forces 13 101 9 [3,1,0,6,0,5,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94810
  decide +kernel

theorem step159209 : Forces 13 101 11 [3,1,0,6,0,5,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159210 : Forces 13 101 11 [3,1,10,6,0,5,0,0,8,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step243235 : Forces 13 101 12 [3,1,0,6,10,5,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243236 : Forces 13 101 12 [3,1,11,6,10,5,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step243237 : Forces 13 101 12 [3,1,0,6,10,5,11,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step338995 : Forces 13 101 13 [3,1,0,6,10,5,0,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step338996 : Forces 13 101 13 [3,1,12,6,10,5,0,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step338997 : Forces 13 101 13 [3,1,0,6,10,5,12,11,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step338998 : Forces 13 101 13 [3,1,0,6,10,5,0,11,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step243238 : Forces 13 101 12 [3,1,0,6,10,5,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step338995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338997⟩, True.intro⟩, True.intro⟩, step338998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338999 : Forces 13 101 13 [3,1,0,6,10,5,0,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step339000 : Forces 13 101 13 [3,1,12,6,10,5,0,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step398391 : Forces 13 101 14 [3,1,0,6,10,5,12,0,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step398392 : Forces 13 101 14 [3,1,13,6,10,5,12,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step398393 : Forces 13 101 14 [3,1,0,6,10,5,12,13,8,11,7,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step339001 : Forces 13 101 13 [3,1,0,6,10,5,12,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step398391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339002 : Forces 13 101 13 [3,1,0,6,10,5,0,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step243239 : Forces 13 101 12 [3,1,0,6,10,5,0,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step338999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339001⟩, step339002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159211 : Forces 13 101 11 [3,1,0,6,10,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step243235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243237⟩, step243238⟩, True.intro⟩, step243239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243240 : Forces 13 101 12 [3,1,0,6,0,5,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243241 : Forces 13 101 12 [3,1,11,6,0,5,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339003 : Forces 13 101 13 [3,1,0,6,11,5,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339004 : Forces 13 101 13 [3,1,12,6,11,5,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339005 : Forces 13 101 13 [3,1,0,6,11,5,10,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step398394 : Forces 13 101 14 [3,1,0,6,11,5,10,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step398395 : Forces 13 101 14 [3,1,13,6,11,5,10,0,8,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step398396 : Forces 13 101 14 [3,1,0,6,11,5,10,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step339006 : Forces 13 101 13 [3,1,0,6,11,5,10,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step398394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243242 : Forces 13 101 12 [3,1,0,6,11,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step339003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339005⟩, True.intro⟩, step339006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339007 : Forces 13 101 13 [3,1,0,6,0,5,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339008 : Forces 13 101 13 [3,1,12,6,0,5,10,11,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step398397 : Forces 13 101 14 [3,1,0,6,12,5,10,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398398 : Forces 13 101 14 [3,1,13,6,12,5,10,11,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step398399 : Forces 13 101 14 [3,1,0,6,12,5,10,11,8,13,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step339009 : Forces 13 101 13 [3,1,0,6,12,5,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step398397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339010 : Forces 13 101 13 [3,1,0,6,0,5,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step243243 : Forces 13 101 12 [3,1,0,6,0,5,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step339007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339008⟩, True.intro⟩, step339009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339011 : Forces 13 101 13 [3,1,0,6,0,5,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339012 : Forces 13 101 13 [3,1,12,6,0,5,10,0,8,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step339013 : Forces 13 101 13 [3,1,0,6,12,5,10,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step339014 : Forces 13 101 13 [3,1,0,6,0,5,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step243244 : Forces 13 101 12 [3,1,0,6,0,5,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step339011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339012⟩, True.intro⟩, step339013⟩, True.intro⟩, True.intro⟩, step339014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159212 : Forces 13 101 11 [3,1,0,6,0,5,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step243240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243241⟩, True.intro⟩, step243242⟩, True.intro⟩, True.intro⟩, step243243⟩, True.intro⟩, step243244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243245 : Forces 13 101 12 [3,1,0,6,0,5,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243246 : Forces 13 101 12 [3,1,11,6,0,5,0,10,8,0,7,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step339015 : Forces 13 101 13 [3,1,0,6,11,5,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339016 : Forces 13 101 13 [3,1,12,6,11,5,0,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step339017 : Forces 13 101 13 [3,1,0,6,11,5,12,10,8,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step398400 : Forces 13 101 14 [3,1,0,6,11,5,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step398401 : Forces 13 101 14 [3,1,13,6,11,5,0,10,8,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step398402 : Forces 13 101 14 [3,1,0,6,11,5,13,10,8,12,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step339018 : Forces 13 101 13 [3,1,0,6,11,5,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step398400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243247 : Forces 13 101 12 [3,1,0,6,11,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step339015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339017⟩, True.intro⟩, True.intro⟩, step339018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339019 : Forces 13 101 13 [3,1,0,6,0,5,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339020 : Forces 13 101 13 [3,1,12,6,0,5,11,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step339021 : Forces 13 101 13 [3,1,0,6,12,5,11,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step339022 : Forces 13 101 13 [3,1,0,6,0,5,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step243248 : Forces 13 101 12 [3,1,0,6,0,5,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step339019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339020⟩, True.intro⟩, step339021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243249 : Forces 13 101 12 [3,1,0,6,0,5,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step159213 : Forces 13 101 11 [3,1,0,6,0,5,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step243245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243246⟩, True.intro⟩, step243247⟩, True.intro⟩, step243248⟩, True.intro⟩, True.intro⟩, step243249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243250 : Forces 13 101 12 [3,1,0,6,0,5,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243251 : Forces 13 101 12 [3,1,11,6,0,5,0,0,8,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step243252 : Forces 13 101 12 [3,1,0,6,11,5,0,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step339023 : Forces 13 101 13 [3,1,0,6,0,5,11,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339024 : Forces 13 101 13 [3,1,12,6,0,5,11,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step339025 : Forces 13 101 13 [3,1,0,6,12,5,11,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step398403 : Forces 13 101 14 [3,1,0,6,0,5,11,12,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398404 : Forces 13 101 14 [3,1,13,6,0,5,11,12,8,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step398405 : Forces 13 101 14 [3,1,0,6,13,5,11,12,8,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step339026 : Forces 13 101 13 [3,1,0,6,0,5,11,12,8,10,7,2] [] Required := by
  refine splitGap ?_ step398403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398404⟩, True.intro⟩, step398405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243253 : Forces 13 101 12 [3,1,0,6,0,5,11,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step339023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339024⟩, True.intro⟩, step339025⟩, True.intro⟩, True.intro⟩, step339026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243254 : Forces 13 101 12 [3,1,0,6,0,5,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159214 : Forces 13 101 11 [3,1,0,6,0,5,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step243250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243251⟩, True.intro⟩, step243252⟩, True.intro⟩, step243253⟩, step243254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94811 : Forces 13 101 10 [3,1,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step159209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159210⟩, True.intro⟩, step159211⟩, True.intro⟩, step159212⟩, step159213⟩, True.intro⟩, step159214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46211 : Forces 13 101 9 [3,1,0,6,0,5,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94811
  decide +kernel

theorem step159215 : Forces 13 101 11 [3,1,0,6,0,5,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159216 : Forces 13 101 11 [3,1,10,6,0,5,0,0,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step159217 : Forces 13 101 11 [3,1,0,6,10,5,0,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159218 : Forces 13 101 11 [3,1,0,6,0,5,10,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step243255 : Forces 13 101 12 [3,1,0,6,0,5,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243256 : Forces 13 101 12 [3,1,11,6,0,5,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step243257 : Forces 13 101 12 [3,1,0,6,11,5,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step339027 : Forces 13 101 13 [3,1,0,6,0,5,11,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339028 : Forces 13 101 13 [3,1,12,6,0,5,11,10,0,8,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339029 : Forces 13 101 13 [3,1,0,6,12,5,11,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step398406 : Forces 13 101 14 [3,1,0,6,0,5,11,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398407 : Forces 13 101 14 [3,1,13,6,0,5,11,10,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398408 : Forces 13 101 14 [3,1,0,6,13,5,11,10,12,8,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step339030 : Forces 13 101 13 [3,1,0,6,0,5,11,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step398406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398407⟩, True.intro⟩, step398408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243258 : Forces 13 101 12 [3,1,0,6,0,5,11,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step339027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339028⟩, True.intro⟩, step339029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339031 : Forces 13 101 13 [3,1,0,6,0,5,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339032 : Forces 13 101 13 [3,1,12,6,0,5,0,10,11,8,7,2] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step339033 : Forces 13 101 13 [3,1,0,6,12,5,0,10,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339034 : Forces 13 101 13 [3,1,0,6,0,5,12,10,11,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step243259 : Forces 13 101 12 [3,1,0,6,0,5,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step339031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339032⟩, True.intro⟩, step339033⟩, True.intro⟩, step339034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159219 : Forces 13 101 11 [3,1,0,6,0,5,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step243255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243256⟩, True.intro⟩, step243257⟩, True.intro⟩, step243258⟩, True.intro⟩, step243259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243260 : Forces 13 101 12 [3,1,0,6,0,5,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243261 : Forces 13 101 12 [3,1,11,6,0,5,0,0,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step243262 : Forces 13 101 12 [3,1,0,6,11,5,0,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step339035 : Forces 13 101 13 [3,1,0,6,0,5,11,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339036 : Forces 13 101 13 [3,1,12,6,0,5,11,0,10,8,7,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step339037 : Forces 13 101 13 [3,1,0,6,12,5,11,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step398409 : Forces 13 101 14 [3,1,0,6,0,5,11,12,10,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398410 : Forces 13 101 14 [3,1,13,6,0,5,11,12,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398411 : Forces 13 101 14 [3,1,0,6,13,5,11,12,10,8,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step339038 : Forces 13 101 13 [3,1,0,6,0,5,11,12,10,8,7,2] [] Required := by
  refine splitGap ?_ step398409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398410⟩, True.intro⟩, step398411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243263 : Forces 13 101 12 [3,1,0,6,0,5,11,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step339035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339036⟩, True.intro⟩, step339037⟩, True.intro⟩, True.intro⟩, step339038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339039 : Forces 13 101 13 [3,1,0,6,0,5,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339040 : Forces 13 101 13 [3,1,12,6,0,5,0,11,10,8,7,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step339041 : Forces 13 101 13 [3,1,0,6,12,5,0,11,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step339042 : Forces 13 101 13 [3,1,0,6,0,5,12,11,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step243264 : Forces 13 101 12 [3,1,0,6,0,5,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step339039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339040⟩, True.intro⟩, step339041⟩, True.intro⟩, step339042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159220 : Forces 13 101 11 [3,1,0,6,0,5,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step243260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243261⟩, True.intro⟩, step243262⟩, True.intro⟩, step243263⟩, step243264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94812 : Forces 13 101 10 [3,1,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step159215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159216⟩, True.intro⟩, step159217⟩, True.intro⟩, step159218⟩, step159219⟩, step159220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46212 : Forces 13 101 9 [3,1,0,6,0,5,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94812
  decide +kernel

theorem step20298 : Forces 13 101 8 [3,1,0,6,0,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46207⟩, True.intro⟩, step46208⟩, True.intro⟩, step46209⟩, step46210⟩, step46211⟩, step46212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20299 : Forces 13 101 8 [3,1,0,0,6,5,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step20300 : Forces 13 101 8 [3,1,7,0,6,5,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step20301 : Forces 13 101 8 [3,1,0,7,6,5,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step46213 : Forces 13 101 9 [3,1,0,0,6,5,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step46214 : Forces 13 101 9 [3,1,8,0,6,5,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step46215 : Forces 13 101 9 [3,1,0,8,6,5,7,0,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0x659659290714830941442083c718838c2),(834,p 0x196594c941c420c24418820c2),(1166,p 0x64a5284210)] ?_
  decide +kernel

theorem step46216 : Forces 13 101 9 [3,1,0,0,6,5,7,8,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step94813 : Forces 13 101 10 [3,1,0,0,6,5,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94814 : Forces 13 101 10 [3,1,9,0,6,5,7,0,8,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290714830941478c41862083102),(715,p 0x32a94a4884202108),(714,p 0x325294)] ?_
  decide +kernel

theorem step94815 : Forces 13 101 10 [3,1,0,9,6,5,7,0,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step94816 : Forces 13 101 10 [3,1,0,0,6,5,7,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step94817 : Forces 13 101 10 [3,1,0,0,6,5,7,0,8,9,0,2] [] Required := by
  refine priced 10002 [(342,p 0x3262d4316932620e29061482933c718838c2),(85,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x64c5a8990838d1c318818c2),(513,p 0x64c5a8990838b1c318818c2),(513,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step94818 : Forces 13 101 10 [3,1,0,0,6,5,7,0,8,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step46217 : Forces 13 101 9 [3,1,0,0,6,5,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step94813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94814⟩, step94815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94816⟩, True.intro⟩, step94817⟩, step94818⟩, True.intro⟩
  decide +kernel

theorem step46218 : Forces 13 101 9 [3,1,0,0,6,5,7,0,0,8,0,2] [] Required := by
  refine priced 101 [(4,p 0x64c5a8cb2620e29061482913c718830c2),(1,p 0x19316a2e990838d1c318818c2),(5,p 0x19316a2a990838d1c318818c2),(1,p 0x19316a2a890838d1c318818c2),(5,p 0x19316a2a890838b1c318818c2),(3,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step94819 : Forces 13 101 10 [3,1,0,0,6,5,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step94820 : Forces 13 101 10 [3,1,9,0,6,5,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94821 : Forces 13 101 10 [3,1,0,9,6,5,7,0,0,0,8,2] [] Required := by
  refine priced 10002 [(556,p 0x196552507128308414420834618830c2),(555,p 0x6594c941c420c24418820c2),(2222,p 0xaa64210)] ?_
  decide +kernel

theorem step94822 : Forces 13 101 10 [3,1,0,0,6,5,7,9,0,0,8,2] [] Required := by
  refine priced 10000 [(1111,p 0x32992940d1c318818c2),(1111,p 0x32992940b1c318818c2),(1111,p 0x2a992940b1c318818c2),(2223,p 0x5494a42108)] ?_
  decide +kernel

theorem step398412 : Forces 13 101 14 [3,1,0,0,6,5,7,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step398413 : Forces 13 101 14 [3,1,13,0,6,5,7,0,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step398414 : Forces 13 101 14 [3,1,0,13,6,5,7,0,9,0,8,2] [] Required := by
  refine priced 14 [(1,p 0xc98a499290714830941442083c718830c2)] ?_
  decide +kernel

theorem step398415 : Forces 13 101 14 [3,1,0,0,6,5,7,13,9,0,8,2] [] Required := by
  refine priced 9998 [(333,p 0x64c52462902d4714a3113c718830c2),(1334,p 0xc94a48d1c318818c2),(666,p 0xa52848e18c4)] ?_
  decide +kernel

theorem step430013 : Forces 13 101 15 [3,1,0,0,6,5,7,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step430014 : Forces 13 101 15 [3,1,14,0,6,5,7,0,9,13,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step430015 : Forces 13 101 15 [3,1,0,14,6,5,7,0,9,13,8,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step430016 : Forces 13 101 15 [3,1,0,0,6,5,7,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step398416 : Forces 13 101 14 [3,1,0,0,6,5,7,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step430013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430014⟩, step430015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339043 : Forces 13 101 13 [3,1,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step398412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398413⟩, step398414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398415⟩, True.intro⟩, step398416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243265 : Forces 13 101 12 [3,1,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step339043
  decide +kernel

theorem step159221 : Forces 13 101 11 [3,1,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step243265
  decide +kernel

theorem step94823 : Forces 13 101 10 [3,1,0,0,6,5,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159221
  decide +kernel

theorem step94824 : Forces 13 101 10 [3,1,0,0,6,5,7,0,0,9,8,2] [] Required := by
  refine priced 10000 [(909,p 0x2e990838b1c318818c2),(1818,p 0x990840b1c318818c2),(909,p 0x4c842048e18c4),(3637,p 0x4c84202108)] ?_
  decide +kernel

theorem step46219 : Forces 13 101 9 [3,1,0,0,6,5,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94820⟩, step94821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94822⟩, step94823⟩, step94824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20302 : Forces 13 101 8 [3,1,0,0,6,5,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46214⟩, step46215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46216⟩, step46217⟩, step46218⟩, step46219⟩, True.intro⟩
  decide +kernel

end Pure13L101
