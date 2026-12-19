import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66224 : Forces 13 101 10 [1,7,0,0,0,0,4,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step193535 : Forces 13 101 12 [1,7,9,0,0,0,4,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step282044 : Forces 13 101 13 [1,7,9,11,0,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step364948 : Forces 13 101 14 [1,7,9,11,12,0,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364949 : Forces 13 101 14 [1,7,9,11,12,13,4,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step364950 : Forces 13 101 14 [1,7,9,11,12,0,4,6,13,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step364951 : Forces 13 101 14 [1,7,9,11,12,0,4,6,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step282045 : Forces 13 101 13 [1,7,9,11,12,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step364948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364949⟩, True.intro⟩, True.intro⟩, step364950⟩, step364951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282046 : Forces 13 101 13 [1,7,9,11,0,12,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step364952 : Forces 13 101 14 [1,7,9,11,0,0,4,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step412110 : Forces 13 101 15 [1,7,9,11,13,0,4,6,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412111 : Forces 13 101 15 [1,7,9,11,13,14,4,6,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step412112 : Forces 13 101 15 [1,7,9,11,13,0,4,6,12,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step364953 : Forces 13 101 14 [1,7,9,11,13,0,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step412110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364954 : Forces 13 101 14 [1,7,9,11,0,13,4,6,12,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step364955 : Forces 13 101 14 [1,7,9,11,0,0,4,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282047 : Forces 13 101 13 [1,7,9,11,0,0,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step364952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364953⟩, step364954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282048 : Forces 13 101 13 [1,7,9,11,0,0,4,6,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193536 : Forces 13 101 12 [1,7,9,11,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282045⟩, step282046⟩, True.intro⟩, True.intro⟩, step282047⟩, step282048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282049 : Forces 13 101 13 [1,7,9,0,11,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step364956 : Forces 13 101 14 [1,7,9,12,11,0,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364957 : Forces 13 101 14 [1,7,9,12,11,13,4,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step364958 : Forces 13 101 14 [1,7,9,12,11,0,4,6,13,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step364959 : Forces 13 101 14 [1,7,9,12,11,0,4,6,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a0398c)] ?_
  decide +kernel

theorem step282050 : Forces 13 101 13 [1,7,9,12,11,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step364956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364957⟩, True.intro⟩, True.intro⟩, step364958⟩, step364959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282051 : Forces 13 101 13 [1,7,9,0,11,12,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step364960 : Forces 13 101 14 [1,7,9,0,11,0,4,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step364961 : Forces 13 101 14 [1,7,9,13,11,0,4,6,12,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step364962 : Forces 13 101 14 [1,7,9,0,11,13,4,6,12,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step364963 : Forces 13 101 14 [1,7,9,0,11,0,4,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282052 : Forces 13 101 13 [1,7,9,0,11,0,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step364960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364961⟩, True.intro⟩, step364962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282053 : Forces 13 101 13 [1,7,9,0,11,0,4,6,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193537 : Forces 13 101 12 [1,7,9,0,11,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282050⟩, True.intro⟩, step282051⟩, True.intro⟩, True.intro⟩, step282052⟩, step282053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193538 : Forces 13 101 12 [1,7,9,0,0,11,4,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c6962106)] ?_
  decide +kernel

theorem step193539 : Forces 13 101 12 [1,7,9,0,0,0,4,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step193540 : Forces 13 101 12 [1,7,9,0,0,0,4,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121389 : Forces 13 101 11 [1,7,9,0,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step193535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193536⟩, step193537⟩, step193538⟩, True.intro⟩, True.intro⟩, step193539⟩, step193540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66225 : Forces 13 101 10 [1,7,9,0,0,0,4,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step121389
  decide +kernel

theorem step193541 : Forces 13 101 12 [1,7,0,9,0,0,4,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step282054 : Forces 13 101 13 [1,7,11,9,0,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step364964 : Forces 13 101 14 [1,7,11,9,12,0,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step412113 : Forces 13 101 15 [1,7,11,9,12,13,4,6,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step412114 : Forces 13 101 15 [1,7,11,9,12,13,4,6,14,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step412115 : Forces 13 101 15 [1,7,11,9,12,13,4,6,0,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364965 : Forces 13 101 14 [1,7,11,9,12,13,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step412113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412114⟩, step412115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364966 : Forces 13 101 14 [1,7,11,9,12,0,4,6,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364967 : Forces 13 101 14 [1,7,11,9,12,0,4,6,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282055 : Forces 13 101 13 [1,7,11,9,12,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step364964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364965⟩, True.intro⟩, True.intro⟩, step364966⟩, step364967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364968 : Forces 13 101 14 [1,7,11,9,0,12,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step364969 : Forces 13 101 14 [1,7,11,9,13,12,4,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step364970 : Forces 13 101 14 [1,7,11,9,0,12,4,6,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364971 : Forces 13 101 14 [1,7,11,9,0,12,4,6,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282056 : Forces 13 101 13 [1,7,11,9,0,12,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step364968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364970⟩, step364971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282057 : Forces 13 101 13 [1,7,11,9,0,0,4,6,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step282058 : Forces 13 101 13 [1,7,11,9,0,0,4,6,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step193542 : Forces 13 101 12 [1,7,11,9,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282055⟩, step282056⟩, True.intro⟩, True.intro⟩, step282057⟩, step282058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282059 : Forces 13 101 13 [1,7,0,9,11,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step282060 : Forces 13 101 13 [1,7,12,9,11,0,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step364972 : Forces 13 101 14 [1,7,0,9,11,12,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step364973 : Forces 13 101 14 [1,7,13,9,11,12,4,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step364974 : Forces 13 101 14 [1,7,0,9,11,12,4,6,13,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step412116 : Forces 13 101 15 [1,7,0,9,11,12,4,6,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412117 : Forces 13 101 15 [1,7,14,9,11,12,4,6,0,13,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step412118 : Forces 13 101 15 [1,7,0,9,11,12,4,6,14,13,2,3] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step364975 : Forces 13 101 14 [1,7,0,9,11,12,4,6,0,13,2,3] [] Required := by
  refine splitGap ?_ step412116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282061 : Forces 13 101 13 [1,7,0,9,11,12,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step364972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364974⟩, step364975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364976 : Forces 13 101 14 [1,7,0,9,11,0,4,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step364977 : Forces 13 101 14 [1,7,13,9,11,0,4,6,12,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step412119 : Forces 13 101 15 [1,7,0,9,11,13,4,6,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412120 : Forces 13 101 15 [1,7,14,9,11,13,4,6,12,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step412121 : Forces 13 101 15 [1,7,0,9,11,13,4,6,12,14,2,3] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step364978 : Forces 13 101 14 [1,7,0,9,11,13,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step412119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364979 : Forces 13 101 14 [1,7,0,9,11,0,4,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282062 : Forces 13 101 13 [1,7,0,9,11,0,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step364976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364977⟩, True.intro⟩, True.intro⟩, step364978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364980 : Forces 13 101 14 [1,7,0,9,11,0,4,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364981 : Forces 13 101 14 [1,7,13,9,11,0,4,6,0,12,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step364982 : Forces 13 101 14 [1,7,0,9,11,13,4,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step364983 : Forces 13 101 14 [1,7,0,9,11,0,4,6,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step282063 : Forces 13 101 13 [1,7,0,9,11,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step364980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364981⟩, True.intro⟩, True.intro⟩, step364982⟩, True.intro⟩, True.intro⟩, step364983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193543 : Forces 13 101 12 [1,7,0,9,11,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282060⟩, True.intro⟩, True.intro⟩, step282061⟩, True.intro⟩, True.intro⟩, step282062⟩, step282063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282064 : Forces 13 101 13 [1,7,0,9,0,11,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step282065 : Forces 13 101 13 [1,7,12,9,0,11,4,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step282066 : Forces 13 101 13 [1,7,0,9,12,11,4,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step364984 : Forces 13 101 14 [1,7,0,9,0,11,4,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364985 : Forces 13 101 14 [1,7,13,9,0,11,4,6,12,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step364986 : Forces 13 101 14 [1,7,0,9,13,11,4,6,12,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step364987 : Forces 13 101 14 [1,7,0,9,0,11,4,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282067 : Forces 13 101 13 [1,7,0,9,0,11,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step364984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364985⟩, True.intro⟩, step364986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282068 : Forces 13 101 13 [1,7,0,9,0,11,4,6,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step193544 : Forces 13 101 12 [1,7,0,9,0,11,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282065⟩, True.intro⟩, step282066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282067⟩, step282068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282069 : Forces 13 101 13 [1,7,0,9,0,0,4,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step282070 : Forces 13 101 13 [1,7,12,9,0,0,4,6,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step282071 : Forces 13 101 13 [1,7,0,9,12,0,4,6,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step364988 : Forces 13 101 14 [1,7,0,9,0,12,4,6,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364989 : Forces 13 101 14 [1,7,13,9,0,12,4,6,11,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step364990 : Forces 13 101 14 [1,7,0,9,13,12,4,6,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step364991 : Forces 13 101 14 [1,7,0,9,0,12,4,6,11,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step282072 : Forces 13 101 13 [1,7,0,9,0,12,4,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step364988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364989⟩, True.intro⟩, step364990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282073 : Forces 13 101 13 [1,7,0,9,0,0,4,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193545 : Forces 13 101 12 [1,7,0,9,0,0,4,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step282069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282070⟩, True.intro⟩, step282071⟩, step282072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193546 : Forces 13 101 12 [1,7,0,9,0,0,4,6,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step121390 : Forces 13 101 11 [1,7,0,9,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step193541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193542⟩, True.intro⟩, step193543⟩, step193544⟩, True.intro⟩, True.intro⟩, step193545⟩, step193546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66226 : Forces 13 101 10 [1,7,0,9,0,0,4,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step121390
  decide +kernel

theorem step193547 : Forces 13 101 12 [1,7,0,0,9,0,4,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step282074 : Forces 13 101 13 [1,7,11,0,9,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step364992 : Forces 13 101 14 [1,7,11,12,9,0,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step364993 : Forces 13 101 14 [1,7,11,12,9,13,4,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step364994 : Forces 13 101 14 [1,7,11,12,9,0,4,6,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364995 : Forces 13 101 14 [1,7,11,12,9,0,4,6,0,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282075 : Forces 13 101 13 [1,7,11,12,9,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step364992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364993⟩, True.intro⟩, True.intro⟩, step364994⟩, step364995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282076 : Forces 13 101 13 [1,7,11,0,9,12,4,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step282077 : Forces 13 101 13 [1,7,11,0,9,0,4,6,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step364996 : Forces 13 101 14 [1,7,11,0,9,0,4,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step435789 : Forces 13 101 16 [1,7,11,13,9,0,4,6,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435790 : Forces 13 101 16 [1,7,11,13,9,15,4,6,0,12,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step435791 : Forces 13 101 16 [1,7,11,13,9,0,4,6,15,12,2,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step412122 : Forces 13 101 15 [1,7,11,13,9,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step435789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435790⟩, True.intro⟩, True.intro⟩, step435791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364997 : Forces 13 101 14 [1,7,11,13,9,0,4,6,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412122
  decide +kernel

theorem step364998 : Forces 13 101 14 [1,7,11,0,9,13,4,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step364999 : Forces 13 101 14 [1,7,11,0,9,0,4,6,13,12,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step282078 : Forces 13 101 13 [1,7,11,0,9,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step364996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364997⟩, True.intro⟩, step364998⟩, True.intro⟩, True.intro⟩, step364999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193548 : Forces 13 101 12 [1,7,11,0,9,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282075⟩, True.intro⟩, step282076⟩, True.intro⟩, True.intro⟩, step282077⟩, step282078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282079 : Forces 13 101 13 [1,7,0,11,9,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step282080 : Forces 13 101 13 [1,7,12,11,9,0,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step365000 : Forces 13 101 14 [1,7,0,11,9,12,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365001 : Forces 13 101 14 [1,7,13,11,9,12,4,6,0,0,2,3] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step412123 : Forces 13 101 15 [1,7,0,11,9,12,4,6,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412124 : Forces 13 101 15 [1,7,14,11,9,12,4,6,13,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step412125 : Forces 13 101 15 [1,7,0,11,9,12,4,6,13,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step365002 : Forces 13 101 14 [1,7,0,11,9,12,4,6,13,0,2,3] [] Required := by
  refine splitGap ?_ step412123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412126 : Forces 13 101 15 [1,7,0,11,9,12,4,6,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412127 : Forces 13 101 15 [1,7,14,11,9,12,4,6,0,13,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step412128 : Forces 13 101 15 [1,7,0,11,9,12,4,6,14,13,2,3] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step365003 : Forces 13 101 14 [1,7,0,11,9,12,4,6,0,13,2,3] [] Required := by
  refine splitGap ?_ step412126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282081 : Forces 13 101 13 [1,7,0,11,9,12,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365002⟩, step365003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365004 : Forces 13 101 14 [1,7,0,11,9,0,4,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365005 : Forces 13 101 14 [1,7,13,11,9,0,4,6,12,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step365006 : Forces 13 101 14 [1,7,0,11,9,13,4,6,12,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step365007 : Forces 13 101 14 [1,7,0,11,9,0,4,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282082 : Forces 13 101 13 [1,7,0,11,9,0,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step365004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365005⟩, True.intro⟩, True.intro⟩, step365006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365008 : Forces 13 101 14 [1,7,0,11,9,0,4,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365009 : Forces 13 101 14 [1,7,13,11,9,0,4,6,0,12,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step365010 : Forces 13 101 14 [1,7,0,11,9,13,4,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step365011 : Forces 13 101 14 [1,7,0,11,9,0,4,6,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step282083 : Forces 13 101 13 [1,7,0,11,9,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step365008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365009⟩, True.intro⟩, True.intro⟩, step365010⟩, True.intro⟩, True.intro⟩, step365011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193549 : Forces 13 101 12 [1,7,0,11,9,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282080⟩, True.intro⟩, True.intro⟩, step282081⟩, True.intro⟩, True.intro⟩, step282082⟩, step282083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282084 : Forces 13 101 13 [1,7,0,0,9,11,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step282085 : Forces 13 101 13 [1,7,12,0,9,11,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step282086 : Forces 13 101 13 [1,7,0,12,9,11,4,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step282087 : Forces 13 101 13 [1,7,0,0,9,11,4,6,12,0,2,3] [] Required := by
  refine priced 10005 [(556,p 0x326292314818a39134518828c2),(1111,p 0x18a50b1c318818c2),(1111,p 0x1218c6)] ?_
  decide +kernel

theorem step282088 : Forces 13 101 13 [1,7,0,0,9,11,4,6,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step193550 : Forces 13 101 12 [1,7,0,0,9,11,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282085⟩, step282086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282087⟩, step282088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282089 : Forces 13 101 13 [1,7,0,0,9,0,4,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step365012 : Forces 13 101 14 [1,7,12,0,9,0,4,6,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412129 : Forces 13 101 15 [1,7,12,13,9,0,4,6,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412130 : Forces 13 101 15 [1,7,12,13,9,14,4,6,11,0,2,3] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step412131 : Forces 13 101 15 [1,7,12,13,9,0,4,6,11,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365013 : Forces 13 101 14 [1,7,12,13,9,0,4,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step412129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365014 : Forces 13 101 14 [1,7,12,0,9,13,4,6,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step365015 : Forces 13 101 14 [1,7,12,0,9,0,4,6,11,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step282090 : Forces 13 101 13 [1,7,12,0,9,0,4,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step365012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365013⟩, True.intro⟩, step365014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282091 : Forces 13 101 13 [1,7,0,12,9,0,4,6,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step282092 : Forces 13 101 13 [1,7,0,0,9,12,4,6,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step282093 : Forces 13 101 13 [1,7,0,0,9,0,4,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193551 : Forces 13 101 12 [1,7,0,0,9,0,4,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step282089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282090⟩, step282091⟩, True.intro⟩, step282092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193552 : Forces 13 101 12 [1,7,0,0,9,0,4,6,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step121391 : Forces 13 101 11 [1,7,0,0,9,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step193547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193548⟩, step193549⟩, True.intro⟩, step193550⟩, True.intro⟩, True.intro⟩, step193551⟩, step193552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66227 : Forces 13 101 10 [1,7,0,0,9,0,4,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step121391
  decide +kernel

theorem step193553 : Forces 13 101 12 [1,7,0,0,0,9,4,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step193554 : Forces 13 101 12 [1,7,11,0,0,9,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step282094 : Forces 13 101 13 [1,7,0,11,0,9,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step282095 : Forces 13 101 13 [1,7,12,11,0,9,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step412132 : Forces 13 101 15 [1,7,0,11,12,9,4,6,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step412133 : Forces 13 101 15 [1,7,14,11,12,9,4,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step435792 : Forces 13 101 16 [1,7,0,11,12,9,4,6,14,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435793 : Forces 13 101 16 [1,7,15,11,12,9,4,6,14,0,2,3] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step435794 : Forces 13 101 16 [1,7,0,11,12,9,4,6,14,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step412134 : Forces 13 101 15 [1,7,0,11,12,9,4,6,14,0,2,3] [] Required := by
  refine splitGap ?_ step435792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412135 : Forces 13 101 15 [1,7,0,11,12,9,4,6,0,14,2,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step365016 : Forces 13 101 14 [1,7,0,11,12,9,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step412132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412134⟩, step412135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282096 : Forces 13 101 13 [1,7,0,11,12,9,4,6,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step365016
  decide +kernel

theorem step282097 : Forces 13 101 13 [1,7,0,11,0,9,4,6,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x64c52462902d472239482c418820c2),(3,p 0x529418c6),(1,p 0x18c6)] ?_
  decide +kernel

theorem step282098 : Forces 13 101 13 [1,7,0,11,0,9,4,6,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x12948629418c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step193555 : Forces 13 101 12 [1,7,0,11,0,9,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282095⟩, True.intro⟩, step282096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282097⟩, step282098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193556 : Forces 13 101 12 [1,7,0,0,11,9,4,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step193557 : Forces 13 101 12 [1,7,0,0,0,9,4,6,11,0,2,3] [] Required := by
  refine priced 10002 [(741,p 0xc98a48c520628e44f2c418820c2),(370,p 0x62942c91c318818c2),(3704,p 0x59218c6)] ?_
  decide +kernel

theorem step193558 : Forces 13 101 12 [1,7,0,0,0,9,4,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step121392 : Forces 13 101 11 [1,7,0,0,0,9,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step193553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193554⟩, step193555⟩, step193556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193557⟩, step193558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66228 : Forces 13 101 10 [1,7,0,0,0,9,4,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step121392
  decide +kernel

theorem step66229 : Forces 13 101 10 [1,7,0,0,0,0,4,6,9,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a3934cf2c518828c2),(834,p 0x1a59218c6),(833,p 0x18c61218c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step66230 : Forces 13 101 10 [1,7,0,0,0,0,4,6,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0x19312818939344f2c418820c2),(277,p 0x12948f2c91c318818c2),(2223,p 0x25291e59218c6),(277,p 0x94a459218c6),(2778,p 0x59218c6)] ?_
  decide +kernel

theorem step31267 : Forces 13 101 9 [1,7,0,0,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step66224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66225⟩, step66226⟩, step66227⟩, step66228⟩, True.intro⟩, True.intro⟩, step66229⟩, step66230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14194 : Forces 13 101 8 [1,7,0,0,0,0,4,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31267
  decide +kernel

theorem step31268 : Forces 13 101 9 [1,0,7,0,0,0,4,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step193559 : Forces 13 101 12 [1,8,7,0,0,0,4,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step193560 : Forces 13 101 12 [1,8,7,11,0,0,4,6,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step282099 : Forces 13 101 13 [1,8,7,0,11,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step365017 : Forces 13 101 14 [1,8,7,12,11,0,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365018 : Forces 13 101 14 [1,8,7,12,11,13,4,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step365019 : Forces 13 101 14 [1,8,7,12,11,0,4,6,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step365020 : Forces 13 101 14 [1,8,7,12,11,0,4,6,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282100 : Forces 13 101 13 [1,8,7,12,11,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365018⟩, True.intro⟩, True.intro⟩, step365019⟩, step365020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282101 : Forces 13 101 13 [1,8,7,0,11,12,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step365021 : Forces 13 101 14 [1,8,7,0,11,0,4,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412136 : Forces 13 101 15 [1,8,7,13,11,0,4,6,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412137 : Forces 13 101 15 [1,8,7,13,11,14,4,6,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step412138 : Forces 13 101 15 [1,8,7,13,11,0,4,6,12,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365022 : Forces 13 101 14 [1,8,7,13,11,0,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step412136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365023 : Forces 13 101 14 [1,8,7,0,11,13,4,6,12,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x314a162106)] ?_
  decide +kernel

theorem step365024 : Forces 13 101 14 [1,8,7,0,11,0,4,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282102 : Forces 13 101 13 [1,8,7,0,11,0,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step365021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365022⟩, True.intro⟩, step365023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282103 : Forces 13 101 13 [1,8,7,0,11,0,4,6,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x99294073182108)] ?_
  decide +kernel

theorem step193561 : Forces 13 101 12 [1,8,7,0,11,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282100⟩, True.intro⟩, step282101⟩, True.intro⟩, True.intro⟩, step282102⟩, step282103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193562 : Forces 13 101 12 [1,8,7,0,0,11,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step193563 : Forces 13 101 12 [1,8,7,0,0,0,4,6,11,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x2d4a1e5922106)] ?_
  decide +kernel

theorem step193564 : Forces 13 101 12 [1,8,7,0,0,0,4,6,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121393 : Forces 13 101 11 [1,8,7,0,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step193559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193560⟩, step193561⟩, step193562⟩, True.intro⟩, True.intro⟩, step193563⟩, step193564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66231 : Forces 13 101 10 [1,8,7,0,0,0,4,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step121393
  decide +kernel

theorem step31269 : Forces 13 101 9 [1,8,7,0,0,0,4,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66231
  decide +kernel

theorem step66232 : Forces 13 101 10 [1,0,7,8,0,0,4,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66233 : Forces 13 101 10 [1,9,7,8,0,0,4,6,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66234 : Forces 13 101 10 [1,0,7,8,9,0,4,6,0,0,2,3] [] Required := by
  refine priced 10002 [(588,p 0x1964c4a0624e4c831441881cc3162882),(637,p 0x653252812939118c5122082),(50,p 0x194c94a04a4e1cc6122082),(294,p 0x324a5218c60e1882)] ?_
  decide +kernel

theorem step66235 : Forces 13 101 10 [1,0,7,8,0,9,4,6,0,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x1964c4a0624e2d2626414820a31a3082),(303,p 0x653252812938d14a4122082),(227,p 0x32992940d14a40e1882),(682,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step66236 : Forces 13 101 10 [1,0,7,8,0,0,4,6,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step66237 : Forces 13 101 10 [1,0,7,8,0,0,4,6,0,9,2,3] [] Required := by
  refine priced 10001 [(508,p 0xc98940c49c9a241481ca3162882),(429,p 0xc94940949c89a294814a3122082),(391,p 0x4a523cb14a40e1882),(508,p 0xf14a50a1082),(391,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31270 : Forces 13 101 9 [1,0,7,8,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step66232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66233⟩, True.intro⟩, True.intro⟩, step66234⟩, step66235⟩, True.intro⟩, True.intro⟩, step66236⟩, step66237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66238 : Forces 13 101 10 [1,0,7,0,8,0,4,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step66239 : Forces 13 101 10 [1,9,7,0,8,0,4,6,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66240 : Forces 13 101 10 [1,0,7,9,8,0,4,6,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x653252812939118c5122082),(333,p 0x324a521cc60e1882),(667,p 0xa1082)] ?_
  decide +kernel

theorem step66241 : Forces 13 101 10 [1,0,7,0,8,9,4,6,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66242 : Forces 13 101 10 [1,0,7,0,8,0,4,6,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66243 : Forces 13 101 10 [1,0,7,0,8,0,4,6,0,9,2,3] [] Required := by
  refine priced 9999 [(385,p 0xc98940c49c99062911c83162882),(384,p 0xc98940c49c990628f1483162882),(1154,p 0x318c10840a1082),(769,p 0x18c60a1082)] ?_
  decide +kernel

theorem step31271 : Forces 13 101 9 [1,0,7,0,8,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step66238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66239⟩, True.intro⟩, step66240⟩, True.intro⟩, step66241⟩, True.intro⟩, True.intro⟩, step66242⟩, step66243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31272 : Forces 13 101 9 [1,0,7,0,0,8,4,6,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step31273 : Forces 13 101 9 [1,0,7,0,0,0,4,6,8,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x326292314818a3934cf1883162882),(555,p 0x16a50f2c910830e1882),(371,p 0xf2c910830e1882),(185,p 0x14a50a1082)] ?_
  decide +kernel

theorem step31274 : Forces 13 101 9 [1,0,7,0,0,0,4,6,0,8,2,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step14195 : Forces 13 101 8 [1,0,7,0,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step31268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31269⟩, True.intro⟩, step31270⟩, step31271⟩, step31272⟩, True.intro⟩, True.intro⟩, step31273⟩, step31274⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
