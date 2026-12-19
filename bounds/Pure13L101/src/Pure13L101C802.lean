import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31898 : Forces 13 101 9 [1,3,0,5,0,0,0,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step31899 : Forces 13 101 9 [1,3,8,5,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step31900 : Forces 13 101 9 [1,3,0,5,8,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step123842 : Forces 13 101 11 [1,3,0,5,0,8,0,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123843 : Forces 13 101 11 [1,3,10,5,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step123844 : Forces 13 101 11 [1,3,0,5,10,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step197489 : Forces 13 101 12 [1,3,0,5,0,8,10,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step197490 : Forces 13 101 12 [1,3,11,5,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step286883 : Forces 13 101 13 [1,3,0,5,11,8,10,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step286884 : Forces 13 101 13 [1,3,12,5,11,8,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413192 : Forces 13 101 15 [1,3,0,5,11,8,10,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413193 : Forces 13 101 15 [1,3,14,5,11,8,10,12,0,6,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step413194 : Forces 13 101 15 [1,3,0,5,11,8,10,12,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step367167 : Forces 13 101 14 [1,3,0,5,11,8,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step413192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286885 : Forces 13 101 13 [1,3,0,5,11,8,10,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367167
  decide +kernel

theorem step286886 : Forces 13 101 13 [1,3,0,5,11,8,10,0,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step197491 : Forces 13 101 12 [1,3,0,5,11,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step286883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286885⟩, step286886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286887 : Forces 13 101 13 [1,3,0,5,0,8,10,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286888 : Forces 13 101 13 [1,3,12,5,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413195 : Forces 13 101 15 [1,3,0,5,12,8,10,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413196 : Forces 13 101 15 [1,3,14,5,12,8,10,11,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step413197 : Forces 13 101 15 [1,3,0,5,12,8,10,11,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step367168 : Forces 13 101 14 [1,3,0,5,12,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step413195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286889 : Forces 13 101 13 [1,3,0,5,12,8,10,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367168
  decide +kernel

theorem step286890 : Forces 13 101 13 [1,3,0,5,0,8,10,11,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step197492 : Forces 13 101 12 [1,3,0,5,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step286887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286888⟩, True.intro⟩, step286889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286891 : Forces 13 101 13 [1,3,0,5,0,8,10,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286892 : Forces 13 101 13 [1,3,12,5,0,8,10,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step286893 : Forces 13 101 13 [1,3,0,5,12,8,10,0,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step413198 : Forces 13 101 15 [1,3,0,5,0,8,10,12,11,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413199 : Forces 13 101 15 [1,3,14,5,0,8,10,12,11,6,7,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step413200 : Forces 13 101 15 [1,3,0,5,14,8,10,12,11,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step367169 : Forces 13 101 14 [1,3,0,5,0,8,10,12,11,6,7,2] [] Required := by
  refine splitGap ?_ step413198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413199⟩, True.intro⟩, step413200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286894 : Forces 13 101 13 [1,3,0,5,0,8,10,12,11,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367169
  decide +kernel

theorem step197493 : Forces 13 101 12 [1,3,0,5,0,8,10,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step286891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286892⟩, True.intro⟩, step286893⟩, True.intro⟩, True.intro⟩, step286894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123845 : Forces 13 101 11 [1,3,0,5,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step197489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197490⟩, True.intro⟩, step197491⟩, True.intro⟩, True.intro⟩, step197492⟩, step197493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197494 : Forces 13 101 12 [1,3,0,5,0,8,0,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197495 : Forces 13 101 12 [1,3,11,5,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step286895 : Forces 13 101 13 [1,3,0,5,11,8,0,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step286896 : Forces 13 101 13 [1,3,12,5,11,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413201 : Forces 13 101 15 [1,3,0,5,11,8,12,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413202 : Forces 13 101 15 [1,3,14,5,11,8,12,10,0,6,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step413203 : Forces 13 101 15 [1,3,0,5,11,8,12,10,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step367170 : Forces 13 101 14 [1,3,0,5,11,8,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step413201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286897 : Forces 13 101 13 [1,3,0,5,11,8,12,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367170
  decide +kernel

theorem step413204 : Forces 13 101 15 [1,3,0,5,11,8,0,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413205 : Forces 13 101 15 [1,3,14,5,11,8,0,10,12,6,7,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413206 : Forces 13 101 15 [1,3,0,5,11,8,14,10,12,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step367171 : Forces 13 101 14 [1,3,0,5,11,8,0,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step413204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286898 : Forces 13 101 13 [1,3,0,5,11,8,0,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367171
  decide +kernel

theorem step197496 : Forces 13 101 12 [1,3,0,5,11,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step286895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286897⟩, True.intro⟩, step286898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286899 : Forces 13 101 13 [1,3,0,5,0,8,11,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286900 : Forces 13 101 13 [1,3,12,5,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413207 : Forces 13 101 15 [1,3,0,5,12,8,11,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413208 : Forces 13 101 15 [1,3,14,5,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step413209 : Forces 13 101 15 [1,3,0,5,12,8,11,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step367172 : Forces 13 101 14 [1,3,0,5,12,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step413207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286901 : Forces 13 101 13 [1,3,0,5,12,8,11,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367172
  decide +kernel

theorem step413210 : Forces 13 101 15 [1,3,0,5,0,8,11,10,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413211 : Forces 13 101 15 [1,3,14,5,0,8,11,10,12,6,7,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413212 : Forces 13 101 15 [1,3,0,5,14,8,11,10,12,6,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step367173 : Forces 13 101 14 [1,3,0,5,0,8,11,10,12,6,7,2] [] Required := by
  refine splitGap ?_ step413210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413211⟩, True.intro⟩, step413212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286902 : Forces 13 101 13 [1,3,0,5,0,8,11,10,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367173
  decide +kernel

theorem step197497 : Forces 13 101 12 [1,3,0,5,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step286899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286900⟩, True.intro⟩, step286901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286903 : Forces 13 101 13 [1,3,0,5,0,8,0,10,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286904 : Forces 13 101 13 [1,3,12,5,0,8,0,10,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step286905 : Forces 13 101 13 [1,3,0,5,12,8,0,10,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step413213 : Forces 13 101 15 [1,3,0,5,0,8,12,10,11,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413214 : Forces 13 101 15 [1,3,14,5,0,8,12,10,11,6,7,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step413215 : Forces 13 101 15 [1,3,0,5,14,8,12,10,11,6,7,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step367174 : Forces 13 101 14 [1,3,0,5,0,8,12,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step413213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413214⟩, True.intro⟩, step413215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286906 : Forces 13 101 13 [1,3,0,5,0,8,12,10,11,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367174
  decide +kernel

theorem step197498 : Forces 13 101 12 [1,3,0,5,0,8,0,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step286903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286904⟩, True.intro⟩, step286905⟩, True.intro⟩, step286906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123846 : Forces 13 101 11 [1,3,0,5,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step197494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197495⟩, True.intro⟩, step197496⟩, True.intro⟩, step197497⟩, True.intro⟩, step197498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197499 : Forces 13 101 12 [1,3,0,5,0,8,0,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197500 : Forces 13 101 12 [1,3,11,5,0,8,0,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step197501 : Forces 13 101 12 [1,3,0,5,11,8,0,0,10,6,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step286907 : Forces 13 101 13 [1,3,0,5,0,8,11,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286908 : Forces 13 101 13 [1,3,12,5,0,8,11,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step286909 : Forces 13 101 13 [1,3,0,5,12,8,11,0,10,6,7,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step286910 : Forces 13 101 13 [1,3,0,5,0,8,11,12,10,6,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197502 : Forces 13 101 12 [1,3,0,5,0,8,11,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step286907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286908⟩, True.intro⟩, step286909⟩, True.intro⟩, True.intro⟩, step286910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286911 : Forces 13 101 13 [1,3,0,5,0,8,0,11,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286912 : Forces 13 101 13 [1,3,12,5,0,8,0,11,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step286913 : Forces 13 101 13 [1,3,0,5,12,8,0,11,10,6,7,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step286914 : Forces 13 101 13 [1,3,0,5,0,8,12,11,10,6,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197503 : Forces 13 101 12 [1,3,0,5,0,8,0,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step286911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286912⟩, True.intro⟩, step286913⟩, True.intro⟩, step286914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123847 : Forces 13 101 11 [1,3,0,5,0,8,0,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step197499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197500⟩, True.intro⟩, step197501⟩, True.intro⟩, step197502⟩, step197503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67740 : Forces 13 101 10 [1,3,0,5,0,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step123842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123843⟩, True.intro⟩, step123844⟩, True.intro⟩, step123845⟩, step123846⟩, step123847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31901 : Forces 13 101 9 [1,3,0,5,0,8,0,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step67740
  decide +kernel

theorem step123848 : Forces 13 101 11 [1,3,0,5,0,0,8,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123849 : Forces 13 101 11 [1,3,10,5,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step123850 : Forces 13 101 11 [1,3,0,5,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step197504 : Forces 13 101 12 [1,3,0,5,0,10,8,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step197505 : Forces 13 101 12 [1,3,11,5,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step286915 : Forces 13 101 13 [1,3,0,5,11,10,8,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step286916 : Forces 13 101 13 [1,3,12,5,11,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413216 : Forces 13 101 15 [1,3,0,5,11,10,8,12,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413217 : Forces 13 101 15 [1,3,14,5,11,10,8,12,0,6,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step413218 : Forces 13 101 15 [1,3,0,5,11,10,8,12,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step367175 : Forces 13 101 14 [1,3,0,5,11,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step413216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286917 : Forces 13 101 13 [1,3,0,5,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367175
  decide +kernel

theorem step286918 : Forces 13 101 13 [1,3,0,5,11,10,8,0,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step197506 : Forces 13 101 12 [1,3,0,5,11,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step286915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286917⟩, step286918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286919 : Forces 13 101 13 [1,3,0,5,0,10,8,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286920 : Forces 13 101 13 [1,3,12,5,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413219 : Forces 13 101 15 [1,3,0,5,12,10,8,11,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413220 : Forces 13 101 15 [1,3,14,5,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step413221 : Forces 13 101 15 [1,3,0,5,12,10,8,11,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step367176 : Forces 13 101 14 [1,3,0,5,12,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step413219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286921 : Forces 13 101 13 [1,3,0,5,12,10,8,11,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367176
  decide +kernel

theorem step286922 : Forces 13 101 13 [1,3,0,5,0,10,8,11,12,6,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step197507 : Forces 13 101 12 [1,3,0,5,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step286919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286920⟩, True.intro⟩, step286921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286923 : Forces 13 101 13 [1,3,0,5,0,10,8,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286924 : Forces 13 101 13 [1,3,12,5,0,10,8,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step286925 : Forces 13 101 13 [1,3,0,5,12,10,8,0,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step413222 : Forces 13 101 15 [1,3,0,5,0,10,8,12,11,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413223 : Forces 13 101 15 [1,3,14,5,0,10,8,12,11,6,7,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step413224 : Forces 13 101 15 [1,3,0,5,14,10,8,12,11,6,7,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step367177 : Forces 13 101 14 [1,3,0,5,0,10,8,12,11,6,7,2] [] Required := by
  refine splitGap ?_ step413222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413223⟩, True.intro⟩, step413224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286926 : Forces 13 101 13 [1,3,0,5,0,10,8,12,11,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367177
  decide +kernel

theorem step197508 : Forces 13 101 12 [1,3,0,5,0,10,8,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step286923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286924⟩, True.intro⟩, step286925⟩, True.intro⟩, True.intro⟩, step286926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123851 : Forces 13 101 11 [1,3,0,5,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step197504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197505⟩, True.intro⟩, step197506⟩, True.intro⟩, True.intro⟩, step197507⟩, step197508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197509 : Forces 13 101 12 [1,3,0,5,0,0,8,10,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step197510 : Forces 13 101 12 [1,3,11,5,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step286927 : Forces 13 101 13 [1,3,0,5,11,0,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286928 : Forces 13 101 13 [1,3,12,5,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413225 : Forces 13 101 15 [1,3,0,5,11,12,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413226 : Forces 13 101 15 [1,3,14,5,11,12,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413227 : Forces 13 101 15 [1,3,0,5,11,12,8,10,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step367178 : Forces 13 101 14 [1,3,0,5,11,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step413225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286929 : Forces 13 101 13 [1,3,0,5,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367178
  decide +kernel

theorem step286930 : Forces 13 101 13 [1,3,0,5,11,0,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197511 : Forces 13 101 12 [1,3,0,5,11,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step286927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286928⟩, True.intro⟩, True.intro⟩, step286929⟩, True.intro⟩, True.intro⟩, step286930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286931 : Forces 13 101 13 [1,3,0,5,0,11,8,10,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286932 : Forces 13 101 13 [1,3,12,5,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413228 : Forces 13 101 15 [1,3,0,5,12,11,8,10,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413229 : Forces 13 101 15 [1,3,14,5,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413230 : Forces 13 101 15 [1,3,0,5,12,11,8,10,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step367179 : Forces 13 101 14 [1,3,0,5,12,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step413228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286933 : Forces 13 101 13 [1,3,0,5,12,11,8,10,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367179
  decide +kernel

theorem step286934 : Forces 13 101 13 [1,3,0,5,0,11,8,10,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197512 : Forces 13 101 12 [1,3,0,5,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step286931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286932⟩, True.intro⟩, step286933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286935 : Forces 13 101 13 [1,3,0,5,0,0,8,10,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step286936 : Forces 13 101 13 [1,3,12,5,0,0,8,10,11,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step286937 : Forces 13 101 13 [1,3,0,5,12,0,8,10,11,6,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step286938 : Forces 13 101 13 [1,3,0,5,0,12,8,10,11,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step197513 : Forces 13 101 12 [1,3,0,5,0,0,8,10,11,6,7,2] [] Required := by
  refine splitGap ?_ step286935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286936⟩, True.intro⟩, step286937⟩, step286938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123852 : Forces 13 101 11 [1,3,0,5,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step197509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197510⟩, True.intro⟩, step197511⟩, step197512⟩, True.intro⟩, True.intro⟩, step197513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197514 : Forces 13 101 12 [1,3,0,5,0,0,8,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197515 : Forces 13 101 12 [1,3,11,5,0,0,8,0,10,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step197516 : Forces 13 101 12 [1,3,0,5,11,0,8,0,10,6,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step286939 : Forces 13 101 13 [1,3,0,5,0,11,8,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286940 : Forces 13 101 13 [1,3,12,5,0,11,8,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step286941 : Forces 13 101 13 [1,3,0,5,12,11,8,0,10,6,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step413231 : Forces 13 101 15 [1,3,0,5,0,11,8,12,10,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413232 : Forces 13 101 15 [1,3,14,5,0,11,8,12,10,6,7,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step413233 : Forces 13 101 15 [1,3,0,5,14,11,8,12,10,6,7,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step367180 : Forces 13 101 14 [1,3,0,5,0,11,8,12,10,6,7,2] [] Required := by
  refine splitGap ?_ step413231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413232⟩, True.intro⟩, step413233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286942 : Forces 13 101 13 [1,3,0,5,0,11,8,12,10,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367180
  decide +kernel

theorem step197517 : Forces 13 101 12 [1,3,0,5,0,11,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step286939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286940⟩, True.intro⟩, step286941⟩, True.intro⟩, True.intro⟩, step286942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286943 : Forces 13 101 13 [1,3,0,5,0,0,8,11,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step286944 : Forces 13 101 13 [1,3,12,5,0,0,8,11,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413234 : Forces 13 101 15 [1,3,0,5,12,0,8,11,10,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413235 : Forces 13 101 15 [1,3,14,5,12,0,8,11,10,6,7,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step413236 : Forces 13 101 15 [1,3,0,5,12,14,8,11,10,6,7,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step367181 : Forces 13 101 14 [1,3,0,5,12,0,8,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step413234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413235⟩, True.intro⟩, True.intro⟩, step413236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286945 : Forces 13 101 13 [1,3,0,5,12,0,8,11,10,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367181
  decide +kernel

theorem step286946 : Forces 13 101 13 [1,3,0,5,0,12,8,11,10,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step197518 : Forces 13 101 12 [1,3,0,5,0,0,8,11,10,6,7,2] [] Required := by
  refine splitGap ?_ step286943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286944⟩, True.intro⟩, step286945⟩, step286946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123853 : Forces 13 101 11 [1,3,0,5,0,0,8,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step197514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197515⟩, True.intro⟩, step197516⟩, step197517⟩, True.intro⟩, step197518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67741 : Forces 13 101 10 [1,3,0,5,0,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step123848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123849⟩, True.intro⟩, step123850⟩, step123851⟩, True.intro⟩, step123852⟩, step123853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31902 : Forces 13 101 9 [1,3,0,5,0,0,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step67741
  decide +kernel

theorem step123854 : Forces 13 101 11 [1,3,0,5,0,0,0,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step123855 : Forces 13 101 11 [1,3,10,5,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step123856 : Forces 13 101 11 [1,3,0,5,10,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step197519 : Forces 13 101 12 [1,3,0,5,0,10,0,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197520 : Forces 13 101 12 [1,3,11,5,0,10,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step286947 : Forces 13 101 13 [1,3,0,5,11,10,0,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step286948 : Forces 13 101 13 [1,3,12,5,11,10,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413237 : Forces 13 101 15 [1,3,0,5,11,10,12,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413238 : Forces 13 101 15 [1,3,14,5,11,10,12,8,0,6,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step413239 : Forces 13 101 15 [1,3,0,5,11,10,12,8,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step367182 : Forces 13 101 14 [1,3,0,5,11,10,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step413237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286949 : Forces 13 101 13 [1,3,0,5,11,10,12,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367182
  decide +kernel

theorem step286950 : Forces 13 101 13 [1,3,0,5,11,10,0,8,12,6,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step197521 : Forces 13 101 12 [1,3,0,5,11,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step286947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286949⟩, True.intro⟩, step286950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286951 : Forces 13 101 13 [1,3,0,5,0,10,11,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286952 : Forces 13 101 13 [1,3,12,5,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413240 : Forces 13 101 15 [1,3,0,5,12,10,11,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413241 : Forces 13 101 15 [1,3,14,5,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step413242 : Forces 13 101 15 [1,3,0,5,12,10,11,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step367183 : Forces 13 101 14 [1,3,0,5,12,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step413240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286953 : Forces 13 101 13 [1,3,0,5,12,10,11,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367183
  decide +kernel

theorem step413243 : Forces 13 101 15 [1,3,0,5,0,10,11,8,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413244 : Forces 13 101 15 [1,3,14,5,0,10,11,8,12,6,7,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413245 : Forces 13 101 15 [1,3,0,5,14,10,11,8,12,6,7,2] [] Required := by
  refine collision 4 7 7 12 35 ?_
  decide +kernel

theorem step367184 : Forces 13 101 14 [1,3,0,5,0,10,11,8,12,6,7,2] [] Required := by
  refine splitGap ?_ step413243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413244⟩, True.intro⟩, step413245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286954 : Forces 13 101 13 [1,3,0,5,0,10,11,8,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367184
  decide +kernel

theorem step197522 : Forces 13 101 12 [1,3,0,5,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step286951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286952⟩, True.intro⟩, step286953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197523 : Forces 13 101 12 [1,3,0,5,0,10,0,8,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step123857 : Forces 13 101 11 [1,3,0,5,0,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step197519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197520⟩, True.intro⟩, step197521⟩, True.intro⟩, step197522⟩, True.intro⟩, step197523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197524 : Forces 13 101 12 [1,3,0,5,0,0,10,8,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step197525 : Forces 13 101 12 [1,3,11,5,0,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step286955 : Forces 13 101 13 [1,3,0,5,11,0,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286956 : Forces 13 101 13 [1,3,12,5,11,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413246 : Forces 13 101 15 [1,3,0,5,11,12,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413247 : Forces 13 101 15 [1,3,14,5,11,12,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413248 : Forces 13 101 15 [1,3,0,5,11,12,10,8,14,6,7,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step367185 : Forces 13 101 14 [1,3,0,5,11,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step413246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286957 : Forces 13 101 13 [1,3,0,5,11,12,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367185
  decide +kernel

theorem step286958 : Forces 13 101 13 [1,3,0,5,11,0,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197526 : Forces 13 101 12 [1,3,0,5,11,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step286955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286956⟩, True.intro⟩, True.intro⟩, step286957⟩, True.intro⟩, True.intro⟩, step286958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286959 : Forces 13 101 13 [1,3,0,5,0,11,10,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286960 : Forces 13 101 13 [1,3,12,5,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413249 : Forces 13 101 15 [1,3,0,5,12,11,10,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413250 : Forces 13 101 15 [1,3,14,5,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step413251 : Forces 13 101 15 [1,3,0,5,12,11,10,8,14,6,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step367186 : Forces 13 101 14 [1,3,0,5,12,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step413249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286961 : Forces 13 101 13 [1,3,0,5,12,11,10,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step367186
  decide +kernel

theorem step286962 : Forces 13 101 13 [1,3,0,5,0,11,10,8,12,6,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197527 : Forces 13 101 12 [1,3,0,5,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step286959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286960⟩, True.intro⟩, step286961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197528 : Forces 13 101 12 [1,3,0,5,0,0,10,8,11,6,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step123858 : Forces 13 101 11 [1,3,0,5,0,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step197524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197525⟩, True.intro⟩, step197526⟩, step197527⟩, True.intro⟩, True.intro⟩, step197528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123859 : Forces 13 101 11 [1,3,0,5,0,0,0,8,10,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step67742 : Forces 13 101 10 [1,3,0,5,0,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step123854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123855⟩, True.intro⟩, step123856⟩, step123857⟩, step123858⟩, True.intro⟩, step123859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31903 : Forces 13 101 9 [1,3,0,5,0,0,0,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step67742
  decide +kernel

theorem step31904 : Forces 13 101 9 [1,3,0,5,0,0,0,0,8,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14378 : Forces 13 101 8 [1,3,0,5,0,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step31898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31899⟩, True.intro⟩, step31900⟩, step31901⟩, step31902⟩, step31903⟩, step31904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14379 : Forces 13 101 8 [1,3,0,5,0,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step14380 : Forces 13 101 8 [1,3,7,5,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step67743 : Forces 13 101 10 [1,3,0,5,7,0,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step67744 : Forces 13 101 10 [1,3,9,5,7,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step123860 : Forces 13 101 11 [1,3,0,5,7,9,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step123861 : Forces 13 101 11 [1,3,10,5,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step197529 : Forces 13 101 12 [1,3,0,5,7,9,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step197530 : Forces 13 101 12 [1,3,11,5,7,9,10,0,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step197531 : Forces 13 101 12 [1,3,0,5,7,9,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step367187 : Forces 13 101 14 [1,3,0,5,7,9,10,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367188 : Forces 13 101 14 [1,3,13,5,7,9,10,0,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step413252 : Forces 13 101 15 [1,3,0,5,7,9,10,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413253 : Forces 13 101 15 [1,3,14,5,7,9,10,13,11,0,6,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step413254 : Forces 13 101 15 [1,3,0,5,7,9,10,13,11,14,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step367189 : Forces 13 101 14 [1,3,0,5,7,9,10,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step413252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367190 : Forces 13 101 14 [1,3,0,5,7,9,10,0,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step286963 : Forces 13 101 13 [1,3,0,5,7,9,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step367187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367189⟩, True.intro⟩, step367190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197532 : Forces 13 101 12 [1,3,0,5,7,9,10,0,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286963
  decide +kernel

theorem step197533 : Forces 13 101 12 [1,3,0,5,7,9,10,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123862 : Forces 13 101 11 [1,3,0,5,7,9,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step197529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197531⟩, step197532⟩, step197533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197534 : Forces 13 101 12 [1,3,0,5,7,9,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197535 : Forces 13 101 12 [1,3,11,5,7,9,0,10,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step197536 : Forces 13 101 12 [1,3,0,5,7,9,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step197537 : Forces 13 101 12 [1,3,0,5,7,9,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step367191 : Forces 13 101 14 [1,3,0,5,7,9,0,10,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step367192 : Forces 13 101 14 [1,3,13,5,7,9,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step413255 : Forces 13 101 15 [1,3,0,5,7,9,13,10,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413256 : Forces 13 101 15 [1,3,14,5,7,9,13,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step436171 : Forces 13 101 16 [1,3,0,5,7,9,13,10,14,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step436172 : Forces 13 101 16 [1,3,15,5,7,9,13,10,14,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step413257 : Forces 13 101 15 [1,3,0,5,7,9,13,10,14,11,6,2] [] Required := by
  refine splitGap ?_ step436171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367193 : Forces 13 101 14 [1,3,0,5,7,9,13,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step413255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413258 : Forces 13 101 15 [1,3,0,5,7,9,0,10,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413259 : Forces 13 101 15 [1,3,14,5,7,9,0,10,13,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413260 : Forces 13 101 15 [1,3,0,5,7,9,14,10,13,11,6,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step367194 : Forces 13 101 14 [1,3,0,5,7,9,0,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step413258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286964 : Forces 13 101 13 [1,3,0,5,7,9,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step367191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367193⟩, True.intro⟩, step367194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197538 : Forces 13 101 12 [1,3,0,5,7,9,0,10,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step286964
  decide +kernel

theorem step123863 : Forces 13 101 11 [1,3,0,5,7,9,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step197534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197536⟩, True.intro⟩, step197537⟩, step197538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197539 : Forces 13 101 12 [1,3,0,5,7,9,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197540 : Forces 13 101 12 [1,3,11,5,7,9,0,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step367195 : Forces 13 101 14 [1,3,0,5,7,9,11,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367196 : Forces 13 101 14 [1,3,13,5,7,9,11,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step413261 : Forces 13 101 15 [1,3,0,5,7,9,11,13,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413262 : Forces 13 101 15 [1,3,14,5,7,9,11,13,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step413263 : Forces 13 101 15 [1,3,0,5,7,9,11,13,10,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step367197 : Forces 13 101 14 [1,3,0,5,7,9,11,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step413261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367198 : Forces 13 101 14 [1,3,0,5,7,9,11,0,10,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step286965 : Forces 13 101 13 [1,3,0,5,7,9,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step367195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367197⟩, True.intro⟩, step367198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197541 : Forces 13 101 12 [1,3,0,5,7,9,11,0,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286965
  decide +kernel

theorem step197542 : Forces 13 101 12 [1,3,0,5,7,9,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step197543 : Forces 13 101 12 [1,3,0,5,7,9,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step123864 : Forces 13 101 11 [1,3,0,5,7,9,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step197539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197541⟩, step197542⟩, True.intro⟩, step197543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123865 : Forces 13 101 11 [1,3,0,5,7,9,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step67745 : Forces 13 101 10 [1,3,0,5,7,9,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step123860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123862⟩, step123863⟩, step123864⟩, step123865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123866 : Forces 13 101 11 [1,3,0,5,7,0,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123867 : Forces 13 101 11 [1,3,10,5,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step197544 : Forces 13 101 12 [1,3,0,5,7,10,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step197545 : Forces 13 101 12 [1,3,11,5,7,10,9,0,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step367199 : Forces 13 101 14 [1,3,0,5,7,10,9,11,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step367200 : Forces 13 101 14 [1,3,13,5,7,10,9,11,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step413264 : Forces 13 101 15 [1,3,0,5,7,10,9,11,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413265 : Forces 13 101 15 [1,3,14,5,7,10,9,11,13,0,6,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step413266 : Forces 13 101 15 [1,3,0,5,7,10,9,11,13,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step367201 : Forces 13 101 14 [1,3,0,5,7,10,9,11,13,0,6,2] [] Required := by
  refine splitGap ?_ step413264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367202 : Forces 13 101 14 [1,3,0,5,7,10,9,11,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step286966 : Forces 13 101 13 [1,3,0,5,7,10,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step367199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367201⟩, step367202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197546 : Forces 13 101 12 [1,3,0,5,7,10,9,11,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286966
  decide +kernel

theorem step367203 : Forces 13 101 14 [1,3,0,5,7,10,9,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367204 : Forces 13 101 14 [1,3,13,5,7,10,9,0,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step367205 : Forces 13 101 14 [1,3,0,5,7,10,9,13,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step367206 : Forces 13 101 14 [1,3,0,5,7,10,9,0,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step286967 : Forces 13 101 13 [1,3,0,5,7,10,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step367203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367205⟩, True.intro⟩, step367206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197547 : Forces 13 101 12 [1,3,0,5,7,10,9,0,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286967
  decide +kernel

theorem step197548 : Forces 13 101 12 [1,3,0,5,7,10,9,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123868 : Forces 13 101 11 [1,3,0,5,7,10,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step197544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197546⟩, step197547⟩, step197548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197549 : Forces 13 101 12 [1,3,0,5,7,0,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197550 : Forces 13 101 12 [1,3,11,5,7,0,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step367207 : Forces 13 101 14 [1,3,0,5,7,11,9,10,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step367208 : Forces 13 101 14 [1,3,13,5,7,11,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step367209 : Forces 13 101 14 [1,3,0,5,7,11,9,10,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step367210 : Forces 13 101 14 [1,3,0,5,7,11,9,10,0,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step286968 : Forces 13 101 13 [1,3,0,5,7,11,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step367207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367209⟩, step367210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197551 : Forces 13 101 12 [1,3,0,5,7,11,9,10,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286968
  decide +kernel

theorem step367211 : Forces 13 101 14 [1,3,0,5,7,0,9,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367212 : Forces 13 101 14 [1,3,13,5,7,0,9,10,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step413267 : Forces 13 101 15 [1,3,0,5,7,13,9,10,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413268 : Forces 13 101 15 [1,3,14,5,7,13,9,10,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step413269 : Forces 13 101 15 [1,3,0,5,7,13,9,10,11,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step367213 : Forces 13 101 14 [1,3,0,5,7,13,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step413267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367214 : Forces 13 101 14 [1,3,0,5,7,0,9,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step286969 : Forces 13 101 13 [1,3,0,5,7,0,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step367211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367212⟩, True.intro⟩, True.intro⟩, step367213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197552 : Forces 13 101 12 [1,3,0,5,7,0,9,10,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286969
  decide +kernel

theorem step197553 : Forces 13 101 12 [1,3,0,5,7,0,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step123869 : Forces 13 101 11 [1,3,0,5,7,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step197549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197550⟩, True.intro⟩, True.intro⟩, step197551⟩, True.intro⟩, True.intro⟩, step197552⟩, step197553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197554 : Forces 13 101 12 [1,3,0,5,7,0,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197555 : Forces 13 101 12 [1,3,11,5,7,0,9,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step367215 : Forces 13 101 14 [1,3,0,5,7,11,9,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367216 : Forces 13 101 14 [1,3,13,5,7,11,9,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step367217 : Forces 13 101 14 [1,3,0,5,7,11,9,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step367218 : Forces 13 101 14 [1,3,0,5,7,11,9,0,10,13,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step286970 : Forces 13 101 13 [1,3,0,5,7,11,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step367215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367217⟩, True.intro⟩, step367218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197556 : Forces 13 101 12 [1,3,0,5,7,11,9,0,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286970
  decide +kernel

theorem step367219 : Forces 13 101 14 [1,3,0,5,7,0,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367220 : Forces 13 101 14 [1,3,13,5,7,0,9,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step367221 : Forces 13 101 14 [1,3,0,5,7,13,9,11,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step367222 : Forces 13 101 14 [1,3,0,5,7,0,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step286971 : Forces 13 101 13 [1,3,0,5,7,0,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step367219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367220⟩, True.intro⟩, True.intro⟩, step367221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197557 : Forces 13 101 12 [1,3,0,5,7,0,9,11,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286971
  decide +kernel

theorem step367223 : Forces 13 101 14 [1,3,0,5,7,0,9,0,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367224 : Forces 13 101 14 [1,3,13,5,7,0,9,0,10,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367225 : Forces 13 101 14 [1,3,0,5,7,13,9,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step413270 : Forces 13 101 15 [1,3,0,5,7,0,9,13,10,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413271 : Forces 13 101 15 [1,3,14,5,7,0,9,13,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413272 : Forces 13 101 15 [1,3,0,5,7,14,9,13,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step367226 : Forces 13 101 14 [1,3,0,5,7,0,9,13,10,11,6,2] [] Required := by
  refine splitGap ?_ step413270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413271⟩, True.intro⟩, True.intro⟩, step413272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286972 : Forces 13 101 13 [1,3,0,5,7,0,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step367223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367224⟩, True.intro⟩, True.intro⟩, step367225⟩, True.intro⟩, step367226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197558 : Forces 13 101 12 [1,3,0,5,7,0,9,0,10,11,6,2] [] Required := by
  refine advance 3 5 ?_ step286972
  decide +kernel

theorem step123870 : Forces 13 101 11 [1,3,0,5,7,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step197554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197555⟩, True.intro⟩, True.intro⟩, step197556⟩, True.intro⟩, step197557⟩, True.intro⟩, step197558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197559 : Forces 13 101 12 [1,3,0,5,7,0,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197560 : Forces 13 101 12 [1,3,11,5,7,0,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197561 : Forces 13 101 12 [1,3,0,5,7,11,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step367227 : Forces 13 101 14 [1,3,0,5,7,0,9,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367228 : Forces 13 101 14 [1,3,13,5,7,0,9,11,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367229 : Forces 13 101 14 [1,3,0,5,7,13,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step413273 : Forces 13 101 15 [1,3,0,5,7,0,9,11,13,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413274 : Forces 13 101 15 [1,3,14,5,7,0,9,11,13,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413275 : Forces 13 101 15 [1,3,0,5,7,14,9,11,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step367230 : Forces 13 101 14 [1,3,0,5,7,0,9,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step413273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413274⟩, True.intro⟩, True.intro⟩, step413275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286973 : Forces 13 101 13 [1,3,0,5,7,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step367227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367228⟩, True.intro⟩, True.intro⟩, step367229⟩, True.intro⟩, True.intro⟩, step367230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197562 : Forces 13 101 12 [1,3,0,5,7,0,9,11,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step286973
  decide +kernel

theorem step367231 : Forces 13 101 14 [1,3,0,5,7,0,9,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367232 : Forces 13 101 14 [1,3,13,5,7,0,9,0,11,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367233 : Forces 13 101 14 [1,3,0,5,7,13,9,0,11,10,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step413276 : Forces 13 101 15 [1,3,0,5,7,0,9,13,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413277 : Forces 13 101 15 [1,3,14,5,7,0,9,13,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413278 : Forces 13 101 15 [1,3,0,5,7,14,9,13,11,10,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step367234 : Forces 13 101 14 [1,3,0,5,7,0,9,13,11,10,6,2] [] Required := by
  refine splitGap ?_ step413276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413277⟩, True.intro⟩, True.intro⟩, step413278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286974 : Forces 13 101 13 [1,3,0,5,7,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step367231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367232⟩, True.intro⟩, True.intro⟩, step367233⟩, True.intro⟩, step367234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197563 : Forces 13 101 12 [1,3,0,5,7,0,9,0,11,10,6,2] [] Required := by
  refine advance 3 5 ?_ step286974
  decide +kernel

theorem step123871 : Forces 13 101 11 [1,3,0,5,7,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step197559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197560⟩, True.intro⟩, True.intro⟩, step197561⟩, True.intro⟩, step197562⟩, step197563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67746 : Forces 13 101 10 [1,3,0,5,7,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step123866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123867⟩, True.intro⟩, True.intro⟩, step123868⟩, True.intro⟩, step123869⟩, step123870⟩, step123871⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
