import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64923 : Forces 13 101 10 [1,6,0,8,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step64924 : Forces 13 101 10 [1,6,9,8,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step119465 : Forces 13 101 11 [1,6,0,8,4,9,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step119466 : Forces 13 101 11 [1,6,10,8,4,9,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step190071 : Forces 13 101 12 [1,6,0,8,4,9,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190072 : Forces 13 101 12 [1,6,11,8,4,9,10,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step190073 : Forces 13 101 12 [1,6,0,8,4,9,10,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step410700 : Forces 13 101 15 [1,6,0,8,4,9,10,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step410701 : Forces 13 101 15 [1,6,14,8,4,9,10,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step435191 : Forces 13 101 16 [1,6,0,8,4,9,10,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435192 : Forces 13 101 16 [1,6,15,8,4,9,10,14,11,0,2,3] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step435193 : Forces 13 101 16 [1,6,0,8,4,9,10,14,11,15,2,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step410702 : Forces 13 101 15 [1,6,0,8,4,9,10,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step435191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410703 : Forces 13 101 15 [1,6,0,8,4,9,10,0,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362258 : Forces 13 101 14 [1,6,0,8,4,9,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step410700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410702⟩, True.intro⟩, step410703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277829 : Forces 13 101 13 [1,6,0,8,4,9,10,0,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362258
  decide +kernel

theorem step190074 : Forces 13 101 12 [1,6,0,8,4,9,10,0,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277829
  decide +kernel

theorem step190075 : Forces 13 101 12 [1,6,0,8,4,9,10,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119467 : Forces 13 101 11 [1,6,0,8,4,9,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190073⟩, step190074⟩, step190075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190076 : Forces 13 101 12 [1,6,0,8,4,9,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190077 : Forces 13 101 12 [1,6,11,8,4,9,0,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step190078 : Forces 13 101 12 [1,6,0,8,4,9,11,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step190079 : Forces 13 101 12 [1,6,0,8,4,9,0,10,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step190080 : Forces 13 101 12 [1,6,0,8,4,9,0,10,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119468 : Forces 13 101 11 [1,6,0,8,4,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190078⟩, True.intro⟩, step190079⟩, step190080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190081 : Forces 13 101 12 [1,6,0,8,4,9,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step190082 : Forces 13 101 12 [1,6,11,8,4,9,0,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step410704 : Forces 13 101 15 [1,6,0,8,4,9,11,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step410705 : Forces 13 101 15 [1,6,14,8,4,9,11,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step410706 : Forces 13 101 15 [1,6,0,8,4,9,11,14,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step410707 : Forces 13 101 15 [1,6,0,8,4,9,11,0,10,14,2,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step362259 : Forces 13 101 14 [1,6,0,8,4,9,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step410704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410706⟩, True.intro⟩, step410707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277830 : Forces 13 101 13 [1,6,0,8,4,9,11,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362259
  decide +kernel

theorem step190083 : Forces 13 101 12 [1,6,0,8,4,9,11,0,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277830
  decide +kernel

theorem step190084 : Forces 13 101 12 [1,6,0,8,4,9,0,11,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step190085 : Forces 13 101 12 [1,6,0,8,4,9,0,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119469 : Forces 13 101 11 [1,6,0,8,4,9,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190083⟩, step190084⟩, True.intro⟩, step190085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119470 : Forces 13 101 11 [1,6,0,8,4,9,0,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64925 : Forces 13 101 10 [1,6,0,8,4,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119467⟩, step119468⟩, step119469⟩, step119470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119471 : Forces 13 101 11 [1,6,0,8,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step119472 : Forces 13 101 11 [1,6,10,8,4,0,9,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step190086 : Forces 13 101 12 [1,6,0,8,4,10,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190087 : Forces 13 101 12 [1,6,11,8,4,10,9,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step362260 : Forces 13 101 14 [1,6,0,8,4,10,9,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362261 : Forces 13 101 14 [1,6,13,8,4,10,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step435194 : Forces 13 101 16 [1,6,0,8,4,10,9,11,13,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435195 : Forces 13 101 16 [1,6,15,8,4,10,9,11,13,0,2,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step435196 : Forces 13 101 16 [1,6,0,8,4,10,9,11,13,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410708 : Forces 13 101 15 [1,6,0,8,4,10,9,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step435194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362262 : Forces 13 101 14 [1,6,0,8,4,10,9,11,13,0,2,3] [] Required := by
  refine advance 4 6 ?_ step410708
  decide +kernel

theorem step445570 : Forces 13 101 17 [1,6,0,8,4,10,9,11,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445571 : Forces 13 101 17 [1,6,16,8,4,10,9,11,0,13,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step445572 : Forces 13 101 17 [1,6,0,8,4,10,9,11,16,13,2,3] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step435197 : Forces 13 101 16 [1,6,0,8,4,10,9,11,0,13,2,3] [] Required := by
  refine splitGap ?_ step445570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410709 : Forces 13 101 15 [1,6,0,8,4,10,9,11,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435197
  decide +kernel

theorem step362263 : Forces 13 101 14 [1,6,0,8,4,10,9,11,0,13,2,3] [] Required := by
  refine advance 4 6 ?_ step410709
  decide +kernel

theorem step277831 : Forces 13 101 13 [1,6,0,8,4,10,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362262⟩, step362263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190088 : Forces 13 101 12 [1,6,0,8,4,10,9,11,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277831
  decide +kernel

theorem step362264 : Forces 13 101 14 [1,6,0,8,4,10,9,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362265 : Forces 13 101 14 [1,6,13,8,4,10,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step362266 : Forces 13 101 14 [1,6,0,8,4,10,9,13,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step445573 : Forces 13 101 17 [1,6,0,8,4,10,9,0,11,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step445574 : Forces 13 101 17 [1,6,16,8,4,10,9,0,11,13,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step449515 : Forces 13 101 18 [1,6,0,8,4,10,9,16,11,13,2,3] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449516 : Forces 13 101 18 [1,6,17,8,4,10,9,16,11,13,2,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step445575 : Forces 13 101 17 [1,6,0,8,4,10,9,16,11,13,2,3] [] Required := by
  refine splitGap ?_ step449515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435198 : Forces 13 101 16 [1,6,0,8,4,10,9,0,11,13,2,3] [] Required := by
  refine splitGap ?_ step445573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410710 : Forces 13 101 15 [1,6,0,8,4,10,9,0,11,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435198
  decide +kernel

theorem step362267 : Forces 13 101 14 [1,6,0,8,4,10,9,0,11,13,2,3] [] Required := by
  refine advance 4 6 ?_ step410710
  decide +kernel

theorem step277832 : Forces 13 101 13 [1,6,0,8,4,10,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362266⟩, True.intro⟩, step362267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190089 : Forces 13 101 12 [1,6,0,8,4,10,9,0,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277832
  decide +kernel

theorem step190090 : Forces 13 101 12 [1,6,0,8,4,10,9,0,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x32b928388418420a34518828c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step119473 : Forces 13 101 11 [1,6,0,8,4,10,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190088⟩, step190089⟩, step190090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190091 : Forces 13 101 12 [1,6,0,8,4,0,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190092 : Forces 13 101 12 [1,6,11,8,4,0,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step362268 : Forces 13 101 14 [1,6,0,8,4,11,9,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362269 : Forces 13 101 14 [1,6,13,8,4,11,9,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step362270 : Forces 13 101 14 [1,6,0,8,4,11,9,10,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362271 : Forces 13 101 14 [1,6,0,8,4,11,9,10,0,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277833 : Forces 13 101 13 [1,6,0,8,4,11,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step362268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362270⟩, step362271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190093 : Forces 13 101 12 [1,6,0,8,4,11,9,10,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277833
  decide +kernel

theorem step362272 : Forces 13 101 14 [1,6,0,8,4,0,9,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362273 : Forces 13 101 14 [1,6,13,8,4,0,9,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step410711 : Forces 13 101 15 [1,6,0,8,4,13,9,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410712 : Forces 13 101 15 [1,6,14,8,4,13,9,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step410713 : Forces 13 101 15 [1,6,0,8,4,13,9,10,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362274 : Forces 13 101 14 [1,6,0,8,4,13,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step410711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410714 : Forces 13 101 15 [1,6,0,8,4,0,9,10,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410715 : Forces 13 101 15 [1,6,14,8,4,0,9,10,11,13,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step410716 : Forces 13 101 15 [1,6,0,8,4,14,9,10,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362275 : Forces 13 101 14 [1,6,0,8,4,0,9,10,11,13,2,3] [] Required := by
  refine splitGap ?_ step410714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410715⟩, True.intro⟩, True.intro⟩, step410716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277834 : Forces 13 101 13 [1,6,0,8,4,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step362272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362273⟩, True.intro⟩, True.intro⟩, step362274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190094 : Forces 13 101 12 [1,6,0,8,4,0,9,10,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277834
  decide +kernel

theorem step410717 : Forces 13 101 15 [1,6,0,8,4,0,9,10,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435199 : Forces 13 101 16 [1,6,14,8,4,0,9,10,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435200 : Forces 13 101 16 [1,6,14,8,4,15,9,10,0,11,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step435201 : Forces 13 101 16 [1,6,14,8,4,0,9,10,15,11,2,3] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step410718 : Forces 13 101 15 [1,6,14,8,4,0,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step435199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435200⟩, True.intro⟩, True.intro⟩, step435201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435202 : Forces 13 101 16 [1,6,0,8,4,14,9,10,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435203 : Forces 13 101 16 [1,6,15,8,4,14,9,10,0,11,2,3] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step435204 : Forces 13 101 16 [1,6,0,8,4,14,9,10,15,11,2,3] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step410719 : Forces 13 101 15 [1,6,0,8,4,14,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step435202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435205 : Forces 13 101 16 [1,6,0,8,4,0,9,10,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435206 : Forces 13 101 16 [1,6,15,8,4,0,9,10,14,11,2,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step435207 : Forces 13 101 16 [1,6,0,8,4,15,9,10,14,11,2,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step410720 : Forces 13 101 15 [1,6,0,8,4,0,9,10,14,11,2,3] [] Required := by
  refine splitGap ?_ step435205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435206⟩, True.intro⟩, True.intro⟩, step435207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362276 : Forces 13 101 14 [1,6,0,8,4,0,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step410717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410718⟩, True.intro⟩, True.intro⟩, step410719⟩, True.intro⟩, True.intro⟩, step410720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277835 : Forces 13 101 13 [1,6,0,8,4,0,9,10,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362276
  decide +kernel

theorem step190095 : Forces 13 101 12 [1,6,0,8,4,0,9,10,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step277835
  decide +kernel

theorem step119474 : Forces 13 101 11 [1,6,0,8,4,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190092⟩, True.intro⟩, True.intro⟩, step190093⟩, True.intro⟩, True.intro⟩, step190094⟩, step190095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190096 : Forces 13 101 12 [1,6,0,8,4,0,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190097 : Forces 13 101 12 [1,6,11,8,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362277 : Forces 13 101 14 [1,6,0,8,4,11,9,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362278 : Forces 13 101 14 [1,6,13,8,4,11,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step362279 : Forces 13 101 14 [1,6,0,8,4,11,9,13,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362280 : Forces 13 101 14 [1,6,0,8,4,11,9,0,10,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277836 : Forces 13 101 13 [1,6,0,8,4,11,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step362277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362279⟩, True.intro⟩, step362280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190098 : Forces 13 101 12 [1,6,0,8,4,11,9,0,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277836
  decide +kernel

theorem step362281 : Forces 13 101 14 [1,6,0,8,4,0,9,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362282 : Forces 13 101 14 [1,6,13,8,4,0,9,11,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step410721 : Forces 13 101 15 [1,6,0,8,4,13,9,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410722 : Forces 13 101 15 [1,6,14,8,4,13,9,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step410723 : Forces 13 101 15 [1,6,0,8,4,13,9,11,10,14,2,3] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step362283 : Forces 13 101 14 [1,6,0,8,4,13,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step410721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410724 : Forces 13 101 15 [1,6,0,8,4,0,9,11,10,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410725 : Forces 13 101 15 [1,6,14,8,4,0,9,11,10,13,2,3] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step410726 : Forces 13 101 15 [1,6,0,8,4,14,9,11,10,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362284 : Forces 13 101 14 [1,6,0,8,4,0,9,11,10,13,2,3] [] Required := by
  refine splitGap ?_ step410724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410725⟩, True.intro⟩, True.intro⟩, step410726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277837 : Forces 13 101 13 [1,6,0,8,4,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step362281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362282⟩, True.intro⟩, True.intro⟩, step362283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190099 : Forces 13 101 12 [1,6,0,8,4,0,9,11,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277837
  decide +kernel

theorem step410727 : Forces 13 101 15 [1,6,0,8,4,0,9,0,10,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step410728 : Forces 13 101 15 [1,6,14,8,4,0,9,0,10,11,2,3] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step410729 : Forces 13 101 15 [1,6,0,8,4,14,9,0,10,11,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step410730 : Forces 13 101 15 [1,6,0,8,4,0,9,14,10,11,2,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step362285 : Forces 13 101 14 [1,6,0,8,4,0,9,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step410727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410728⟩, True.intro⟩, True.intro⟩, step410729⟩, True.intro⟩, step410730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277838 : Forces 13 101 13 [1,6,0,8,4,0,9,0,10,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362285
  decide +kernel

theorem step190100 : Forces 13 101 12 [1,6,0,8,4,0,9,0,10,11,2,3] [] Required := by
  refine advance 3 5 ?_ step277838
  decide +kernel

theorem step119475 : Forces 13 101 11 [1,6,0,8,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190097⟩, True.intro⟩, True.intro⟩, step190098⟩, True.intro⟩, step190099⟩, True.intro⟩, step190100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119476 : Forces 13 101 11 [1,6,0,8,4,0,9,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64926 : Forces 13 101 10 [1,6,0,8,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119472⟩, True.intro⟩, True.intro⟩, step119473⟩, True.intro⟩, step119474⟩, step119475⟩, step119476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119477 : Forces 13 101 11 [1,6,0,8,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step119478 : Forces 13 101 11 [1,6,10,8,4,0,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step190101 : Forces 13 101 12 [1,6,0,8,4,10,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step190102 : Forces 13 101 12 [1,6,11,8,4,10,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step362286 : Forces 13 101 14 [1,6,0,8,4,10,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362287 : Forces 13 101 14 [1,6,13,8,4,10,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362288 : Forces 13 101 14 [1,6,0,8,4,10,11,9,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step445576 : Forces 13 101 17 [1,6,0,8,4,10,11,9,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445577 : Forces 13 101 17 [1,6,16,8,4,10,11,9,0,13,2,3] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step445578 : Forces 13 101 17 [1,6,0,8,4,10,11,9,16,13,2,3] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step435208 : Forces 13 101 16 [1,6,0,8,4,10,11,9,0,13,2,3] [] Required := by
  refine splitGap ?_ step445576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410731 : Forces 13 101 15 [1,6,0,8,4,10,11,9,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435208
  decide +kernel

theorem step362289 : Forces 13 101 14 [1,6,0,8,4,10,11,9,0,13,2,3] [] Required := by
  refine advance 4 6 ?_ step410731
  decide +kernel

theorem step277839 : Forces 13 101 13 [1,6,0,8,4,10,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step362286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362288⟩, step362289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190103 : Forces 13 101 12 [1,6,0,8,4,10,11,9,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277839
  decide +kernel

theorem step362290 : Forces 13 101 14 [1,6,0,8,4,10,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362291 : Forces 13 101 14 [1,6,13,8,4,10,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362292 : Forces 13 101 14 [1,6,0,8,4,10,13,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step362293 : Forces 13 101 14 [1,6,0,8,4,10,0,9,11,13,2,3] [] Required := by
  refine priced 10 [(1,p 0x990730839439c834518828c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step277840 : Forces 13 101 13 [1,6,0,8,4,10,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362292⟩, True.intro⟩, True.intro⟩, step362293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190104 : Forces 13 101 12 [1,6,0,8,4,10,0,9,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277840
  decide +kernel

theorem step190105 : Forces 13 101 12 [1,6,0,8,4,10,0,9,0,11,2,3] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0990730839439c834618830c2),(769,p 0x12948739c18c6),(2308,p 0x94a439ce),(769,p 0x39ce)] ?_
  decide +kernel

theorem step119479 : Forces 13 101 11 [1,6,0,8,4,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190103⟩, True.intro⟩, step190104⟩, step190105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190106 : Forces 13 101 12 [1,6,0,8,4,0,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190107 : Forces 13 101 12 [1,6,11,8,4,0,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step362294 : Forces 13 101 14 [1,6,0,8,4,11,10,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362295 : Forces 13 101 14 [1,6,13,8,4,11,10,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step410732 : Forces 13 101 15 [1,6,0,8,4,11,10,9,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410733 : Forces 13 101 15 [1,6,14,8,4,11,10,9,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step410734 : Forces 13 101 15 [1,6,0,8,4,11,10,9,13,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362296 : Forces 13 101 14 [1,6,0,8,4,11,10,9,13,0,2,3] [] Required := by
  refine splitGap ?_ step410732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362297 : Forces 13 101 14 [1,6,0,8,4,11,10,9,0,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277841 : Forces 13 101 13 [1,6,0,8,4,11,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step362294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362296⟩, step362297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190108 : Forces 13 101 12 [1,6,0,8,4,11,10,9,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277841
  decide +kernel

theorem step362298 : Forces 13 101 14 [1,6,0,8,4,0,10,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362299 : Forces 13 101 14 [1,6,13,8,4,0,10,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step410735 : Forces 13 101 15 [1,6,0,8,4,13,10,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410736 : Forces 13 101 15 [1,6,14,8,4,13,10,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410737 : Forces 13 101 15 [1,6,0,8,4,13,10,9,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362300 : Forces 13 101 14 [1,6,0,8,4,13,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step410735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410738 : Forces 13 101 15 [1,6,0,8,4,0,10,9,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410739 : Forces 13 101 15 [1,6,14,8,4,0,10,9,11,13,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step410740 : Forces 13 101 15 [1,6,0,8,4,14,10,9,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362301 : Forces 13 101 14 [1,6,0,8,4,0,10,9,11,13,2,3] [] Required := by
  refine splitGap ?_ step410738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410739⟩, True.intro⟩, True.intro⟩, step410740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277842 : Forces 13 101 13 [1,6,0,8,4,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362299⟩, True.intro⟩, True.intro⟩, step362300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190109 : Forces 13 101 12 [1,6,0,8,4,0,10,9,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277842
  decide +kernel

theorem step410741 : Forces 13 101 15 [1,6,0,8,4,0,10,9,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435209 : Forces 13 101 16 [1,6,14,8,4,0,10,9,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435210 : Forces 13 101 16 [1,6,14,8,4,15,10,9,0,11,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step435211 : Forces 13 101 16 [1,6,14,8,4,0,10,9,15,11,2,3] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step410742 : Forces 13 101 15 [1,6,14,8,4,0,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step435209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435210⟩, True.intro⟩, True.intro⟩, step435211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435212 : Forces 13 101 16 [1,6,0,8,4,14,10,9,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435213 : Forces 13 101 16 [1,6,15,8,4,14,10,9,0,11,2,3] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step435214 : Forces 13 101 16 [1,6,0,8,4,14,10,9,15,11,2,3] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step410743 : Forces 13 101 15 [1,6,0,8,4,14,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step435212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435215 : Forces 13 101 16 [1,6,0,8,4,0,10,9,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435216 : Forces 13 101 16 [1,6,15,8,4,0,10,9,14,11,2,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step435217 : Forces 13 101 16 [1,6,0,8,4,15,10,9,14,11,2,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step410744 : Forces 13 101 15 [1,6,0,8,4,0,10,9,14,11,2,3] [] Required := by
  refine splitGap ?_ step435215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435216⟩, True.intro⟩, True.intro⟩, step435217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362302 : Forces 13 101 14 [1,6,0,8,4,0,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step410741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410742⟩, True.intro⟩, True.intro⟩, step410743⟩, True.intro⟩, True.intro⟩, step410744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277843 : Forces 13 101 13 [1,6,0,8,4,0,10,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362302
  decide +kernel

theorem step190110 : Forces 13 101 12 [1,6,0,8,4,0,10,9,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step277843
  decide +kernel

theorem step119480 : Forces 13 101 11 [1,6,0,8,4,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190107⟩, True.intro⟩, True.intro⟩, step190108⟩, True.intro⟩, True.intro⟩, step190109⟩, step190110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190111 : Forces 13 101 12 [1,6,0,8,4,0,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190112 : Forces 13 101 12 [1,6,11,8,4,0,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step362303 : Forces 13 101 14 [1,6,0,8,4,11,0,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362304 : Forces 13 101 14 [1,6,13,8,4,11,0,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step410745 : Forces 13 101 15 [1,6,0,8,4,11,13,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410746 : Forces 13 101 15 [1,6,14,8,4,11,13,9,10,0,2,3] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step410747 : Forces 13 101 15 [1,6,0,8,4,11,13,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362305 : Forces 13 101 14 [1,6,0,8,4,11,13,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step410745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362306 : Forces 13 101 14 [1,6,0,8,4,11,0,9,10,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277844 : Forces 13 101 13 [1,6,0,8,4,11,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step362303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362305⟩, True.intro⟩, True.intro⟩, step362306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190113 : Forces 13 101 12 [1,6,0,8,4,11,0,9,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277844
  decide +kernel

theorem step362307 : Forces 13 101 14 [1,6,0,8,4,0,11,9,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362308 : Forces 13 101 14 [1,6,13,8,4,0,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step410748 : Forces 13 101 15 [1,6,0,8,4,13,11,9,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410749 : Forces 13 101 15 [1,6,14,8,4,13,11,9,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step410750 : Forces 13 101 15 [1,6,0,8,4,13,11,9,10,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362309 : Forces 13 101 14 [1,6,0,8,4,13,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step410748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410751 : Forces 13 101 15 [1,6,0,8,4,0,11,9,10,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410752 : Forces 13 101 15 [1,6,14,8,4,0,11,9,10,13,2,3] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step410753 : Forces 13 101 15 [1,6,0,8,4,14,11,9,10,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362310 : Forces 13 101 14 [1,6,0,8,4,0,11,9,10,13,2,3] [] Required := by
  refine splitGap ?_ step410751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410752⟩, True.intro⟩, True.intro⟩, step410753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277845 : Forces 13 101 13 [1,6,0,8,4,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step362307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362308⟩, True.intro⟩, True.intro⟩, step362309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190114 : Forces 13 101 12 [1,6,0,8,4,0,11,9,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277845
  decide +kernel

theorem step190115 : Forces 13 101 12 [1,6,0,8,4,0,0,9,10,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step119481 : Forces 13 101 11 [1,6,0,8,4,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step190111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190112⟩, True.intro⟩, True.intro⟩, step190113⟩, step190114⟩, True.intro⟩, True.intro⟩, step190115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119482 : Forces 13 101 11 [1,6,0,8,4,0,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64927 : Forces 13 101 10 [1,6,0,8,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119478⟩, True.intro⟩, True.intro⟩, step119479⟩, step119480⟩, True.intro⟩, step119481⟩, step119482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119483 : Forces 13 101 11 [1,6,0,8,4,0,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step119484 : Forces 13 101 11 [1,6,10,8,4,0,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step190116 : Forces 13 101 12 [1,6,0,8,4,10,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step190117 : Forces 13 101 12 [1,6,11,8,4,10,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step362311 : Forces 13 101 14 [1,6,0,8,4,10,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362312 : Forces 13 101 14 [1,6,13,8,4,10,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step362313 : Forces 13 101 14 [1,6,0,8,4,10,11,13,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step362314 : Forces 13 101 14 [1,6,0,8,4,10,11,0,9,13,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step277846 : Forces 13 101 13 [1,6,0,8,4,10,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362313⟩, True.intro⟩, step362314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190118 : Forces 13 101 12 [1,6,0,8,4,10,11,0,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277846
  decide +kernel

theorem step362315 : Forces 13 101 14 [1,6,0,8,4,10,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362316 : Forces 13 101 14 [1,6,13,8,4,10,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step435218 : Forces 13 101 16 [1,6,0,8,4,10,13,11,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435219 : Forces 13 101 16 [1,6,15,8,4,10,13,11,9,0,2,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step435220 : Forces 13 101 16 [1,6,0,8,4,10,13,11,9,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410754 : Forces 13 101 15 [1,6,0,8,4,10,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step435218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362317 : Forces 13 101 14 [1,6,0,8,4,10,13,11,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step410754
  decide +kernel

theorem step362318 : Forces 13 101 14 [1,6,0,8,4,10,0,11,9,13,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step277847 : Forces 13 101 13 [1,6,0,8,4,10,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362317⟩, True.intro⟩, True.intro⟩, step362318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190119 : Forces 13 101 12 [1,6,0,8,4,10,0,11,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277847
  decide +kernel

theorem step190120 : Forces 13 101 12 [1,6,0,8,4,10,0,0,9,11,2,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step119485 : Forces 13 101 11 [1,6,0,8,4,10,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190118⟩, step190119⟩, True.intro⟩, step190120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190121 : Forces 13 101 12 [1,6,0,8,4,0,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190122 : Forces 13 101 12 [1,6,11,8,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362319 : Forces 13 101 14 [1,6,0,8,4,11,10,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362320 : Forces 13 101 14 [1,6,13,8,4,11,10,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step362321 : Forces 13 101 14 [1,6,0,8,4,11,10,13,9,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step362322 : Forces 13 101 14 [1,6,0,8,4,11,10,0,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277848 : Forces 13 101 13 [1,6,0,8,4,11,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362321⟩, True.intro⟩, step362322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190123 : Forces 13 101 12 [1,6,0,8,4,11,10,0,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277848
  decide +kernel

theorem step362323 : Forces 13 101 14 [1,6,0,8,4,0,10,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362324 : Forces 13 101 14 [1,6,13,8,4,0,10,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step410755 : Forces 13 101 15 [1,6,0,8,4,13,10,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410756 : Forces 13 101 15 [1,6,14,8,4,13,10,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410757 : Forces 13 101 15 [1,6,0,8,4,13,10,11,9,14,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step362325 : Forces 13 101 14 [1,6,0,8,4,13,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step410755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410758 : Forces 13 101 15 [1,6,0,8,4,0,10,11,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410759 : Forces 13 101 15 [1,6,14,8,4,0,10,11,9,13,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step410760 : Forces 13 101 15 [1,6,0,8,4,14,10,11,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362326 : Forces 13 101 14 [1,6,0,8,4,0,10,11,9,13,2,3] [] Required := by
  refine splitGap ?_ step410758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410759⟩, True.intro⟩, True.intro⟩, step410760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277849 : Forces 13 101 13 [1,6,0,8,4,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362324⟩, True.intro⟩, True.intro⟩, step362325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190124 : Forces 13 101 12 [1,6,0,8,4,0,10,11,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277849
  decide +kernel

theorem step410761 : Forces 13 101 15 [1,6,0,8,4,0,10,0,9,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step410762 : Forces 13 101 15 [1,6,14,8,4,0,10,0,9,11,2,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step435221 : Forces 13 101 16 [1,6,0,8,4,14,10,0,9,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435222 : Forces 13 101 16 [1,6,15,8,4,14,10,0,9,11,2,3] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step435223 : Forces 13 101 16 [1,6,0,8,4,14,10,15,9,11,2,3] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step410763 : Forces 13 101 15 [1,6,0,8,4,14,10,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step435221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435224 : Forces 13 101 16 [1,6,0,8,4,0,10,14,9,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435225 : Forces 13 101 16 [1,6,15,8,4,0,10,14,9,11,2,3] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step435226 : Forces 13 101 16 [1,6,0,8,4,15,10,14,9,11,2,3] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step410764 : Forces 13 101 15 [1,6,0,8,4,0,10,14,9,11,2,3] [] Required := by
  refine splitGap ?_ step435224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435225⟩, True.intro⟩, True.intro⟩, step435226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362327 : Forces 13 101 14 [1,6,0,8,4,0,10,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step410761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410762⟩, True.intro⟩, True.intro⟩, step410763⟩, True.intro⟩, step410764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277850 : Forces 13 101 13 [1,6,0,8,4,0,10,0,9,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362327
  decide +kernel

theorem step190125 : Forces 13 101 12 [1,6,0,8,4,0,10,0,9,11,2,3] [] Required := by
  refine advance 3 5 ?_ step277850
  decide +kernel

theorem step119486 : Forces 13 101 11 [1,6,0,8,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190122⟩, True.intro⟩, True.intro⟩, step190123⟩, True.intro⟩, step190124⟩, True.intro⟩, step190125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190126 : Forces 13 101 12 [1,6,0,8,4,0,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190127 : Forces 13 101 12 [1,6,11,8,4,0,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step362328 : Forces 13 101 14 [1,6,0,8,4,11,0,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362329 : Forces 13 101 14 [1,6,13,8,4,11,0,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362330 : Forces 13 101 14 [1,6,0,8,4,11,13,10,9,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step362331 : Forces 13 101 14 [1,6,0,8,4,11,0,10,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step277851 : Forces 13 101 13 [1,6,0,8,4,11,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362330⟩, True.intro⟩, True.intro⟩, step362331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190128 : Forces 13 101 12 [1,6,0,8,4,11,0,10,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277851
  decide +kernel

theorem step362332 : Forces 13 101 14 [1,6,0,8,4,0,11,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362333 : Forces 13 101 14 [1,6,13,8,4,0,11,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step410765 : Forces 13 101 15 [1,6,0,8,4,13,11,10,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410766 : Forces 13 101 15 [1,6,14,8,4,13,11,10,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step410767 : Forces 13 101 15 [1,6,0,8,4,13,11,10,9,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362334 : Forces 13 101 14 [1,6,0,8,4,13,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step410765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410768 : Forces 13 101 15 [1,6,0,8,4,0,11,10,9,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step410769 : Forces 13 101 15 [1,6,14,8,4,0,11,10,9,13,2,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step410770 : Forces 13 101 15 [1,6,0,8,4,14,11,10,9,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step362335 : Forces 13 101 14 [1,6,0,8,4,0,11,10,9,13,2,3] [] Required := by
  refine splitGap ?_ step410768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410769⟩, True.intro⟩, True.intro⟩, step410770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277852 : Forces 13 101 13 [1,6,0,8,4,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step362332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362333⟩, True.intro⟩, True.intro⟩, step362334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190129 : Forces 13 101 12 [1,6,0,8,4,0,11,10,9,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277852
  decide +kernel

theorem step190130 : Forces 13 101 12 [1,6,0,8,4,0,0,10,9,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step119487 : Forces 13 101 11 [1,6,0,8,4,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step190126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190127⟩, True.intro⟩, True.intro⟩, step190128⟩, step190129⟩, True.intro⟩, True.intro⟩, step190130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119488 : Forces 13 101 11 [1,6,0,8,4,0,0,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step64928 : Forces 13 101 10 [1,6,0,8,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119484⟩, True.intro⟩, True.intro⟩, step119485⟩, step119486⟩, step119487⟩, True.intro⟩, step119488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64929 : Forces 13 101 10 [1,6,0,8,4,0,0,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step30663 : Forces 13 101 9 [1,6,0,8,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64924⟩, True.intro⟩, True.intro⟩, step64925⟩, step64926⟩, step64927⟩, step64928⟩, step64929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64930 : Forces 13 101 10 [1,6,0,0,4,8,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

end Pure13L101
