import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24538 : Forces 13 101 9 [1,2,0,0,6,0,0,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24539 : Forces 13 101 9 [1,2,8,0,6,0,0,0,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x1344739c2108)] ?_
  decide +kernel

theorem step106371 : Forces 13 101 11 [1,2,0,8,6,0,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step106372 : Forces 13 101 11 [1,2,10,8,6,0,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step106373 : Forces 13 101 11 [1,2,0,8,6,10,0,0,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step171994 : Forces 13 101 12 [1,2,0,8,6,0,10,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171995 : Forces 13 101 12 [1,2,11,8,6,0,10,0,0,7,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step351933 : Forces 13 101 14 [1,2,0,8,6,11,10,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351934 : Forces 13 101 14 [1,2,13,8,6,11,10,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432689 : Forces 13 101 16 [1,2,0,8,6,11,10,13,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432690 : Forces 13 101 16 [1,2,15,8,6,11,10,13,0,7,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step432691 : Forces 13 101 16 [1,2,0,8,6,11,10,13,15,7,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step405281 : Forces 13 101 15 [1,2,0,8,6,11,10,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step432689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351935 : Forces 13 101 14 [1,2,0,8,6,11,10,13,0,7,5,4] [] Required := by
  refine advance 3 5 ?_ step405281
  decide +kernel

theorem step351936 : Forces 13 101 14 [1,2,0,8,6,11,10,0,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step259890 : Forces 13 101 13 [1,2,0,8,6,11,10,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step351933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351935⟩, step351936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171996 : Forces 13 101 12 [1,2,0,8,6,11,10,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259890
  decide +kernel

theorem step351937 : Forces 13 101 14 [1,2,0,8,6,0,10,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351938 : Forces 13 101 14 [1,2,13,8,6,0,10,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432692 : Forces 13 101 16 [1,2,0,8,6,13,10,11,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432693 : Forces 13 101 16 [1,2,15,8,6,13,10,11,0,7,5,4] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step432694 : Forces 13 101 16 [1,2,0,8,6,13,10,11,15,7,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step405282 : Forces 13 101 15 [1,2,0,8,6,13,10,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step432692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351939 : Forces 13 101 14 [1,2,0,8,6,13,10,11,0,7,5,4] [] Required := by
  refine advance 3 5 ?_ step405282
  decide +kernel

theorem step432695 : Forces 13 101 16 [1,2,0,8,6,0,10,11,13,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step432696 : Forces 13 101 16 [1,2,15,8,6,0,10,11,13,7,5,4] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step432697 : Forces 13 101 16 [1,2,0,8,6,15,10,11,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step405283 : Forces 13 101 15 [1,2,0,8,6,0,10,11,13,7,5,4] [] Required := by
  refine splitGap ?_ step432695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432696⟩, True.intro⟩, True.intro⟩, step432697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351940 : Forces 13 101 14 [1,2,0,8,6,0,10,11,13,7,5,4] [] Required := by
  refine advance 3 5 ?_ step405283
  decide +kernel

theorem step259891 : Forces 13 101 13 [1,2,0,8,6,0,10,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step351937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351938⟩, True.intro⟩, True.intro⟩, step351939⟩, True.intro⟩, True.intro⟩, step351940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171997 : Forces 13 101 12 [1,2,0,8,6,0,10,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259891
  decide +kernel

theorem step171998 : Forces 13 101 12 [1,2,0,8,6,0,10,0,11,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step106374 : Forces 13 101 11 [1,2,0,8,6,0,10,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step171994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171995⟩, True.intro⟩, True.intro⟩, step171996⟩, True.intro⟩, step171997⟩, step171998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171999 : Forces 13 101 12 [1,2,0,8,6,0,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step172000 : Forces 13 101 12 [1,2,11,8,6,0,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step351941 : Forces 13 101 14 [1,2,0,8,6,11,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351942 : Forces 13 101 14 [1,2,13,8,6,11,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432698 : Forces 13 101 16 [1,2,0,8,6,11,13,10,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432699 : Forces 13 101 16 [1,2,15,8,6,11,13,10,0,7,5,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step432700 : Forces 13 101 16 [1,2,0,8,6,11,13,10,15,7,5,4] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step405284 : Forces 13 101 15 [1,2,0,8,6,11,13,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step432698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351943 : Forces 13 101 14 [1,2,0,8,6,11,13,10,0,7,5,4] [] Required := by
  refine advance 3 5 ?_ step405284
  decide +kernel

theorem step351944 : Forces 13 101 14 [1,2,0,8,6,11,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step259892 : Forces 13 101 13 [1,2,0,8,6,11,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351943⟩, True.intro⟩, step351944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172001 : Forces 13 101 12 [1,2,0,8,6,11,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259892
  decide +kernel

theorem step351945 : Forces 13 101 14 [1,2,0,8,6,0,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351946 : Forces 13 101 14 [1,2,13,8,6,0,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432701 : Forces 13 101 16 [1,2,0,8,6,13,11,10,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432702 : Forces 13 101 16 [1,2,15,8,6,13,11,10,0,7,5,4] [] Required := by
  refine priced 10001 [(1667,p 0x324a50),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step432703 : Forces 13 101 16 [1,2,0,8,6,13,11,10,15,7,5,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step405285 : Forces 13 101 15 [1,2,0,8,6,13,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step432701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351947 : Forces 13 101 14 [1,2,0,8,6,13,11,10,0,7,5,4] [] Required := by
  refine advance 3 5 ?_ step405285
  decide +kernel

theorem step351948 : Forces 13 101 14 [1,2,0,8,6,0,11,10,13,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step259893 : Forces 13 101 13 [1,2,0,8,6,0,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351946⟩, True.intro⟩, True.intro⟩, step351947⟩, True.intro⟩, True.intro⟩, step351948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172002 : Forces 13 101 12 [1,2,0,8,6,0,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259893
  decide +kernel

theorem step172003 : Forces 13 101 12 [1,2,0,8,6,0,0,10,11,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step106375 : Forces 13 101 11 [1,2,0,8,6,0,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step171999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172000⟩, True.intro⟩, True.intro⟩, step172001⟩, step172002⟩, True.intro⟩, step172003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106376 : Forces 13 101 11 [1,2,0,8,6,0,0,0,10,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step54979 : Forces 13 101 10 [1,2,0,8,6,0,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106372⟩, True.intro⟩, True.intro⟩, step106373⟩, step106374⟩, step106375⟩, step106376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24540 : Forces 13 101 9 [1,2,0,8,6,0,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54979
  decide +kernel

theorem step106377 : Forces 13 101 11 [1,2,0,0,6,8,0,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step106378 : Forces 13 101 11 [1,2,10,0,6,8,0,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step106379 : Forces 13 101 11 [1,2,0,10,6,8,0,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step106380 : Forces 13 101 11 [1,2,0,0,6,8,10,0,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step172004 : Forces 13 101 12 [1,2,0,0,6,8,0,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step172005 : Forces 13 101 12 [1,2,11,0,6,8,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step351949 : Forces 13 101 14 [1,2,0,11,6,8,0,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351950 : Forces 13 101 14 [1,2,13,11,6,8,0,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432704 : Forces 13 101 16 [1,2,0,11,6,8,13,10,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432705 : Forces 13 101 16 [1,2,15,11,6,8,13,10,0,7,5,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step432706 : Forces 13 101 16 [1,2,0,11,6,8,13,10,15,7,5,4] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step405286 : Forces 13 101 15 [1,2,0,11,6,8,13,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step432704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351951 : Forces 13 101 14 [1,2,0,11,6,8,13,10,0,7,5,4] [] Required := by
  refine advance 4 6 ?_ step405286
  decide +kernel

theorem step351952 : Forces 13 101 14 [1,2,0,11,6,8,0,10,13,7,5,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step259894 : Forces 13 101 13 [1,2,0,11,6,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351951⟩, True.intro⟩, step351952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172006 : Forces 13 101 12 [1,2,0,11,6,8,0,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259894
  decide +kernel

theorem step351953 : Forces 13 101 14 [1,2,0,0,6,8,11,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351954 : Forces 13 101 14 [1,2,13,0,6,8,11,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351955 : Forces 13 101 14 [1,2,0,13,6,8,11,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351956 : Forces 13 101 14 [1,2,0,0,6,8,11,10,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259895 : Forces 13 101 13 [1,2,0,0,6,8,11,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351954⟩, step351955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172007 : Forces 13 101 12 [1,2,0,0,6,8,11,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259895
  decide +kernel

theorem step172008 : Forces 13 101 12 [1,2,0,0,6,8,0,10,11,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step106381 : Forces 13 101 11 [1,2,0,0,6,8,0,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step172004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172005⟩, step172006⟩, True.intro⟩, True.intro⟩, step172007⟩, True.intro⟩, step172008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106382 : Forces 13 101 11 [1,2,0,0,6,8,0,0,10,7,5,4] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step54980 : Forces 13 101 10 [1,2,0,0,6,8,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106378⟩, step106379⟩, True.intro⟩, True.intro⟩, step106380⟩, step106381⟩, step106382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24541 : Forces 13 101 9 [1,2,0,0,6,8,0,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54980
  decide +kernel

theorem step106383 : Forces 13 101 11 [1,2,0,0,6,0,8,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step106384 : Forces 13 101 11 [1,2,10,0,6,0,8,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step106385 : Forces 13 101 11 [1,2,0,10,6,0,8,0,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step106386 : Forces 13 101 11 [1,2,0,0,6,10,8,0,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step172009 : Forces 13 101 12 [1,2,0,0,6,0,8,10,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step172010 : Forces 13 101 12 [1,2,11,0,6,0,8,10,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0x2a4a503c63142908),(1,p 0x1294863182908)] ?_
  decide +kernel

theorem step351957 : Forces 13 101 14 [1,2,0,11,6,0,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351958 : Forces 13 101 14 [1,2,13,11,6,0,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405287 : Forces 13 101 15 [1,2,0,11,6,13,8,10,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405288 : Forces 13 101 15 [1,2,14,11,6,13,8,10,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405289 : Forces 13 101 15 [1,2,0,11,6,13,8,10,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step351959 : Forces 13 101 14 [1,2,0,11,6,13,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step405287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405290 : Forces 13 101 15 [1,2,0,11,6,0,8,10,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405291 : Forces 13 101 15 [1,2,14,11,6,0,8,10,13,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405292 : Forces 13 101 15 [1,2,0,11,6,14,8,10,13,7,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step351960 : Forces 13 101 14 [1,2,0,11,6,0,8,10,13,7,5,4] [] Required := by
  refine splitGap ?_ step405290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405291⟩, True.intro⟩, True.intro⟩, step405292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259896 : Forces 13 101 13 [1,2,0,11,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351958⟩, True.intro⟩, True.intro⟩, step351959⟩, True.intro⟩, True.intro⟩, step351960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172011 : Forces 13 101 12 [1,2,0,11,6,0,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259896
  decide +kernel

theorem step351961 : Forces 13 101 14 [1,2,0,0,6,11,8,10,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351962 : Forces 13 101 14 [1,2,13,0,6,11,8,10,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351963 : Forces 13 101 14 [1,2,0,13,6,11,8,10,0,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351964 : Forces 13 101 14 [1,2,0,0,6,11,8,10,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259897 : Forces 13 101 13 [1,2,0,0,6,11,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step351961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351962⟩, step351963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172012 : Forces 13 101 12 [1,2,0,0,6,11,8,10,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259897
  decide +kernel

theorem step172013 : Forces 13 101 12 [1,2,0,0,6,0,8,10,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106387 : Forces 13 101 11 [1,2,0,0,6,0,8,10,0,7,5,4] [] Required := by
  refine splitGap ?_ step172009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172010⟩, step172011⟩, True.intro⟩, step172012⟩, True.intro⟩, True.intro⟩, step172013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172014 : Forces 13 101 12 [1,2,0,0,6,0,8,0,10,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step172015 : Forces 13 101 12 [1,2,11,0,6,0,8,0,10,7,5,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step172016 : Forces 13 101 12 [1,2,0,11,6,0,8,0,10,7,5,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step172017 : Forces 13 101 12 [1,2,0,0,6,11,8,0,10,7,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step172018 : Forces 13 101 12 [1,2,0,0,6,0,8,11,10,7,5,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106388 : Forces 13 101 11 [1,2,0,0,6,0,8,0,10,7,5,4] [] Required := by
  refine splitGap ?_ step172014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172015⟩, step172016⟩, True.intro⟩, step172017⟩, True.intro⟩, step172018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54981 : Forces 13 101 10 [1,2,0,0,6,0,8,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106384⟩, step106385⟩, True.intro⟩, step106386⟩, True.intro⟩, step106387⟩, step106388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24542 : Forces 13 101 9 [1,2,0,0,6,0,8,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54981
  decide +kernel

theorem step106389 : Forces 13 101 11 [1,2,0,0,6,0,0,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step106390 : Forces 13 101 11 [1,2,10,0,6,0,0,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step106391 : Forces 13 101 11 [1,2,0,10,6,0,0,8,0,7,5,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step106392 : Forces 13 101 11 [1,2,0,0,6,10,0,8,0,7,5,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step172019 : Forces 13 101 12 [1,2,0,0,6,0,10,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step172020 : Forces 13 101 12 [1,2,11,0,6,0,10,8,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0x2a4a503c63142908),(1,p 0x1294863182908)] ?_
  decide +kernel

theorem step351965 : Forces 13 101 14 [1,2,0,11,6,0,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351966 : Forces 13 101 14 [1,2,13,11,6,0,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405293 : Forces 13 101 15 [1,2,0,11,6,13,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405294 : Forces 13 101 15 [1,2,14,11,6,13,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405295 : Forces 13 101 15 [1,2,0,11,6,13,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step351967 : Forces 13 101 14 [1,2,0,11,6,13,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step405293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405296 : Forces 13 101 15 [1,2,0,11,6,0,10,8,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405297 : Forces 13 101 15 [1,2,14,11,6,0,10,8,13,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405298 : Forces 13 101 15 [1,2,0,11,6,14,10,8,13,7,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step351968 : Forces 13 101 14 [1,2,0,11,6,0,10,8,13,7,5,4] [] Required := by
  refine splitGap ?_ step405296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405297⟩, True.intro⟩, True.intro⟩, step405298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step259898 : Forces 13 101 13 [1,2,0,11,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step351965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351966⟩, True.intro⟩, True.intro⟩, step351967⟩, True.intro⟩, True.intro⟩, step351968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172021 : Forces 13 101 12 [1,2,0,11,6,0,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259898
  decide +kernel

theorem step351969 : Forces 13 101 14 [1,2,0,0,6,11,10,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351970 : Forces 13 101 14 [1,2,13,0,6,11,10,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405299 : Forces 13 101 15 [1,2,0,13,6,11,10,8,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405300 : Forces 13 101 15 [1,2,14,13,6,11,10,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405301 : Forces 13 101 15 [1,2,0,13,6,11,10,8,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step351971 : Forces 13 101 14 [1,2,0,13,6,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step405299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351972 : Forces 13 101 14 [1,2,0,0,6,11,10,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step259899 : Forces 13 101 13 [1,2,0,0,6,11,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step351969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351970⟩, step351971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172022 : Forces 13 101 12 [1,2,0,0,6,11,10,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step259899
  decide +kernel

theorem step172023 : Forces 13 101 12 [1,2,0,0,6,0,10,8,11,7,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step106393 : Forces 13 101 11 [1,2,0,0,6,0,10,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step172019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172020⟩, step172021⟩, True.intro⟩, step172022⟩, True.intro⟩, True.intro⟩, step172023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106394 : Forces 13 101 11 [1,2,0,0,6,0,0,8,10,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step54982 : Forces 13 101 10 [1,2,0,0,6,0,0,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step106389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106390⟩, step106391⟩, True.intro⟩, step106392⟩, step106393⟩, True.intro⟩, step106394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24543 : Forces 13 101 9 [1,2,0,0,6,0,0,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step54982
  decide +kernel

theorem step24544 : Forces 13 101 9 [1,2,0,0,6,0,0,0,8,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11052 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step24538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24539⟩, step24540⟩, True.intro⟩, step24541⟩, step24542⟩, step24543⟩, step24544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11053 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step11054 : Forces 13 101 8 [1,2,7,0,0,6,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
