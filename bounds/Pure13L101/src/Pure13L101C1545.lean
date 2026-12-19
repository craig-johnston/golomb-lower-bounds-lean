import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42044 : Forces 13 101 9 [1,0,4,0,0,7,0,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step42045 : Forces 13 101 9 [1,8,4,0,0,7,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42046 : Forces 13 101 9 [1,0,4,8,0,7,0,0,0,6,3,2] [] Required := by
  refine priced 9999 [(714,p 0x1955120e61e314818a3122082),(143,p 0x1955120e61a294814a3122082),(714,p 0x194d120e61a294814a3122082),(143,p 0x268a239cc14a50e1882),(1143,p 0x1344739c294a),(286,p 0x44739c294a),(1143,p 0x2239ce)] ?_
  decide +kernel

theorem step148568 : Forces 13 101 11 [1,0,4,0,8,7,0,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step148569 : Forces 13 101 11 [1,10,4,0,8,7,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148570 : Forces 13 101 11 [1,0,4,10,8,7,0,0,0,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x6594c939841ca1ce4162882),(1,p 0x329a641cc1ce5122082),(1,p 0x134d11ce60e1882)] ?_
  decide +kernel

theorem step148571 : Forces 13 101 11 [1,0,4,0,8,7,10,0,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(417,p 0x32990838b14830e1882),(833,p 0x2e890838b14830e1882),(417,p 0x2e890838910830e1882),(2917,p 0x4210)] ?_
  decide +kernel

theorem step319075 : Forces 13 101 13 [1,0,4,0,8,7,0,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step319076 : Forces 13 101 13 [1,12,4,0,8,7,0,10,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839468c41852082902),(1667,p 0x12948739c2108),(833,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step319077 : Forces 13 101 13 [1,0,4,12,8,7,0,10,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step387843 : Forces 13 101 14 [1,0,4,0,8,7,12,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387844 : Forces 13 101 14 [1,13,4,0,8,7,12,10,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step387845 : Forces 13 101 14 [1,0,4,13,8,7,12,10,0,6,3,2] [] Required := by
  refine priced 10002 [(714,p 0x3262502527162882),(715,p 0x192528122082)] ?_
  decide +kernel

theorem step387846 : Forces 13 101 14 [1,0,4,0,8,7,12,10,13,6,3,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step319078 : Forces 13 101 13 [1,0,4,0,8,7,12,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387844⟩, True.intro⟩, step387845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319079 : Forces 13 101 13 [1,0,4,0,8,7,0,10,12,6,3,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step226268 : Forces 13 101 12 [1,0,4,0,8,7,0,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step319075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319076⟩, True.intro⟩, step319077⟩, True.intro⟩, True.intro⟩, step319078⟩, True.intro⟩, step319079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148572 : Forces 13 101 11 [1,0,4,0,8,7,0,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226268
  decide +kernel

theorem step148573 : Forces 13 101 11 [1,0,4,0,8,7,0,0,10,6,3,2] [] Required := by
  refine priced 5000 [(156,p 0x65524e612728f18830e1882),(521,p 0x4d11ce60e728d14830e1882),(52,p 0x4cf1ce60e728d14830e1882),(521,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step86956 : Forces 13 101 10 [1,0,4,0,8,7,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step148568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148569⟩, True.intro⟩, step148570⟩, True.intro⟩, True.intro⟩, step148571⟩, step148572⟩, step148573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42047 : Forces 13 101 9 [1,0,4,0,8,7,0,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86956
  decide +kernel

theorem step148574 : Forces 13 101 11 [1,0,4,0,0,7,8,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step148575 : Forces 13 101 11 [1,10,4,0,0,7,8,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148576 : Forces 13 101 11 [1,0,4,10,0,7,8,0,0,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step148577 : Forces 13 101 11 [1,0,4,0,10,7,8,0,0,6,3,2] [] Required := by
  refine priced 16 [(3,p 0x653210710830b14830e1882),(1,p 0x26890838910830e1882),(2,p 0x84202108)] ?_
  decide +kernel

theorem step319080 : Forces 13 101 13 [1,0,4,0,0,7,8,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step319081 : Forces 13 101 13 [1,12,4,0,0,7,8,10,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0xa4a46922106)] ?_
  decide +kernel

theorem step387847 : Forces 13 101 14 [1,0,4,12,0,7,8,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387848 : Forces 13 101 14 [1,13,4,12,0,7,8,10,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step387849 : Forces 13 101 14 [1,0,4,12,13,7,8,10,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387850 : Forces 13 101 14 [1,0,4,12,0,7,8,10,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step319082 : Forces 13 101 13 [1,0,4,12,0,7,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387848⟩, True.intro⟩, True.intro⟩, step387849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387851 : Forces 13 101 14 [1,0,4,0,12,7,8,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387852 : Forces 13 101 14 [1,13,4,0,12,7,8,10,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step387853 : Forces 13 101 14 [1,0,4,13,12,7,8,10,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387854 : Forces 13 101 14 [1,0,4,0,12,7,8,10,13,6,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step319083 : Forces 13 101 13 [1,0,4,0,12,7,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387852⟩, True.intro⟩, step387853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319084 : Forces 13 101 13 [1,0,4,0,0,7,8,10,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step226269 : Forces 13 101 12 [1,0,4,0,0,7,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step319080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319081⟩, True.intro⟩, step319082⟩, step319083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148578 : Forces 13 101 11 [1,0,4,0,0,7,8,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226269
  decide +kernel

theorem step148579 : Forces 13 101 11 [1,0,4,0,0,7,8,0,10,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step86957 : Forces 13 101 10 [1,0,4,0,0,7,8,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step148574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148575⟩, True.intro⟩, step148576⟩, step148577⟩, True.intro⟩, True.intro⟩, step148578⟩, step148579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42048 : Forces 13 101 9 [1,0,4,0,0,7,8,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86957
  decide +kernel

theorem step148580 : Forces 13 101 11 [1,0,4,0,0,7,0,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step148581 : Forces 13 101 11 [1,10,4,0,0,7,0,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148582 : Forces 13 101 11 [1,0,4,10,0,7,0,8,0,6,3,2] [] Required := by
  refine priced 40 [(3,p 0xc96941120e61e314818a3122082),(3,p 0xc94941120e61e314814a3122082),(1,p 0x25292239cc14a50e1882),(7,p 0x39ce)] ?_
  decide +kernel

theorem step319085 : Forces 13 101 13 [1,0,4,0,10,7,0,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step319086 : Forces 13 101 13 [1,12,4,0,10,7,0,8,0,6,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step319087 : Forces 13 101 13 [1,0,4,12,10,7,0,8,0,6,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc1ce5122082)] ?_
  decide +kernel

theorem step387855 : Forces 13 101 14 [1,0,4,0,10,7,12,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387856 : Forces 13 101 14 [1,13,4,0,10,7,12,8,0,6,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step387857 : Forces 13 101 14 [1,0,4,13,10,7,12,8,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step387858 : Forces 13 101 14 [1,0,4,0,10,7,12,8,13,6,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step319088 : Forces 13 101 13 [1,0,4,0,10,7,12,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387856⟩, True.intro⟩, step387857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319089 : Forces 13 101 13 [1,0,4,0,10,7,0,8,12,6,3,2] [] Required := by
  refine priced 10002 [(556,p 0x1324e610728d1883162882),(555,p 0x1320e60e728b1483122082),(556,p 0x111ce60e728910830e1882)] ?_
  decide +kernel

theorem step226270 : Forces 13 101 12 [1,0,4,0,10,7,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step319085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319086⟩, True.intro⟩, step319087⟩, True.intro⟩, True.intro⟩, step319088⟩, True.intro⟩, step319089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148583 : Forces 13 101 11 [1,0,4,0,10,7,0,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226270
  decide +kernel

theorem step319090 : Forces 13 101 13 [1,0,4,0,0,7,10,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step319091 : Forces 13 101 13 [1,12,4,0,0,7,10,8,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step387859 : Forces 13 101 14 [1,0,4,12,0,7,10,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387860 : Forces 13 101 14 [1,13,4,12,0,7,10,8,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step387861 : Forces 13 101 14 [1,0,4,12,13,7,10,8,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387862 : Forces 13 101 14 [1,0,4,12,0,7,10,8,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step319092 : Forces 13 101 13 [1,0,4,12,0,7,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387860⟩, True.intro⟩, True.intro⟩, step387861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387863 : Forces 13 101 14 [1,0,4,0,12,7,10,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387864 : Forces 13 101 14 [1,13,4,0,12,7,10,8,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step387865 : Forces 13 101 14 [1,0,4,13,12,7,10,8,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387866 : Forces 13 101 14 [1,0,4,0,12,7,10,8,13,6,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step319093 : Forces 13 101 13 [1,0,4,0,12,7,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387864⟩, True.intro⟩, step387865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319094 : Forces 13 101 13 [1,0,4,0,0,7,10,8,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step226271 : Forces 13 101 12 [1,0,4,0,0,7,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step319090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319091⟩, True.intro⟩, step319092⟩, step319093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148584 : Forces 13 101 11 [1,0,4,0,0,7,10,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226271
  decide +kernel

theorem step148585 : Forces 13 101 11 [1,0,4,0,0,7,0,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step86958 : Forces 13 101 10 [1,0,4,0,0,7,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step148580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148581⟩, True.intro⟩, step148582⟩, step148583⟩, True.intro⟩, step148584⟩, True.intro⟩, step148585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42049 : Forces 13 101 9 [1,0,4,0,0,7,0,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86958
  decide +kernel

theorem step42050 : Forces 13 101 9 [1,0,4,0,0,7,0,0,8,6,3,2] [] Required := by
  refine priced 10003 [(455,p 0xcaa49cc3cd1883122082),(795,p 0xaa239cc3cd14830e1882),(227,p 0xa9e39cc34910830e1882),(796,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step19069 : Forces 13 101 8 [1,0,4,0,0,7,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42045⟩, True.intro⟩, step42046⟩, step42047⟩, True.intro⟩, step42048⟩, step42049⟩, step42050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42051 : Forces 13 101 9 [1,0,4,0,0,0,7,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step42052 : Forces 13 101 9 [1,8,4,0,0,0,7,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42053 : Forces 13 101 9 [1,0,4,8,0,0,7,0,0,6,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1954941c89e314814a3122082),(834,p 0x194c841c89a294814a3122082),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step148586 : Forces 13 101 11 [1,0,4,0,8,0,7,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step148587 : Forces 13 101 11 [1,10,4,0,8,0,7,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148588 : Forces 13 101 11 [1,0,4,10,8,0,7,0,0,6,3,2] [] Required := by
  refine priced 10002 [(816,p 0xcb24a0e44831439881cc3162882),(511,p 0x32990838f18c5122082),(102,p 0x26890838f18c50e1882),(918,p 0x4210)] ?_
  decide +kernel

theorem step148589 : Forces 13 101 11 [1,0,4,0,8,10,7,0,0,6,3,2] [] Required := by
  refine priced 16 [(3,p 0x653210710830b14830e1882),(1,p 0x26890838910830e1882),(2,p 0x84202108)] ?_
  decide +kernel

theorem step319095 : Forces 13 101 13 [1,0,4,0,8,0,7,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step319096 : Forces 13 101 13 [1,12,4,0,8,0,7,10,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step387867 : Forces 13 101 14 [1,0,4,12,8,0,7,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step387868 : Forces 13 101 14 [1,13,4,12,8,0,7,10,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387869 : Forces 13 101 14 [1,0,4,12,8,13,7,10,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step387870 : Forces 13 101 14 [1,0,4,12,8,0,7,10,13,6,3,2] [] Required := by
  refine collision 2 5 8 12 24 ?_
  decide +kernel

theorem step319097 : Forces 13 101 13 [1,0,4,12,8,0,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387869⟩, True.intro⟩, True.intro⟩, step387870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387871 : Forces 13 101 14 [1,0,4,0,8,12,7,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387872 : Forces 13 101 14 [1,13,4,0,8,12,7,10,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387873 : Forces 13 101 14 [1,0,4,13,8,12,7,10,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387874 : Forces 13 101 14 [1,0,4,0,8,12,7,10,13,6,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step319098 : Forces 13 101 13 [1,0,4,0,8,12,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387872⟩, True.intro⟩, step387873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319099 : Forces 13 101 13 [1,0,4,0,8,0,7,10,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step226272 : Forces 13 101 12 [1,0,4,0,8,0,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step319095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319096⟩, True.intro⟩, step319097⟩, True.intro⟩, step319098⟩, True.intro⟩, True.intro⟩, step319099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148590 : Forces 13 101 11 [1,0,4,0,8,0,7,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226272
  decide +kernel

theorem step148591 : Forces 13 101 11 [1,0,4,0,8,0,7,0,10,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step86959 : Forces 13 101 10 [1,0,4,0,8,0,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step148586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148587⟩, True.intro⟩, step148588⟩, True.intro⟩, step148589⟩, True.intro⟩, step148590⟩, step148591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42054 : Forces 13 101 9 [1,0,4,0,8,0,7,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86959
  decide +kernel

theorem step148592 : Forces 13 101 11 [1,0,4,0,0,8,7,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step148593 : Forces 13 101 11 [1,10,4,0,0,8,7,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step319100 : Forces 13 101 13 [1,0,4,10,0,8,7,0,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step319101 : Forces 13 101 13 [1,12,4,10,0,8,7,0,0,6,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x55121071a3148),(3333,p 0x548420294a)] ?_
  decide +kernel

theorem step319102 : Forces 13 101 13 [1,0,4,10,12,8,7,0,0,6,3,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e2106122082)] ?_
  decide +kernel

theorem step387875 : Forces 13 101 14 [1,0,4,10,0,8,7,12,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387876 : Forces 13 101 14 [1,13,4,10,0,8,7,12,0,6,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step387877 : Forces 13 101 14 [1,0,4,10,13,8,7,12,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step387878 : Forces 13 101 14 [1,0,4,10,0,8,7,12,13,6,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step319103 : Forces 13 101 13 [1,0,4,10,0,8,7,12,0,6,3,2] [] Required := by
  refine splitGap ?_ step387875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387876⟩, True.intro⟩, True.intro⟩, step387877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319104 : Forces 13 101 13 [1,0,4,10,0,8,7,0,12,6,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838d14a40e1882),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step226273 : Forces 13 101 12 [1,0,4,10,0,8,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step319100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319101⟩, True.intro⟩, True.intro⟩, step319102⟩, True.intro⟩, True.intro⟩, step319103⟩, step319104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148594 : Forces 13 101 11 [1,0,4,10,0,8,7,0,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226273
  decide +kernel

theorem step148595 : Forces 13 101 11 [1,0,4,0,10,8,7,0,0,6,3,2] [] Required := by
  refine priced 16 [(3,p 0x653210710830b14830e1882),(1,p 0x26890838910830e1882),(2,p 0x84202108)] ?_
  decide +kernel

theorem step319105 : Forces 13 101 13 [1,0,4,0,0,8,7,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step319106 : Forces 13 101 13 [1,12,4,0,0,8,7,10,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step387879 : Forces 13 101 14 [1,0,4,12,0,8,7,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387880 : Forces 13 101 14 [1,13,4,12,0,8,7,10,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387881 : Forces 13 101 14 [1,0,4,12,13,8,7,10,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387882 : Forces 13 101 14 [1,0,4,12,0,8,7,10,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step319107 : Forces 13 101 13 [1,0,4,12,0,8,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387880⟩, True.intro⟩, True.intro⟩, step387881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387883 : Forces 13 101 14 [1,0,4,0,12,8,7,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387884 : Forces 13 101 14 [1,13,4,0,12,8,7,10,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step387885 : Forces 13 101 14 [1,0,4,13,12,8,7,10,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387886 : Forces 13 101 14 [1,0,4,0,12,8,7,10,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0xf1483162882),(1,p 0xd1083122082),(1,p 0x14840e1882)] ?_
  decide +kernel

theorem step319108 : Forces 13 101 13 [1,0,4,0,12,8,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387884⟩, True.intro⟩, step387885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319109 : Forces 13 101 13 [1,0,4,0,0,8,7,10,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step226274 : Forces 13 101 12 [1,0,4,0,0,8,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step319105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319106⟩, True.intro⟩, step319107⟩, step319108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148596 : Forces 13 101 11 [1,0,4,0,0,8,7,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226274
  decide +kernel

theorem step148597 : Forces 13 101 11 [1,0,4,0,0,8,7,0,10,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step86960 : Forces 13 101 10 [1,0,4,0,0,8,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step148592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148593⟩, True.intro⟩, step148594⟩, step148595⟩, True.intro⟩, True.intro⟩, step148596⟩, step148597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42055 : Forces 13 101 9 [1,0,4,0,0,8,7,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86960
  decide +kernel

theorem step148598 : Forces 13 101 11 [1,0,4,0,0,0,7,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step148599 : Forces 13 101 11 [1,10,4,0,0,0,7,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step319110 : Forces 13 101 13 [1,0,4,10,0,0,7,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a2394814a3162882),(1,p 0x6494a04a4e44f18a4122082),(1,p 0x264a503cd14a40e1882)] ?_
  decide +kernel

theorem step319111 : Forces 13 101 13 [1,12,4,10,0,0,7,8,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0xa4a4318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step319112 : Forces 13 101 13 [1,0,4,10,12,0,7,8,0,6,3,2] [] Required := by
  refine priced 9998 [(526,p 0x64c4a0624e4c831439881cc3162882),(263,p 0x64c4a0624e448314398818c3162882),(1843,p 0x18c60a1082)] ?_
  decide +kernel

theorem step387887 : Forces 13 101 14 [1,0,4,10,0,12,7,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387888 : Forces 13 101 14 [1,13,4,10,0,12,7,8,0,6,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step387889 : Forces 13 101 14 [1,0,4,10,13,12,7,8,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step387890 : Forces 13 101 14 [1,0,4,10,0,12,7,8,13,6,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step319113 : Forces 13 101 13 [1,0,4,10,0,12,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387888⟩, True.intro⟩, True.intro⟩, step387889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319114 : Forces 13 101 13 [1,0,4,10,0,0,7,8,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step226275 : Forces 13 101 12 [1,0,4,10,0,0,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step319110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319111⟩, True.intro⟩, True.intro⟩, step319112⟩, step319113⟩, True.intro⟩, True.intro⟩, step319114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148600 : Forces 13 101 11 [1,0,4,10,0,0,7,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226275
  decide +kernel

theorem step319115 : Forces 13 101 13 [1,0,4,0,10,0,7,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step319116 : Forces 13 101 13 [1,12,4,0,10,0,7,8,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step387891 : Forces 13 101 14 [1,0,4,12,10,0,7,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step387892 : Forces 13 101 14 [1,13,4,12,10,0,7,8,0,6,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525281e318a),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step424731 : Forces 13 101 15 [1,0,4,12,10,13,7,8,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424732 : Forces 13 101 15 [1,14,4,12,10,13,7,8,0,6,3,2] [] Required := by
  refine collision 0 2 6 8 15 ?_
  decide +kernel

theorem step424733 : Forces 13 101 15 [1,0,4,12,10,13,7,8,14,6,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step387893 : Forces 13 101 14 [1,0,4,12,10,13,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step424731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387894 : Forces 13 101 14 [1,0,4,12,10,0,7,8,13,6,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step319117 : Forces 13 101 13 [1,0,4,12,10,0,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387893⟩, True.intro⟩, True.intro⟩, step387894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387895 : Forces 13 101 14 [1,0,4,0,10,12,7,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387896 : Forces 13 101 14 [1,13,4,0,10,12,7,8,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step387897 : Forces 13 101 14 [1,0,4,13,10,12,7,8,0,6,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step387898 : Forces 13 101 14 [1,0,4,0,10,12,7,8,13,6,3,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step319118 : Forces 13 101 13 [1,0,4,0,10,12,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387896⟩, True.intro⟩, step387897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319119 : Forces 13 101 13 [1,0,4,0,10,0,7,8,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step226276 : Forces 13 101 12 [1,0,4,0,10,0,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step319115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319116⟩, True.intro⟩, step319117⟩, True.intro⟩, step319118⟩, True.intro⟩, True.intro⟩, step319119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148601 : Forces 13 101 11 [1,0,4,0,10,0,7,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226276
  decide +kernel

theorem step319120 : Forces 13 101 13 [1,0,4,0,0,10,7,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step319121 : Forces 13 101 13 [1,12,4,0,0,10,7,8,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step387899 : Forces 13 101 14 [1,0,4,12,0,10,7,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387900 : Forces 13 101 14 [1,13,4,12,0,10,7,8,0,6,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step387901 : Forces 13 101 14 [1,0,4,12,13,10,7,8,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387902 : Forces 13 101 14 [1,0,4,12,0,10,7,8,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step319122 : Forces 13 101 13 [1,0,4,12,0,10,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387900⟩, True.intro⟩, True.intro⟩, step387901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387903 : Forces 13 101 14 [1,0,4,0,12,10,7,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387904 : Forces 13 101 14 [1,13,4,0,12,10,7,8,0,6,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step387905 : Forces 13 101 14 [1,0,4,13,12,10,7,8,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step387906 : Forces 13 101 14 [1,0,4,0,12,10,7,8,13,6,3,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step319123 : Forces 13 101 13 [1,0,4,0,12,10,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387904⟩, True.intro⟩, step387905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319124 : Forces 13 101 13 [1,0,4,0,0,10,7,8,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step226277 : Forces 13 101 12 [1,0,4,0,0,10,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step319120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319121⟩, True.intro⟩, step319122⟩, step319123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148602 : Forces 13 101 11 [1,0,4,0,0,10,7,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226277
  decide +kernel

theorem step148603 : Forces 13 101 11 [1,0,4,0,0,0,7,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step86961 : Forces 13 101 10 [1,0,4,0,0,0,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step148598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148599⟩, True.intro⟩, step148600⟩, step148601⟩, step148602⟩, True.intro⟩, True.intro⟩, step148603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42056 : Forces 13 101 9 [1,0,4,0,0,0,7,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86961
  decide +kernel

theorem step42057 : Forces 13 101 9 [1,0,4,0,0,0,7,0,8,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19070 : Forces 13 101 8 [1,0,4,0,0,0,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42052⟩, True.intro⟩, step42053⟩, step42054⟩, step42055⟩, True.intro⟩, step42056⟩, step42057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
