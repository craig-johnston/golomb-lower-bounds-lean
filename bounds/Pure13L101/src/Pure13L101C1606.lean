import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19179 : Forces 13 101 8 [1,0,0,0,4,0,0,0,0,6,3,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d320c51e5962882),(1,p 0x6534d11cc51a4922082),(1,p 0x4d344f18c51638e1882)] ?_
  decide +kernel

theorem step19180 : Forces 13 101 8 [1,7,0,0,4,0,0,0,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x1344f18c61218c6)] ?_
  decide +kernel

theorem step42512 : Forces 13 101 9 [1,0,7,0,4,0,0,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step42513 : Forces 13 101 9 [1,8,7,0,4,0,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42514 : Forces 13 101 9 [1,0,7,8,4,0,0,0,0,6,3,2] [] Required := by
  refine priced 10003 [(116,p 0x19657448314398818c3162882),(931,p 0x19651448314398818c3162882),(116,p 0xcb289e398a18c4162882),(349,p 0x4d11ce70a1082)] ?_
  decide +kernel

theorem step42515 : Forces 13 101 9 [1,0,7,0,4,8,0,0,0,6,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e60e728d14830e1882),(1666,p 0x9a239ce10840a1082)] ?_
  decide +kernel

theorem step150150 : Forces 13 101 11 [1,0,7,0,4,0,8,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step150151 : Forces 13 101 11 [1,10,7,0,4,0,8,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step150152 : Forces 13 101 11 [1,0,7,10,4,0,8,0,0,6,3,2] [] Required := by
  refine priced 10002 [(816,p 0xcb24a0e44831439881cc3162882),(511,p 0x32990838f18c5122082),(102,p 0x26890838f18c50e1882),(918,p 0x4210)] ?_
  decide +kernel

theorem step150153 : Forces 13 101 11 [1,0,7,0,4,10,8,0,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(417,p 0x32990838b14830e1882),(833,p 0x2e890838b14830e1882),(417,p 0x2e890838910830e1882),(2917,p 0x4210)] ?_
  decide +kernel

theorem step322899 : Forces 13 101 13 [1,0,7,0,4,0,8,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step426022 : Forces 13 101 15 [1,12,7,0,4,0,8,10,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step426023 : Forces 13 101 15 [1,12,7,14,4,0,8,10,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step426024 : Forces 13 101 15 [1,12,7,0,4,14,8,10,0,6,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step426025 : Forces 13 101 15 [1,12,7,0,4,0,8,10,14,6,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step390192 : Forces 13 101 14 [1,12,7,0,4,0,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step426022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426023⟩, True.intro⟩, step426024⟩, True.intro⟩, True.intro⟩, step426025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322900 : Forces 13 101 13 [1,12,7,0,4,0,8,10,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step390192
  decide +kernel

theorem step322901 : Forces 13 101 13 [1,0,7,12,4,0,8,10,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314398818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step390193 : Forces 13 101 14 [1,0,7,0,4,12,8,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step390194 : Forces 13 101 14 [1,13,7,0,4,12,8,10,0,6,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step390195 : Forces 13 101 14 [1,0,7,13,4,12,8,10,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step390196 : Forces 13 101 14 [1,0,7,0,4,12,8,10,13,6,3,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step322902 : Forces 13 101 13 [1,0,7,0,4,12,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step390193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390194⟩, True.intro⟩, step390195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322903 : Forces 13 101 13 [1,0,7,0,4,0,8,10,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step229129 : Forces 13 101 12 [1,0,7,0,4,0,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step322899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322900⟩, True.intro⟩, step322901⟩, True.intro⟩, step322902⟩, True.intro⟩, True.intro⟩, step322903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150154 : Forces 13 101 11 [1,0,7,0,4,0,8,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229129
  decide +kernel

theorem step150155 : Forces 13 101 11 [1,0,7,0,4,0,8,0,10,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x5c941c78e628d14830e1882),(278,p 0x4c841c78e628d14830e1882),(833,p 0x4c841c78c628b14830e1882),(556,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step88013 : Forces 13 101 10 [1,0,7,0,4,0,8,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step150150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150151⟩, True.intro⟩, step150152⟩, True.intro⟩, step150153⟩, True.intro⟩, step150154⟩, step150155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42516 : Forces 13 101 9 [1,0,7,0,4,0,8,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88013
  decide +kernel

theorem step150156 : Forces 13 101 11 [1,0,7,0,4,0,0,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step150157 : Forces 13 101 11 [1,10,7,0,4,0,0,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step150158 : Forces 13 101 11 [1,0,7,10,4,0,0,8,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0xc989415448314398818c3162882),(769,p 0x2a4a5044f18c50e1882),(385,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step322904 : Forces 13 101 13 [1,0,7,0,4,10,0,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step322905 : Forces 13 101 13 [1,12,7,0,4,10,0,8,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839468c41852082902),(1667,p 0x12948739c2108),(833,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step322906 : Forces 13 101 13 [1,0,7,12,4,10,0,8,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step390197 : Forces 13 101 14 [1,0,7,0,4,10,12,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step390198 : Forces 13 101 14 [1,13,7,0,4,10,12,8,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step390199 : Forces 13 101 14 [1,0,7,13,4,10,12,8,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step390200 : Forces 13 101 14 [1,0,7,0,4,10,12,8,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step322907 : Forces 13 101 13 [1,0,7,0,4,10,12,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step390197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390198⟩, True.intro⟩, step390199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322908 : Forces 13 101 13 [1,0,7,0,4,10,0,8,12,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d14830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step229130 : Forces 13 101 12 [1,0,7,0,4,10,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step322904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322905⟩, True.intro⟩, step322906⟩, True.intro⟩, True.intro⟩, step322907⟩, True.intro⟩, step322908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150159 : Forces 13 101 11 [1,0,7,0,4,10,0,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229130
  decide +kernel

theorem step322909 : Forces 13 101 13 [1,0,7,0,4,0,10,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step426026 : Forces 13 101 15 [1,12,7,0,4,0,10,8,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step426027 : Forces 13 101 15 [1,12,7,14,4,0,10,8,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step426028 : Forces 13 101 15 [1,12,7,0,4,14,10,8,0,6,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step426029 : Forces 13 101 15 [1,12,7,0,4,0,10,8,14,6,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step390201 : Forces 13 101 14 [1,12,7,0,4,0,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step426026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426027⟩, True.intro⟩, step426028⟩, True.intro⟩, True.intro⟩, step426029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322910 : Forces 13 101 13 [1,12,7,0,4,0,10,8,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step390201
  decide +kernel

theorem step322911 : Forces 13 101 13 [1,0,7,12,4,0,10,8,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314398818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step390202 : Forces 13 101 14 [1,0,7,0,4,12,10,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step442135 : Forces 13 101 16 [1,13,7,0,4,12,10,8,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step442136 : Forces 13 101 16 [1,13,7,15,4,12,10,8,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step442137 : Forces 13 101 16 [1,13,7,0,4,12,10,8,15,6,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step426030 : Forces 13 101 15 [1,13,7,0,4,12,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step442135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390203 : Forces 13 101 14 [1,13,7,0,4,12,10,8,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step426030
  decide +kernel

theorem step390204 : Forces 13 101 14 [1,0,7,13,4,12,10,8,0,6,3,2] [] Required := by
  refine priced 9 [(1,p 0x3262502527162882)] ?_
  decide +kernel

theorem step390205 : Forces 13 101 14 [1,0,7,0,4,12,10,8,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step322912 : Forces 13 101 13 [1,0,7,0,4,12,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step390202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390203⟩, True.intro⟩, step390204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322913 : Forces 13 101 13 [1,0,7,0,4,0,10,8,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step229131 : Forces 13 101 12 [1,0,7,0,4,0,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step322909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322910⟩, True.intro⟩, step322911⟩, True.intro⟩, step322912⟩, True.intro⟩, True.intro⟩, step322913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150160 : Forces 13 101 11 [1,0,7,0,4,0,10,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229131
  decide +kernel

theorem step150161 : Forces 13 101 11 [1,0,7,0,4,0,0,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step88014 : Forces 13 101 10 [1,0,7,0,4,0,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step150156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150157⟩, True.intro⟩, step150158⟩, True.intro⟩, step150159⟩, step150160⟩, True.intro⟩, step150161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42517 : Forces 13 101 9 [1,0,7,0,4,0,0,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88014
  decide +kernel

theorem step42518 : Forces 13 101 9 [1,0,7,0,4,0,0,0,8,6,3,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2890628f1883162882),(1041,p 0x9a278c628b14830e1882),(625,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step19181 : Forces 13 101 8 [1,0,7,0,4,0,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42513⟩, True.intro⟩, step42514⟩, True.intro⟩, step42515⟩, step42516⟩, step42517⟩, step42518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19182 : Forces 13 101 8 [1,0,0,7,4,0,0,0,0,6,3,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step19183 : Forces 13 101 8 [1,0,0,0,4,7,0,0,0,6,3,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step42519 : Forces 13 101 9 [1,0,0,0,4,0,7,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step42520 : Forces 13 101 9 [1,8,0,0,4,0,7,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step150162 : Forces 13 101 11 [1,0,8,0,4,0,7,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step150163 : Forces 13 101 11 [1,10,8,0,4,0,7,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step150164 : Forces 13 101 11 [1,0,8,10,4,0,7,0,0,6,3,2] [] Required := by
  refine priced 5000 [(357,p 0xcb25a0e448314398818c3162882),(238,p 0x55121071e398a18c40e1882),(298,p 0x2a890838d18c50e1882)] ?_
  decide +kernel

theorem step150165 : Forces 13 101 11 [1,0,8,0,4,10,7,0,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(417,p 0x32990838b14830e1882),(833,p 0x2e890838b14830e1882),(417,p 0x2e890838910830e1882),(2917,p 0x4210)] ?_
  decide +kernel

theorem step322914 : Forces 13 101 13 [1,0,8,0,4,0,7,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step426031 : Forces 13 101 15 [1,12,8,0,4,0,7,10,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step442138 : Forces 13 101 16 [1,12,8,14,4,0,7,10,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442139 : Forces 13 101 16 [1,12,8,14,4,15,7,10,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step442140 : Forces 13 101 16 [1,12,8,14,4,0,7,10,15,6,3,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step426032 : Forces 13 101 15 [1,12,8,14,4,0,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step442138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442139⟩, True.intro⟩, True.intro⟩, step442140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426033 : Forces 13 101 15 [1,12,8,0,4,14,7,10,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step426034 : Forces 13 101 15 [1,12,8,0,4,0,7,10,14,6,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step390206 : Forces 13 101 14 [1,12,8,0,4,0,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step426031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426032⟩, True.intro⟩, step426033⟩, True.intro⟩, True.intro⟩, step426034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322915 : Forces 13 101 13 [1,12,8,0,4,0,7,10,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step390206
  decide +kernel

theorem step390207 : Forces 13 101 14 [1,0,8,12,4,0,7,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252726418a1cc4162882),(1,p 0x324a50252722398a18c4122082),(1,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step442141 : Forces 13 101 16 [1,13,8,12,4,0,7,10,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442142 : Forces 13 101 16 [1,13,8,12,4,15,7,10,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step442143 : Forces 13 101 16 [1,13,8,12,4,0,7,10,15,6,3,2] [] Required := by
  refine collision 2 5 8 11 24 ?_
  decide +kernel

theorem step426035 : Forces 13 101 15 [1,13,8,12,4,0,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step442141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442142⟩, True.intro⟩, True.intro⟩, step442143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390208 : Forces 13 101 14 [1,13,8,12,4,0,7,10,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step426035
  decide +kernel

theorem step390209 : Forces 13 101 14 [1,0,8,12,4,13,7,10,0,6,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step390210 : Forces 13 101 14 [1,0,8,12,4,0,7,10,13,6,3,2] [] Required := by
  refine collision 2 5 8 12 24 ?_
  decide +kernel

theorem step322916 : Forces 13 101 13 [1,0,8,12,4,0,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step390207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390209⟩, True.intro⟩, True.intro⟩, step390210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390211 : Forces 13 101 14 [1,0,8,0,4,12,7,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step442144 : Forces 13 101 16 [1,13,8,0,4,12,7,10,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step442145 : Forces 13 101 16 [1,13,8,15,4,12,7,10,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step442146 : Forces 13 101 16 [1,13,8,0,4,12,7,10,15,6,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step426036 : Forces 13 101 15 [1,13,8,0,4,12,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step442144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390212 : Forces 13 101 14 [1,13,8,0,4,12,7,10,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step426036
  decide +kernel

theorem step390213 : Forces 13 101 14 [1,0,8,13,4,12,7,10,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step390214 : Forces 13 101 14 [1,0,8,0,4,12,7,10,13,6,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step322917 : Forces 13 101 13 [1,0,8,0,4,12,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step390211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390212⟩, True.intro⟩, step390213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322918 : Forces 13 101 13 [1,0,8,0,4,0,7,10,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step229132 : Forces 13 101 12 [1,0,8,0,4,0,7,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step322914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322915⟩, True.intro⟩, step322916⟩, True.intro⟩, step322917⟩, True.intro⟩, True.intro⟩, step322918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150166 : Forces 13 101 11 [1,0,8,0,4,0,7,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229132
  decide +kernel

theorem step150167 : Forces 13 101 11 [1,0,8,0,4,0,7,0,10,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x5c941c78e628d14830e1882),(278,p 0x4c841c78e628d14830e1882),(833,p 0x4c841c78c628b14830e1882),(556,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step88015 : Forces 13 101 10 [1,0,8,0,4,0,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step150162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150163⟩, True.intro⟩, step150164⟩, True.intro⟩, step150165⟩, True.intro⟩, step150166⟩, step150167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42521 : Forces 13 101 9 [1,0,8,0,4,0,7,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88015
  decide +kernel

theorem step42522 : Forces 13 101 9 [1,0,0,8,4,0,7,0,0,6,3,2] [] Required := by
  refine priced 9998 [(571,p 0x1964b41c89062883106962882),(286,p 0x194c841c88e62873105922082),(143,p 0x194c841c78e628631058e1882),(1571,p 0x990840631838a1082)] ?_
  decide +kernel

theorem step42523 : Forces 13 101 9 [1,0,0,0,4,8,7,0,0,6,3,2] [] Required := by
  refine priced 10001 [(833,p 0x194c841c420c21051a58e1882),(834,p 0x65321071a38e1882),(1666,p 0x4d121071638a1082)] ?_
  decide +kernel

theorem step150168 : Forces 13 101 11 [1,0,0,0,4,0,7,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step150169 : Forces 13 101 11 [1,10,0,0,4,0,7,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step322919 : Forces 13 101 13 [1,0,10,0,4,0,7,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step426037 : Forces 13 101 15 [1,12,10,0,4,0,7,8,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step426038 : Forces 13 101 15 [1,12,10,14,4,0,7,8,0,6,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98940c49c89062873103186),(2500,p 0x318c)] ?_
  decide +kernel

theorem step448608 : Forces 13 101 17 [1,12,10,0,4,14,7,8,0,6,3,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step450358 : Forces 13 101 18 [1,12,10,16,4,14,7,8,0,6,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450359 : Forces 13 101 18 [1,12,10,16,4,14,7,8,17,6,3,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step448609 : Forces 13 101 17 [1,12,10,16,4,14,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step450358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448610 : Forces 13 101 17 [1,12,10,0,4,14,7,8,16,6,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step442147 : Forces 13 101 16 [1,12,10,0,4,14,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step448608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426039 : Forces 13 101 15 [1,12,10,0,4,14,7,8,0,6,3,2] [] Required := by
  refine advance 6 8 ?_ step442147
  decide +kernel

theorem step426040 : Forces 13 101 15 [1,12,10,0,4,0,7,8,14,6,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step390215 : Forces 13 101 14 [1,12,10,0,4,0,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step426037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426038⟩, True.intro⟩, step426039⟩, True.intro⟩, True.intro⟩, step426040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322920 : Forces 13 101 13 [1,12,10,0,4,0,7,8,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step390215
  decide +kernel

theorem step322921 : Forces 13 101 13 [1,0,10,12,4,0,7,8,0,6,3,2] [] Required := by
  refine priced 9998 [(526,p 0x64c4a0624e4c831439881cc3162882),(263,p 0x64c4a0624e448314398818c3162882),(1843,p 0x18c60a1082)] ?_
  decide +kernel

theorem step322922 : Forces 13 101 13 [1,0,10,0,4,12,7,8,0,6,3,2] [] Required := by
  refine priced 10000 [(714,p 0x19312812938d14830e1882),(2857,p 0x4a5214840a1082),(715,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step322923 : Forces 13 101 13 [1,0,10,0,4,0,7,8,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step229133 : Forces 13 101 12 [1,0,10,0,4,0,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step322919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322920⟩, True.intro⟩, step322921⟩, True.intro⟩, step322922⟩, True.intro⟩, True.intro⟩, step322923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150170 : Forces 13 101 11 [1,0,10,0,4,0,7,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229133
  decide +kernel

theorem step150171 : Forces 13 101 11 [1,0,0,10,4,0,7,8,0,6,3,2] [] Required := by
  refine priced 10005 [(556,p 0xc98940c49c99062883106962882),(1111,p 0x4a5234631438a1082),(1666,p 0x12948631838a1082)] ?_
  decide +kernel

theorem step150172 : Forces 13 101 11 [1,0,0,0,4,10,7,8,0,6,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1925281a48e1882),(1666,p 0x25291638a1082)] ?_
  decide +kernel

theorem step150173 : Forces 13 101 11 [1,0,0,0,4,0,7,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1320c51e5962882),(1,p 0x111cc51a4922082),(1,p 0xf18c51638e1882)] ?_
  decide +kernel

theorem step88016 : Forces 13 101 10 [1,0,0,0,4,0,7,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step150168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150169⟩, step150170⟩, step150171⟩, True.intro⟩, step150172⟩, True.intro⟩, True.intro⟩, step150173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42524 : Forces 13 101 9 [1,0,0,0,4,0,7,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88016
  decide +kernel

theorem step42525 : Forces 13 101 9 [1,0,0,0,4,0,7,0,8,6,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19184 : Forces 13 101 8 [1,0,0,0,4,0,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42520⟩, step42521⟩, step42522⟩, True.intro⟩, step42523⟩, True.intro⟩, step42524⟩, step42525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42526 : Forces 13 101 9 [1,0,0,0,4,0,0,7,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step42527 : Forces 13 101 9 [1,8,0,0,4,0,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step150174 : Forces 13 101 11 [1,0,8,0,4,0,0,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step150175 : Forces 13 101 11 [1,10,8,0,4,0,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step150176 : Forces 13 101 11 [1,0,8,10,4,0,0,7,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0xc989415448314398818c3162882),(769,p 0x2a4a5044f18c50e1882),(385,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step322924 : Forces 13 101 13 [1,0,8,0,4,10,0,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step322925 : Forces 13 101 13 [1,12,8,0,4,10,0,7,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839468c41852082902),(1667,p 0x12948739c2108),(833,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step322926 : Forces 13 101 13 [1,0,8,12,4,10,0,7,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step390216 : Forces 13 101 14 [1,0,8,0,4,10,12,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step390217 : Forces 13 101 14 [1,13,8,0,4,10,12,7,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step390218 : Forces 13 101 14 [1,0,8,13,4,10,12,7,0,6,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262502527122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step390219 : Forces 13 101 14 [1,0,8,0,4,10,12,7,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step322927 : Forces 13 101 13 [1,0,8,0,4,10,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step390216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390217⟩, True.intro⟩, step390218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322928 : Forces 13 101 13 [1,0,8,0,4,10,0,7,12,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d14830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step229134 : Forces 13 101 12 [1,0,8,0,4,10,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step322924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322925⟩, True.intro⟩, step322926⟩, True.intro⟩, True.intro⟩, step322927⟩, True.intro⟩, step322928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150177 : Forces 13 101 11 [1,0,8,0,4,10,0,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229134
  decide +kernel

theorem step322929 : Forces 13 101 13 [1,0,8,0,4,0,10,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step426041 : Forces 13 101 15 [1,12,8,0,4,0,10,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step442148 : Forces 13 101 16 [1,12,8,14,4,0,10,7,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448611 : Forces 13 101 17 [1,12,8,14,4,15,10,7,0,6,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step448612 : Forces 13 101 17 [1,12,8,14,4,15,10,7,16,6,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step442149 : Forces 13 101 16 [1,12,8,14,4,15,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step448611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442150 : Forces 13 101 16 [1,12,8,14,4,0,10,7,15,6,3,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step426042 : Forces 13 101 15 [1,12,8,14,4,0,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step442148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442149⟩, True.intro⟩, True.intro⟩, step442150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442151 : Forces 13 101 16 [1,12,8,0,4,14,10,7,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step442152 : Forces 13 101 16 [1,12,8,15,4,14,10,7,0,6,3,2] [] Required := by
  refine collision 1 4 4 8 35 ?_
  decide +kernel

theorem step442153 : Forces 13 101 16 [1,12,8,0,4,14,10,7,15,6,3,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step426043 : Forces 13 101 15 [1,12,8,0,4,14,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step442151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426044 : Forces 13 101 15 [1,12,8,0,4,0,10,7,14,6,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step390220 : Forces 13 101 14 [1,12,8,0,4,0,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step426041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426042⟩, True.intro⟩, step426043⟩, True.intro⟩, True.intro⟩, step426044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322930 : Forces 13 101 13 [1,12,8,0,4,0,10,7,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step390220
  decide +kernel

theorem step322931 : Forces 13 101 13 [1,0,8,12,4,0,10,7,0,6,3,2] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e448314398818c3162882),(1,p 0xd18c50a1082)] ?_
  decide +kernel

theorem step390221 : Forces 13 101 14 [1,0,8,0,4,12,10,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step390222 : Forces 13 101 14 [1,13,8,0,4,12,10,7,0,6,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step390223 : Forces 13 101 14 [1,0,8,13,4,12,10,7,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step390224 : Forces 13 101 14 [1,0,8,0,4,12,10,7,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step322932 : Forces 13 101 13 [1,0,8,0,4,12,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step390221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step390222⟩, True.intro⟩, step390223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322933 : Forces 13 101 13 [1,0,8,0,4,0,10,7,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step229135 : Forces 13 101 12 [1,0,8,0,4,0,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step322929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322930⟩, True.intro⟩, step322931⟩, True.intro⟩, step322932⟩, True.intro⟩, True.intro⟩, step322933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150178 : Forces 13 101 11 [1,0,8,0,4,0,10,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229135
  decide +kernel

theorem step150179 : Forces 13 101 11 [1,0,8,0,4,0,0,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step88017 : Forces 13 101 10 [1,0,8,0,4,0,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step150174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150175⟩, True.intro⟩, step150176⟩, True.intro⟩, step150177⟩, step150178⟩, True.intro⟩, step150179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42528 : Forces 13 101 9 [1,0,8,0,4,0,0,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88017
  decide +kernel

theorem step42529 : Forces 13 101 9 [1,0,0,8,4,0,0,7,0,6,3,2] [] Required := by
  refine priced 9998 [(303,p 0x1931282a89062883106962882),(424,p 0x1931282689062883106962882),(91,p 0x1931282688e62863105962882),(121,p 0x1931282688e62863105922082),(91,p 0x1931282678c62863105922082),(425,p 0x4a5244631838a1082),(666,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step42530 : Forces 13 101 9 [1,0,0,0,4,8,0,7,0,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc20e51a58e1882),(1666,p 0x1238a1082)] ?_
  decide +kernel

theorem step150180 : Forces 13 101 11 [1,0,0,0,4,0,8,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step150181 : Forces 13 101 11 [1,10,0,0,4,0,8,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step322934 : Forces 13 101 13 [1,0,10,0,4,0,8,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step426045 : Forces 13 101 15 [1,12,10,0,4,0,8,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step426046 : Forces 13 101 15 [1,12,10,14,4,0,8,7,0,6,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98940c49c89062873103186),(2500,p 0x318c)] ?_
  decide +kernel

theorem step426047 : Forces 13 101 15 [1,12,10,0,4,14,8,7,0,6,3,2] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step426048 : Forces 13 101 15 [1,12,10,0,4,0,8,7,14,6,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step390225 : Forces 13 101 14 [1,12,10,0,4,0,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step426045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426046⟩, True.intro⟩, step426047⟩, True.intro⟩, True.intro⟩, step426048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322935 : Forces 13 101 13 [1,12,10,0,4,0,8,7,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step390225
  decide +kernel

theorem step322936 : Forces 13 101 13 [1,0,10,12,4,0,8,7,0,6,3,2] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e448314398818c3162882),(1,p 0xd18c50a1082)] ?_
  decide +kernel

theorem step322937 : Forces 13 101 13 [1,0,10,0,4,12,8,7,0,6,3,2] [] Required := by
  refine priced 10000 [(714,p 0x19312812938d14830e1882),(2857,p 0x4a5214840a1082),(715,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step322938 : Forces 13 101 13 [1,0,10,0,4,0,8,7,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step229136 : Forces 13 101 12 [1,0,10,0,4,0,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step322934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322935⟩, True.intro⟩, step322936⟩, True.intro⟩, step322937⟩, True.intro⟩, True.intro⟩, step322938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150182 : Forces 13 101 11 [1,0,10,0,4,0,8,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step229136
  decide +kernel

theorem step150183 : Forces 13 101 11 [1,0,0,10,4,0,8,7,0,6,3,2] [] Required := by
  refine priced 10005 [(556,p 0xc98940c49c99062883106962882),(1111,p 0x4a5234631438a1082),(1666,p 0x12948631838a1082)] ?_
  decide +kernel

theorem step150184 : Forces 13 101 11 [1,0,0,0,4,10,8,7,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x32625025271e58e1882),(2500,p 0x25291638a1082)] ?_
  decide +kernel

theorem step150185 : Forces 13 101 11 [1,0,0,0,4,0,8,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1320c51e5962882),(1,p 0x111cc51a4922082),(1,p 0xf18c51638e1882)] ?_
  decide +kernel

theorem step88018 : Forces 13 101 10 [1,0,0,0,4,0,8,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step150180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150181⟩, step150182⟩, step150183⟩, True.intro⟩, step150184⟩, True.intro⟩, True.intro⟩, step150185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42531 : Forces 13 101 9 [1,0,0,0,4,0,8,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88018
  decide +kernel

theorem step42532 : Forces 13 101 9 [1,0,0,0,4,0,0,7,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step19185 : Forces 13 101 8 [1,0,0,0,4,0,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step42526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42527⟩, step42528⟩, step42529⟩, True.intro⟩, step42530⟩, step42531⟩, True.intro⟩, step42532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19186 : Forces 13 101 8 [1,0,0,0,4,0,0,0,7,6,3,2] [] Required := by
  refine priced 10000 [(294,p 0x1965320c51e6962882),(294,p 0x194d11cc51e5962882),(294,p 0x1344f1cc51a58e1882),(883,p 0x1344f18c51638e1882),(294,p 0x113cf18c51638a1082)] ?_
  decide +kernel

theorem step8776 : Forces 13 101 7 [1,0,0,0,4,0,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step19179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19180⟩, step19181⟩, step19182⟩, True.intro⟩, step19183⟩, step19184⟩, step19185⟩, step19186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8777 : Forces 13 101 7 [1,0,0,0,0,4,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step42533 : Forces 13 101 9 [1,6,0,0,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
