import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13705 : Forces 13 101 8 [1,0,0,0,3,5,0,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

theorem step13706 : Forces 13 101 8 [1,7,0,0,3,5,0,0,0,0,2,4] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step63426 : Forces 13 101 10 [1,0,7,0,3,5,0,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step63427 : Forces 13 101 10 [1,9,7,0,3,5,0,0,0,0,2,4] [] Required := by
  refine priced 9999 [(714,p 0x32cb2992730939478c41862083102),(715,p 0x194d13c73982108),(1428,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step63428 : Forces 13 101 10 [1,0,7,9,3,5,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step63429 : Forces 13 101 10 [1,0,7,0,3,5,9,0,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x32cb2620e2d061482911c831e3882),(278,p 0x32cb2520e250612828f1c831a3082),(324,p 0xcb2990838d14830e1882),(1065,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step117171 : Forces 13 101 11 [1,0,7,0,3,5,0,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275203 : Forces 13 101 13 [1,10,7,0,3,5,0,9,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275204 : Forces 13 101 13 [1,10,7,12,3,5,0,9,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step275205 : Forces 13 101 13 [1,10,7,0,3,5,12,9,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step361076 : Forces 13 101 14 [1,10,7,0,3,5,0,9,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361077 : Forces 13 101 14 [1,10,7,13,3,5,0,9,12,0,2,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step361078 : Forces 13 101 14 [1,10,7,0,3,5,13,9,12,0,2,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step409952 : Forces 13 101 15 [1,10,7,0,3,5,0,9,12,13,2,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step409953 : Forces 13 101 15 [1,10,7,14,3,5,0,9,12,13,2,4] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step409954 : Forces 13 101 15 [1,10,7,0,3,5,14,9,12,13,2,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step361079 : Forces 13 101 14 [1,10,7,0,3,5,0,9,12,13,2,4] [] Required := by
  refine splitGap ?_ step409952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409953⟩, True.intro⟩, True.intro⟩, step409954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275206 : Forces 13 101 13 [1,10,7,0,3,5,0,9,12,0,2,4] [] Required := by
  refine splitGap ?_ step361076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361077⟩, True.intro⟩, True.intro⟩, step361078⟩, True.intro⟩, True.intro⟩, step361079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275207 : Forces 13 101 13 [1,10,7,0,3,5,0,9,0,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step186881 : Forces 13 101 12 [1,10,7,0,3,5,0,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step275203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275204⟩, True.intro⟩, True.intro⟩, step275205⟩, True.intro⟩, step275206⟩, step275207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117172 : Forces 13 101 11 [1,10,7,0,3,5,0,9,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186881
  decide +kernel

theorem step117173 : Forces 13 101 11 [1,0,7,10,3,5,0,9,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step117174 : Forces 13 101 11 [1,0,7,0,3,5,10,9,0,0,2,4] [] Required := by
  refine priced 9999 [(291,p 0x1964c4a0624e312616929320831e3882),(132,p 0x1964c4a0524e25261292911c831a3082),(1244,p 0xca64a5014840e1882),(105,p 0x25290a1082)] ?_
  decide +kernel

theorem step117175 : Forces 13 101 11 [1,0,7,0,3,5,0,9,10,0,2,4] [] Required := by
  refine priced 10001 [(143,p 0x19314918a41724e612728f18831a3082),(286,p 0x19314918a41324e612728f18831a3082),(142,p 0x19314918a41324e612728f1883162882),(572,p 0x19314916a41320e610728d14830e1882)] ?_
  decide +kernel

theorem step117176 : Forces 13 101 11 [1,0,7,0,3,5,0,9,0,10,2,4] [] Required := by
  refine priced 10002 [(1667,p 0xc92941120e610728d18830e1882),(1666,p 0x25290a1082)] ?_
  decide +kernel

theorem step63430 : Forces 13 101 10 [1,0,7,0,3,5,0,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step117171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117172⟩, True.intro⟩, step117173⟩, True.intro⟩, True.intro⟩, step117174⟩, True.intro⟩, step117175⟩, step117176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63431 : Forces 13 101 10 [1,0,7,0,3,5,0,0,9,0,2,4] [] Required := by
  refine priced 10001 [(690,p 0x32629265324e612728f1883162882),(344,p 0x3262924d120e60e728d14830e1882),(345,p 0xc96a49344739839ca14840e1882)] ?_
  decide +kernel

theorem step63432 : Forces 13 101 10 [1,0,7,0,3,5,0,0,0,9,2,4] [] Required := by
  refine priced 10 [(2,p 0x194d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step29803 : Forces 13 101 9 [1,0,7,0,3,5,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63427⟩, True.intro⟩, step63428⟩, True.intro⟩, True.intro⟩, step63429⟩, step63430⟩, step63431⟩, step63432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13707 : Forces 13 101 8 [1,0,7,0,3,5,0,0,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step29803
  decide +kernel

theorem step13708 : Forces 13 101 8 [1,0,0,7,3,5,0,0,0,0,2,4] [] Required := by
  refine priced 10002 [(203,p 0x65965324e610728839079a3082),(565,p 0x65965324e61072873905962882),(204,p 0x6595d320e61072873905962882),(68,p 0x32ca678e730739448a1082),(237,p 0x329a278e730739438a1082),(68,p 0x194d13c739838a1082),(45,p 0x65321080a1082)] ?_
  decide +kernel

theorem step13709 : Forces 13 101 8 [1,0,0,0,3,5,7,0,0,0,2,4] [] Required := by
  refine priced 10005 [(321,p 0x65964c41c5a0c29052279e3882),(192,p 0x65964a41c4a0c25051e79a3082),(192,p 0x1965321071a58e1882),(449,p 0x194d321071638e1882),(384,p 0x5c94a438a1082)] ?_
  decide +kernel

theorem step63433 : Forces 13 101 10 [1,0,0,0,3,5,0,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step186882 : Forces 13 101 12 [1,9,0,0,3,5,0,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step275208 : Forces 13 101 13 [1,9,11,0,3,5,0,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275209 : Forces 13 101 13 [1,9,11,12,3,5,0,7,0,0,2,4] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step275210 : Forces 13 101 13 [1,9,11,0,3,5,12,7,0,0,2,4] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step275211 : Forces 13 101 13 [1,9,11,0,3,5,0,7,12,0,2,4] [] Required := by
  refine priced 10001 [(741,p 0xc98a48c520992730939478c41852082902),(370,p 0x3262922d482641cc20e51a2906)] ?_
  decide +kernel

theorem step361080 : Forces 13 101 14 [1,9,11,0,3,5,0,7,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361081 : Forces 13 101 14 [1,9,11,13,3,5,0,7,0,12,2,4] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step361082 : Forces 13 101 14 [1,9,11,0,3,5,13,7,0,12,2,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step361083 : Forces 13 101 14 [1,9,11,0,3,5,0,7,13,12,2,4] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step275212 : Forces 13 101 13 [1,9,11,0,3,5,0,7,0,12,2,4] [] Required := by
  refine splitGap ?_ step361080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361081⟩, True.intro⟩, True.intro⟩, step361082⟩, True.intro⟩, step361083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186883 : Forces 13 101 12 [1,9,11,0,3,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275209⟩, True.intro⟩, True.intro⟩, step275210⟩, True.intro⟩, step275211⟩, step275212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186884 : Forces 13 101 12 [1,9,0,11,3,5,0,7,0,0,2,4] [] Required := by
  refine priced 9999 [(556,p 0x1964c4a0a92730939441c834618830c2),(277,p 0x1964b4a0990730839439c834618830c2),(1111,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step186885 : Forces 13 101 12 [1,9,0,0,3,5,11,7,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0x1964c4a0624e312616929344818838c2),(1153,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step186886 : Forces 13 101 12 [1,9,0,0,3,5,0,7,11,0,2,4] [] Required := by
  refine priced 10001 [(741,p 0x19314918a41324e612728f34518828c2),(370,p 0x19314916a41320e610728d2c318818c2)] ?_
  decide +kernel

theorem step275213 : Forces 13 101 13 [1,9,0,0,3,5,0,7,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step409955 : Forces 13 101 15 [1,9,12,0,3,5,0,7,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step409956 : Forces 13 101 15 [1,9,12,14,3,5,0,7,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409957 : Forces 13 101 15 [1,9,12,0,3,5,14,7,0,11,2,4] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step409958 : Forces 13 101 15 [1,9,12,0,3,5,0,7,14,11,2,4] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step361084 : Forces 13 101 14 [1,9,12,0,3,5,0,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step409955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409956⟩, True.intro⟩, True.intro⟩, step409957⟩, True.intro⟩, step409958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275214 : Forces 13 101 13 [1,9,12,0,3,5,0,7,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361084
  decide +kernel

theorem step275215 : Forces 13 101 13 [1,9,0,12,3,5,0,7,0,11,2,4] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step275216 : Forces 13 101 13 [1,9,0,0,3,5,12,7,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step275217 : Forces 13 101 13 [1,9,0,0,3,5,0,7,12,11,2,4] [] Required := by
  refine priced 10002 [(476,p 0x1324e610728f34518828c2),(953,p 0x1120e610728d2c318818c2),(476,p 0x18c6)] ?_
  decide +kernel

theorem step186887 : Forces 13 101 12 [1,9,0,0,3,5,0,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step275213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275214⟩, step275215⟩, True.intro⟩, True.intro⟩, step275216⟩, True.intro⟩, step275217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117177 : Forces 13 101 11 [1,9,0,0,3,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186883⟩, step186884⟩, True.intro⟩, True.intro⟩, step186885⟩, True.intro⟩, step186886⟩, step186887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63434 : Forces 13 101 10 [1,9,0,0,3,5,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117177
  decide +kernel

theorem step117178 : Forces 13 101 11 [1,0,9,0,3,5,0,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275218 : Forces 13 101 13 [1,10,9,0,3,5,0,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275219 : Forces 13 101 13 [1,10,9,12,3,5,0,7,0,0,2,4] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step275220 : Forces 13 101 13 [1,10,9,0,3,5,12,7,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step275221 : Forces 13 101 13 [1,10,9,0,3,5,0,7,12,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step361085 : Forces 13 101 14 [1,10,9,0,3,5,0,7,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step361086 : Forces 13 101 14 [1,10,9,13,3,5,0,7,0,12,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step361087 : Forces 13 101 14 [1,10,9,0,3,5,13,7,0,12,2,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step361088 : Forces 13 101 14 [1,10,9,0,3,5,0,7,13,12,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275222 : Forces 13 101 13 [1,10,9,0,3,5,0,7,0,12,2,4] [] Required := by
  refine splitGap ?_ step361085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361086⟩, True.intro⟩, True.intro⟩, step361087⟩, True.intro⟩, step361088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186888 : Forces 13 101 12 [1,10,9,0,3,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275219⟩, True.intro⟩, True.intro⟩, step275220⟩, True.intro⟩, step275221⟩, step275222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117179 : Forces 13 101 11 [1,10,9,0,3,5,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186888
  decide +kernel

theorem step117180 : Forces 13 101 11 [1,0,9,10,3,5,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step117181 : Forces 13 101 11 [1,0,9,0,3,5,10,7,0,0,2,4] [] Required := by
  refine priced 9999 [(291,p 0x1964c4a0624e312616929320831e3882),(132,p 0x1964c4a0524e25261292911c831a3082),(1244,p 0xca64a5014840e1882),(105,p 0x25290a1082)] ?_
  decide +kernel

theorem step117182 : Forces 13 101 11 [1,0,9,0,3,5,0,7,10,0,2,4] [] Required := by
  refine priced 10001 [(143,p 0x19314918a41724e612728f18831a3082),(286,p 0x19314918a41324e612728f18831a3082),(142,p 0x19314918a41324e612728f1883162882),(572,p 0x19314916a41320e610728d14830e1882)] ?_
  decide +kernel

theorem step117183 : Forces 13 101 11 [1,0,9,0,3,5,0,7,0,10,2,4] [] Required := by
  refine priced 10001 [(741,p 0xc98941324e610728f1883162882),(370,p 0xb92941120e610728d14830e1882),(1111,p 0x4a521ce70a1082)] ?_
  decide +kernel

theorem step63435 : Forces 13 101 10 [1,0,9,0,3,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step117178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117179⟩, True.intro⟩, step117180⟩, True.intro⟩, True.intro⟩, step117181⟩, True.intro⟩, step117182⟩, step117183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63436 : Forces 13 101 10 [1,0,0,9,3,5,0,7,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98941324e61272883906962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step63437 : Forces 13 101 10 [1,0,0,0,3,5,9,7,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step63438 : Forces 13 101 10 [1,0,0,0,3,5,0,7,9,0,2,4] [] Required := by
  refine priced 10000 [(559,p 0x32629231482a49cc24e51e69a3082),(210,p 0x32629231482649cc24e51a68e1882),(70,p 0x32629231482641cc20e51a68e1882),(210,p 0x32629231482641cc20e51a58e1882)] ?_
  decide +kernel

theorem step63439 : Forces 13 101 10 [1,0,0,0,3,5,0,7,0,9,2,4] [] Required := by
  refine priced 10002 [(238,p 0x1931282649cc20e51e6962882),(714,p 0x192d282241cc20e51a58e1882),(477,p 0x1725282241cc20e51a58e1882),(714,p 0x4a521ce71638a1082),(952,p 0x38a1082)] ?_
  decide +kernel

theorem step29804 : Forces 13 101 9 [1,0,0,0,3,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63434⟩, step63435⟩, step63436⟩, True.intro⟩, True.intro⟩, step63437⟩, True.intro⟩, step63438⟩, step63439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13710 : Forces 13 101 8 [1,0,0,0,3,5,0,7,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step29804
  decide +kernel

theorem step13711 : Forces 13 101 8 [1,0,0,0,3,5,0,0,7,0,2,4] [] Required := by
  refine priced 9999 [(769,p 0x64c524ca649cc24e51e6962882),(513,p 0x64c5249a239cc1ce51a38e1882),(256,p 0x739c38a1082),(513,p 0x38a1082),(128,p 0xa1082)] ?_
  decide +kernel

theorem step13712 : Forces 13 101 8 [1,0,0,0,3,5,0,0,0,7,2,4] [] Required := by
  refine priced 40 [(1,p 0x32ca641cc20e51e6962882),(3,p 0x32ba241cc20e51a58e1882),(2,p 0x2a8a239cc1ce51a48e1882),(6,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step6533 : Forces 13 101 7 [1,0,0,0,3,5,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13706⟩, step13707⟩, step13708⟩, True.intro⟩, True.intro⟩, step13709⟩, step13710⟩, step13711⟩, step13712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2609 : Forces 13 101 6 [1,0,0,0,3,5,0,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6533
  decide +kernel

theorem step13713 : Forces 13 101 8 [1,0,0,0,3,0,5,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
