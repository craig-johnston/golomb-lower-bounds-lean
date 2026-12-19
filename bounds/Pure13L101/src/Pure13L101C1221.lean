import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36959 : Forces 13 101 9 [1,0,4,0,0,3,0,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step138289 : Forces 13 101 11 [1,8,4,0,0,3,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step138290 : Forces 13 101 11 [1,8,4,10,0,3,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a099273111ca40c51862883142),(4,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step138291 : Forces 13 101 11 [1,8,4,0,10,3,0,6,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step138292 : Forces 13 101 11 [1,8,4,0,0,3,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step215428 : Forces 13 101 12 [1,8,4,0,0,3,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step420172 : Forces 13 101 15 [1,8,4,11,0,3,0,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step420173 : Forces 13 101 15 [1,8,4,11,14,3,0,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step420174 : Forces 13 101 15 [1,8,4,11,0,3,14,6,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step420175 : Forces 13 101 15 [1,8,4,11,0,3,0,6,10,14,5,2] [] Required := by
  refine collision 0 4 8 10 24 ?_
  decide +kernel

theorem step380532 : Forces 13 101 14 [1,8,4,11,0,3,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step420172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420173⟩, True.intro⟩, step420174⟩, True.intro⟩, True.intro⟩, step420175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308199 : Forces 13 101 13 [1,8,4,11,0,3,0,6,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step380532
  decide +kernel

theorem step215429 : Forces 13 101 12 [1,8,4,11,0,3,0,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step308199
  decide +kernel

theorem step439319 : Forces 13 101 16 [1,8,4,0,11,3,0,6,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439320 : Forces 13 101 16 [1,8,4,15,11,3,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step439321 : Forces 13 101 16 [1,8,4,0,11,3,15,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449981 : Forces 13 101 18 [1,8,4,0,11,3,0,6,10,15,5,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449982 : Forces 13 101 18 [1,8,4,17,11,3,0,6,10,15,5,2] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step449983 : Forces 13 101 18 [1,8,4,0,11,3,17,6,10,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step447114 : Forces 13 101 17 [1,8,4,0,11,3,0,6,10,15,5,2] [] Required := by
  refine splitGap ?_ step449981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449982⟩, True.intro⟩, True.intro⟩, step449983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439322 : Forces 13 101 16 [1,8,4,0,11,3,0,6,10,15,5,2] [] Required := by
  refine advance 7 9 ?_ step447114
  decide +kernel

theorem step420176 : Forces 13 101 15 [1,8,4,0,11,3,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step439319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439320⟩, True.intro⟩, True.intro⟩, step439321⟩, True.intro⟩, True.intro⟩, step439322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380533 : Forces 13 101 14 [1,8,4,0,11,3,0,6,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step420176
  decide +kernel

theorem step308200 : Forces 13 101 13 [1,8,4,0,11,3,0,6,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step380533
  decide +kernel

theorem step215430 : Forces 13 101 12 [1,8,4,0,11,3,0,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step308200
  decide +kernel

theorem step215431 : Forces 13 101 12 [1,8,4,0,0,3,11,6,10,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x294a1a2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step215432 : Forces 13 101 12 [1,8,4,0,0,3,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step138293 : Forces 13 101 11 [1,8,4,0,0,3,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step215428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215429⟩, step215430⟩, True.intro⟩, step215431⟩, True.intro⟩, True.intro⟩, step215432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138294 : Forces 13 101 11 [1,8,4,0,0,3,0,6,0,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a503c73986922106),(1,p 0x4a523c73986922106)] ?_
  decide +kernel

theorem step77965 : Forces 13 101 10 [1,8,4,0,0,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step138289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138290⟩, step138291⟩, True.intro⟩, step138292⟩, True.intro⟩, step138293⟩, step138294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36960 : Forces 13 101 9 [1,8,4,0,0,3,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step77965
  decide +kernel

theorem step77966 : Forces 13 101 10 [1,0,4,8,0,3,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step77967 : Forces 13 101 10 [1,9,4,8,0,3,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(213,p 0x1964c4a0992730f18a40c51862883142),(425,p 0x65525282241cc3462903146),(1277,p 0x32a92941120e61a2948),(425,p 0x32992941120e61a2948),(1915,p 0x4a52)] ?_
  decide +kernel

theorem step77968 : Forces 13 101 10 [1,0,4,8,9,3,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step77969 : Forces 13 101 10 [1,0,4,8,0,3,9,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step77970 : Forces 13 101 10 [1,0,4,8,0,3,0,6,9,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step138295 : Forces 13 101 11 [1,0,4,8,0,3,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step138296 : Forces 13 101 11 [1,10,4,8,0,3,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step138297 : Forces 13 101 11 [1,0,4,8,10,3,0,6,0,9,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138298 : Forces 13 101 11 [1,0,4,8,0,3,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step138299 : Forces 13 101 11 [1,0,4,8,0,3,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step77971 : Forces 13 101 10 [1,0,4,8,0,3,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step138295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138296⟩, True.intro⟩, True.intro⟩, step138297⟩, True.intro⟩, step138298⟩, True.intro⟩, step138299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36961 : Forces 13 101 9 [1,0,4,8,0,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step77966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77967⟩, True.intro⟩, True.intro⟩, step77968⟩, True.intro⟩, step77969⟩, True.intro⟩, step77970⟩, step77971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77972 : Forces 13 101 10 [1,0,4,0,8,3,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step308201 : Forces 13 101 13 [1,9,4,0,8,3,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308202 : Forces 13 101 13 [1,9,4,12,8,3,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step308203 : Forces 13 101 13 [1,9,4,0,8,3,12,6,0,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x6532528162106),(1,p 0x5d32528122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step439323 : Forces 13 101 16 [1,9,4,0,8,3,0,6,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439324 : Forces 13 101 16 [1,9,4,15,8,3,0,6,12,0,5,2] [] Required := by
  refine priced 10001 [(335,p 0xc98a48c520992730839441c8),(439,p 0x64c52462904c939841ca),(105,p 0x64c524629044839841ca),(167,p 0x1929492241cc),(460,p 0x314a2241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step439325 : Forces 13 101 16 [1,9,4,0,8,3,15,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step447115 : Forces 13 101 17 [1,9,4,0,8,3,0,6,12,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447116 : Forces 13 101 17 [1,9,4,16,8,3,0,6,12,15,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step447117 : Forces 13 101 17 [1,9,4,0,8,3,16,6,12,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step439326 : Forces 13 101 16 [1,9,4,0,8,3,0,6,12,15,5,2] [] Required := by
  refine splitGap ?_ step447115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447116⟩, True.intro⟩, True.intro⟩, step447117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420177 : Forces 13 101 15 [1,9,4,0,8,3,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step439323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439324⟩, True.intro⟩, True.intro⟩, step439325⟩, True.intro⟩, True.intro⟩, step439326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380534 : Forces 13 101 14 [1,9,4,0,8,3,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step420177
  decide +kernel

theorem step308204 : Forces 13 101 13 [1,9,4,0,8,3,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step380534
  decide +kernel

theorem step439327 : Forces 13 101 16 [1,9,4,0,8,3,0,6,0,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step439328 : Forces 13 101 16 [1,9,4,15,8,3,0,6,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step439329 : Forces 13 101 16 [1,9,4,0,8,3,15,6,0,12,5,2] [] Required := by
  refine priced 2 [(1,p 0x132528122106)] ?_
  decide +kernel

theorem step447118 : Forces 13 101 17 [1,9,4,0,8,3,0,6,15,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447119 : Forces 13 101 17 [1,9,4,16,8,3,0,6,15,12,5,2] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step447120 : Forces 13 101 17 [1,9,4,0,8,3,16,6,15,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439330 : Forces 13 101 16 [1,9,4,0,8,3,0,6,15,12,5,2] [] Required := by
  refine splitGap ?_ step447118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447119⟩, True.intro⟩, True.intro⟩, step447120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420178 : Forces 13 101 15 [1,9,4,0,8,3,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step439327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439328⟩, True.intro⟩, True.intro⟩, step439329⟩, True.intro⟩, step439330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380535 : Forces 13 101 14 [1,9,4,0,8,3,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step420178
  decide +kernel

theorem step308205 : Forces 13 101 13 [1,9,4,0,8,3,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step380535
  decide +kernel

theorem step215433 : Forces 13 101 12 [1,9,4,0,8,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step308201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308202⟩, True.intro⟩, True.intro⟩, step308203⟩, True.intro⟩, step308204⟩, step308205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138300 : Forces 13 101 11 [1,9,4,0,8,3,0,6,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step215433
  decide +kernel

theorem step77973 : Forces 13 101 10 [1,9,4,0,8,3,0,6,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138300
  decide +kernel

theorem step77974 : Forces 13 101 10 [1,0,4,9,8,3,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step77975 : Forces 13 101 10 [1,0,4,0,8,3,9,6,0,0,5,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step77976 : Forces 13 101 10 [1,0,4,0,8,3,0,6,9,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step138301 : Forces 13 101 11 [1,0,4,0,8,3,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138302 : Forces 13 101 11 [1,10,4,0,8,3,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step138303 : Forces 13 101 11 [1,0,4,10,8,3,0,6,0,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step138304 : Forces 13 101 11 [1,0,4,0,8,3,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step138305 : Forces 13 101 11 [1,0,4,0,8,3,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step77977 : Forces 13 101 10 [1,0,4,0,8,3,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step138301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138302⟩, True.intro⟩, step138303⟩, True.intro⟩, True.intro⟩, step138304⟩, True.intro⟩, step138305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36962 : Forces 13 101 9 [1,0,4,0,8,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step77972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77973⟩, True.intro⟩, step77974⟩, True.intro⟩, True.intro⟩, step77975⟩, True.intro⟩, step77976⟩, step77977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36963 : Forces 13 101 9 [1,0,4,0,0,3,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(431,p 0x32c98940c49c624c4d120831a3082),(172,p 0x32a92940949c4a4c3491083122082),(518,p 0xca64a5034910830e1882),(129,p 0xba64a5034910830e1882),(517,p 0x2e4a5234910830e1882)] ?_
  decide +kernel

theorem step77978 : Forces 13 101 10 [1,0,4,0,0,3,0,6,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step77979 : Forces 13 101 10 [1,9,4,0,0,3,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step77980 : Forces 13 101 10 [1,0,4,9,0,3,0,6,8,0,5,2] [] Required := by
  refine priced 5000 [(147,p 0x19314918a41524e622394818a31a3082),(441,p 0x19314916a41324e61e314818a3122082),(221,p 0xf1ce60e1882)] ?_
  decide +kernel

theorem step77981 : Forces 13 101 10 [1,0,4,0,9,3,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step77982 : Forces 13 101 10 [1,0,4,0,0,3,9,6,8,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x19314918a40c51c628c4d120831a3082),(7,p 0x64c52462904cd1883122082),(4,p 0x3252923491083122082),(6,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step77983 : Forces 13 101 10 [1,0,4,0,0,3,0,6,8,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step36964 : Forces 13 101 9 [1,0,4,0,0,3,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step77978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77979⟩, True.intro⟩, step77980⟩, step77981⟩, True.intro⟩, step77982⟩, True.intro⟩, True.intro⟩, step77983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77984 : Forces 13 101 10 [1,0,4,0,0,3,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step77985 : Forces 13 101 10 [1,9,4,0,0,3,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step77986 : Forces 13 101 10 [1,0,4,9,0,3,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step138306 : Forces 13 101 11 [1,0,4,0,9,3,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138307 : Forces 13 101 11 [1,10,4,0,9,3,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step138308 : Forces 13 101 11 [1,0,4,10,9,3,0,6,0,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138309 : Forces 13 101 11 [1,0,4,0,9,3,10,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138310 : Forces 13 101 11 [1,0,4,0,9,3,0,6,10,8,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step77987 : Forces 13 101 10 [1,0,4,0,9,3,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step138306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138307⟩, True.intro⟩, step138308⟩, True.intro⟩, True.intro⟩, step138309⟩, True.intro⟩, step138310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77988 : Forces 13 101 10 [1,0,4,0,0,3,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step77989 : Forces 13 101 10 [1,0,4,0,0,3,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step36965 : Forces 13 101 9 [1,0,4,0,0,3,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step77984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77985⟩, True.intro⟩, step77986⟩, step77987⟩, True.intro⟩, step77988⟩, True.intro⟩, step77989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16572 : Forces 13 101 8 [1,0,4,0,0,3,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step36959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36960⟩, True.intro⟩, step36961⟩, step36962⟩, True.intro⟩, step36963⟩, True.intro⟩, step36964⟩, step36965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7584 : Forces 13 101 7 [1,0,4,0,0,3,0,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16572
  decide +kernel

theorem step36966 : Forces 13 101 9 [1,0,4,0,0,3,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step138311 : Forces 13 101 11 [1,8,4,0,0,3,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step138312 : Forces 13 101 11 [1,8,4,10,0,3,0,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step138313 : Forces 13 101 11 [1,8,4,0,10,3,0,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step138314 : Forces 13 101 11 [1,8,4,0,0,3,10,0,6,0,5,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step215434 : Forces 13 101 12 [1,8,4,0,0,3,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step215435 : Forces 13 101 12 [1,8,4,11,0,3,0,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229482649cc3c62903146)] ?_
  decide +kernel

theorem step439331 : Forces 13 101 16 [1,8,4,0,11,3,0,10,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439332 : Forces 13 101 16 [1,8,4,15,11,3,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step439333 : Forces 13 101 16 [1,8,4,0,11,3,15,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449984 : Forces 13 101 18 [1,8,4,0,11,3,0,10,6,15,5,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449985 : Forces 13 101 18 [1,8,4,17,11,3,0,10,6,15,5,2] [] Required := by
  refine collision 3 5 8 12 28 ?_
  decide +kernel

theorem step449986 : Forces 13 101 18 [1,8,4,0,11,3,17,10,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step447121 : Forces 13 101 17 [1,8,4,0,11,3,0,10,6,15,5,2] [] Required := by
  refine splitGap ?_ step449984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449985⟩, True.intro⟩, True.intro⟩, step449986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439334 : Forces 13 101 16 [1,8,4,0,11,3,0,10,6,15,5,2] [] Required := by
  refine advance 7 9 ?_ step447121
  decide +kernel

theorem step420179 : Forces 13 101 15 [1,8,4,0,11,3,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step439331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439332⟩, True.intro⟩, True.intro⟩, step439333⟩, True.intro⟩, True.intro⟩, step439334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380536 : Forces 13 101 14 [1,8,4,0,11,3,0,10,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step420179
  decide +kernel

theorem step308206 : Forces 13 101 13 [1,8,4,0,11,3,0,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step380536
  decide +kernel

theorem step215436 : Forces 13 101 12 [1,8,4,0,11,3,0,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step308206
  decide +kernel

theorem step439335 : Forces 13 101 16 [1,8,4,0,0,3,11,10,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step439336 : Forces 13 101 16 [1,8,4,15,0,3,11,10,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step439337 : Forces 13 101 16 [1,8,4,0,15,3,11,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step439338 : Forces 13 101 16 [1,8,4,0,0,3,11,10,6,15,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step420180 : Forces 13 101 15 [1,8,4,0,0,3,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step439335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439336⟩, step439337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380537 : Forces 13 101 14 [1,8,4,0,0,3,11,10,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step420180
  decide +kernel

theorem step308207 : Forces 13 101 13 [1,8,4,0,0,3,11,10,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step380537
  decide +kernel

theorem step215437 : Forces 13 101 12 [1,8,4,0,0,3,11,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step308207
  decide +kernel

theorem step215438 : Forces 13 101 12 [1,8,4,0,0,3,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step138315 : Forces 13 101 11 [1,8,4,0,0,3,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step215434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215435⟩, step215436⟩, True.intro⟩, step215437⟩, True.intro⟩, True.intro⟩, step215438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138316 : Forces 13 101 11 [1,8,4,0,0,3,0,0,6,10,5,2] [] Required := by
  refine priced 2 [(1,p 0x113c73986922106)] ?_
  decide +kernel

theorem step77990 : Forces 13 101 10 [1,8,4,0,0,3,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step138311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138312⟩, step138313⟩, True.intro⟩, step138314⟩, step138315⟩, True.intro⟩, step138316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36967 : Forces 13 101 9 [1,8,4,0,0,3,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step77990
  decide +kernel

theorem step36968 : Forces 13 101 9 [1,0,4,8,0,3,0,0,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step77991 : Forces 13 101 10 [1,0,4,0,8,3,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step308208 : Forces 13 101 13 [1,9,4,0,8,3,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308209 : Forces 13 101 13 [1,9,4,12,8,3,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step308210 : Forces 13 101 13 [1,9,4,0,8,3,12,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step439339 : Forces 13 101 16 [1,9,4,0,8,3,0,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439340 : Forces 13 101 16 [1,9,4,15,8,3,0,12,6,0,5,2] [] Required := by
  refine priced 10002 [(441,p 0xc98a48c520992730939439c8),(147,p 0x64c52462904c939839ca),(687,p 0x3262924c839839ca),(49,p 0x3262923c739839ca),(147,p 0x1529491e39cc)] ?_
  decide +kernel

theorem step439341 : Forces 13 101 16 [1,9,4,0,8,3,15,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step447122 : Forces 13 101 17 [1,9,4,0,8,3,0,12,6,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447123 : Forces 13 101 17 [1,9,4,16,8,3,0,12,6,15,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step447124 : Forces 13 101 17 [1,9,4,0,8,3,16,12,6,15,5,2] [] Required := by
  refine collision 6 8 8 12 28 ?_
  decide +kernel

theorem step439342 : Forces 13 101 16 [1,9,4,0,8,3,0,12,6,15,5,2] [] Required := by
  refine splitGap ?_ step447122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447123⟩, True.intro⟩, True.intro⟩, step447124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420181 : Forces 13 101 15 [1,9,4,0,8,3,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step439339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439340⟩, True.intro⟩, True.intro⟩, step439341⟩, True.intro⟩, True.intro⟩, step439342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380538 : Forces 13 101 14 [1,9,4,0,8,3,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step420181
  decide +kernel

theorem step308211 : Forces 13 101 13 [1,9,4,0,8,3,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step380538
  decide +kernel

theorem step308212 : Forces 13 101 13 [1,9,4,0,8,3,0,0,6,12,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf1ce6162106),(3334,p 0x4210)] ?_
  decide +kernel

theorem step215439 : Forces 13 101 12 [1,9,4,0,8,3,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step308208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308209⟩, True.intro⟩, True.intro⟩, step308210⟩, step308211⟩, True.intro⟩, step308212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138317 : Forces 13 101 11 [1,9,4,0,8,3,0,0,6,0,5,2] [] Required := by
  refine advance 4 6 ?_ step215439
  decide +kernel

theorem step77992 : Forces 13 101 10 [1,9,4,0,8,3,0,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138317
  decide +kernel

theorem step77993 : Forces 13 101 10 [1,0,4,9,8,3,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step138318 : Forces 13 101 11 [1,0,4,0,8,3,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step138319 : Forces 13 101 11 [1,10,4,0,8,3,9,0,6,0,5,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step138320 : Forces 13 101 11 [1,0,4,10,8,3,9,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step138321 : Forces 13 101 11 [1,0,4,0,8,3,9,10,6,0,5,2] [] Required := by
  refine priced 10002 [(294,p 0x326292314814a38f1c831a3082),(1177,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step138322 : Forces 13 101 11 [1,0,4,0,8,3,9,0,6,10,5,2] [] Required := by
  refine priced 50 [(2,p 0x15250712830f1883122082),(3,p 0x13250710830d1083122082),(1,p 0x13250710830b10830e1882),(3,p 0x13210710830b10830e1882),(1,p 0x13210710830910830e1882)] ?_
  decide +kernel

theorem step77994 : Forces 13 101 10 [1,0,4,0,8,3,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step138318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138319⟩, True.intro⟩, step138320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138321⟩, True.intro⟩, step138322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77995 : Forces 13 101 10 [1,0,4,0,8,3,0,9,6,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step77996 : Forces 13 101 10 [1,0,4,0,8,3,0,0,6,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step36969 : Forces 13 101 9 [1,0,4,0,8,3,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step77991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77992⟩, True.intro⟩, step77993⟩, True.intro⟩, True.intro⟩, step77994⟩, step77995⟩, True.intro⟩, step77996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77997 : Forces 13 101 10 [1,0,4,0,0,3,8,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step308213 : Forces 13 101 13 [1,9,4,0,0,3,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308214 : Forces 13 101 13 [1,9,4,12,0,3,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c62903146),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step308215 : Forces 13 101 13 [1,9,4,0,12,3,8,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step439343 : Forces 13 101 16 [1,9,4,0,0,3,8,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step439344 : Forces 13 101 16 [1,9,4,15,0,3,8,12,6,0,5,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step439345 : Forces 13 101 16 [1,9,4,0,15,3,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step439346 : Forces 13 101 16 [1,9,4,0,0,3,8,12,6,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step420182 : Forces 13 101 15 [1,9,4,0,0,3,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step439343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439344⟩, step439345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380539 : Forces 13 101 14 [1,9,4,0,0,3,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step420182
  decide +kernel

theorem step308216 : Forces 13 101 13 [1,9,4,0,0,3,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step380539
  decide +kernel

theorem step308217 : Forces 13 101 13 [1,9,4,0,0,3,8,0,6,12,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x264a0e25061e68a41842082102),(741,p 0x99083884187922106),(370,p 0x84207922106)] ?_
  decide +kernel

theorem step215440 : Forces 13 101 12 [1,9,4,0,0,3,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step308213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308214⟩, step308215⟩, True.intro⟩, True.intro⟩, step308216⟩, True.intro⟩, step308217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138323 : Forces 13 101 11 [1,9,4,0,0,3,8,0,6,0,5,2] [] Required := by
  refine advance 5 7 ?_ step215440
  decide +kernel

theorem step77998 : Forces 13 101 10 [1,9,4,0,0,3,8,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step138323
  decide +kernel

theorem step77999 : Forces 13 101 10 [1,0,4,9,0,3,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step138324 : Forces 13 101 11 [1,0,4,0,9,3,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step138325 : Forces 13 101 11 [1,10,4,0,9,3,8,0,6,0,5,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step138326 : Forces 13 101 11 [1,0,4,10,9,3,8,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step138327 : Forces 13 101 11 [1,0,4,0,9,3,8,10,6,0,5,2] [] Required := by
  refine priced 10007 [(233,p 0xc98a48c520628e314614a29320831e3882),(814,p 0xc98a48d1083122082),(348,p 0xc94a48910830e1882)] ?_
  decide +kernel

theorem step138328 : Forces 13 101 11 [1,0,4,0,9,3,8,0,6,10,5,2] [] Required := by
  refine priced 50 [(2,p 0x15250712830f1883122082),(3,p 0x13250710830d1083122082),(1,p 0x13250710830b10830e1882),(3,p 0x13210710830b10830e1882),(1,p 0x13210710830910830e1882)] ?_
  decide +kernel

theorem step78000 : Forces 13 101 10 [1,0,4,0,9,3,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step138324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138325⟩, True.intro⟩, step138326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138327⟩, True.intro⟩, step138328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78001 : Forces 13 101 10 [1,0,4,0,0,3,8,9,6,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x64c524529044d1883122082),(476,p 0x3262923cd1083122082),(477,p 0x3252923c910830e1882),(238,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step78002 : Forces 13 101 10 [1,0,4,0,0,3,8,0,6,9,5,2] [] Required := by
  refine priced 10002 [(667,p 0x54941c4a0c3cd1483122082),(333,p 0x4c941c420c3cd1083122082),(667,p 0x4c941c420c3cd10830e1882),(333,p 0x42103c910830e1882)] ?_
  decide +kernel

theorem step36970 : Forces 13 101 9 [1,0,4,0,0,3,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step77997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77998⟩, True.intro⟩, step77999⟩, step78000⟩, True.intro⟩, True.intro⟩, step78001⟩, True.intro⟩, step78002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78003 : Forces 13 101 10 [1,0,4,0,0,3,0,8,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step78004 : Forces 13 101 10 [1,9,4,0,0,3,0,8,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step78005 : Forces 13 101 10 [1,0,4,9,0,3,0,8,6,0,5,2] [] Required := by
  refine priced 5000 [(147,p 0x19314918a41524e622394818a31a3082),(441,p 0x19314916a41324e61e314818a3122082),(221,p 0xf1ce60e1882)] ?_
  decide +kernel

theorem step78006 : Forces 13 101 10 [1,0,4,0,9,3,0,8,6,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step78007 : Forces 13 101 10 [1,0,4,0,0,3,9,8,6,0,5,2] [] Required := by
  refine priced 10001 [(735,p 0x64c524529044d1883122082),(441,p 0x3262923cd1083122082),(442,p 0x325a923c910830e1882),(294,p 0x34910830e1882)] ?_
  decide +kernel

theorem step78008 : Forces 13 101 10 [1,0,4,0,0,3,0,8,6,9,5,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step36971 : Forces 13 101 9 [1,0,4,0,0,3,0,8,6,0,5,2] [] Required := by
  refine splitGap ?_ step78003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78004⟩, True.intro⟩, step78005⟩, step78006⟩, True.intro⟩, step78007⟩, True.intro⟩, True.intro⟩, step78008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36972 : Forces 13 101 9 [1,0,4,0,0,3,0,0,6,8,5,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16573 : Forces 13 101 8 [1,0,4,0,0,3,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step36966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36967⟩, True.intro⟩, step36968⟩, step36969⟩, True.intro⟩, step36970⟩, step36971⟩, True.intro⟩, step36972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7585 : Forces 13 101 7 [1,0,4,0,0,3,0,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16573
  decide +kernel

theorem step36973 : Forces 13 101 9 [1,0,4,0,0,3,0,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step36974 : Forces 13 101 9 [1,8,4,0,0,3,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step36975 : Forces 13 101 9 [1,0,4,8,0,3,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x1955320e61e314818a3122082),(834,p 0x194d120e61a314814a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step36976 : Forces 13 101 9 [1,0,4,0,8,3,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step36977 : Forces 13 101 9 [1,0,4,0,0,3,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step78009 : Forces 13 101 10 [1,0,4,0,0,3,0,8,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78010 : Forces 13 101 10 [1,9,4,0,0,3,0,8,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step78011 : Forces 13 101 10 [1,0,4,9,0,3,0,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step138329 : Forces 13 101 11 [1,0,4,0,9,3,0,8,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138330 : Forces 13 101 11 [1,10,4,0,9,3,0,8,0,6,5,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138331 : Forces 13 101 11 [1,0,4,10,9,3,0,8,0,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138332 : Forces 13 101 11 [1,0,4,0,9,3,10,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138333 : Forces 13 101 11 [1,0,4,0,9,3,0,8,10,6,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step78012 : Forces 13 101 10 [1,0,4,0,9,3,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step138329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138330⟩, True.intro⟩, step138331⟩, True.intro⟩, True.intro⟩, step138332⟩, True.intro⟩, step138333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78013 : Forces 13 101 10 [1,0,4,0,0,3,9,8,0,6,5,2] [] Required := by
  refine priced 3335 [(139,p 0xc98940c49c624c4d120831a3082),(486,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step78014 : Forces 13 101 10 [1,0,4,0,0,3,0,8,9,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step36978 : Forces 13 101 9 [1,0,4,0,0,3,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step78009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78010⟩, True.intro⟩, step78011⟩, step78012⟩, True.intro⟩, step78013⟩, True.intro⟩, step78014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36979 : Forces 13 101 9 [1,0,4,0,0,3,0,0,8,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0xcaa51cc44f1c83122082),(571,p 0xaa641cc3cd1883122082),(572,p 0xaa241cc3cd10830e1882),(285,p 0xa9e39cc34910830e1882),(572,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16574 : Forces 13 101 8 [1,0,4,0,0,3,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step36973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36974⟩, True.intro⟩, step36975⟩, step36976⟩, True.intro⟩, step36977⟩, step36978⟩, step36979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7586 : Forces 13 101 7 [1,0,4,0,0,3,0,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step16574
  decide +kernel

theorem step2989 : Forces 13 101 6 [1,0,0,4,0,3,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

end Pure13L101
