import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36945 : Forces 13 101 9 [1,0,4,0,6,3,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step36946 : Forces 13 101 9 [1,8,4,0,6,3,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step36947 : Forces 13 101 9 [1,0,4,8,6,3,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step36948 : Forces 13 101 9 [1,0,4,0,6,3,8,0,0,0,5,2] [] Required := by
  refine priced 5001 [(294,p 0x32caa4a0e250610828f1883122082),(368,p 0x32ca64a0e210610828d18830e1882),(147,p 0xca6421010840e1882),(294,p 0x55321080e1882)] ?_
  decide +kernel

theorem step138271 : Forces 13 101 11 [1,0,4,0,6,3,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step308181 : Forces 13 101 13 [1,10,4,0,6,3,0,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308182 : Forces 13 101 13 [1,10,4,12,6,3,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step308183 : Forces 13 101 13 [1,10,4,0,6,3,12,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step380503 : Forces 13 101 14 [1,10,4,0,6,3,0,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380504 : Forces 13 101 14 [1,10,4,13,6,3,0,8,12,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380505 : Forces 13 101 14 [1,10,4,0,6,3,13,8,12,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40a51c78e41862083102),(2857,p 0x5294)] ?_
  decide +kernel

theorem step380506 : Forces 13 101 14 [1,10,4,0,6,3,0,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step308184 : Forces 13 101 13 [1,10,4,0,6,3,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step380503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380504⟩, True.intro⟩, True.intro⟩, step380505⟩, True.intro⟩, True.intro⟩, step380506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380507 : Forces 13 101 14 [1,10,4,0,6,3,0,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380508 : Forces 13 101 14 [1,10,4,13,6,3,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step380509 : Forces 13 101 14 [1,10,4,0,6,3,13,8,0,12,5,2] [] Required := by
  refine priced 2 [(1,p 0x2529122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step447108 : Forces 13 101 17 [1,10,4,0,6,3,0,8,13,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447109 : Forces 13 101 17 [1,10,4,16,6,3,0,8,13,12,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step447110 : Forces 13 101 17 [1,10,4,0,6,3,16,8,13,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439317 : Forces 13 101 16 [1,10,4,0,6,3,0,8,13,12,5,2] [] Required := by
  refine splitGap ?_ step447108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447109⟩, True.intro⟩, True.intro⟩, step447110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420166 : Forces 13 101 15 [1,10,4,0,6,3,0,8,13,12,5,2] [] Required := by
  refine advance 0 3 ?_ step439317
  decide +kernel

theorem step380510 : Forces 13 101 14 [1,10,4,0,6,3,0,8,13,12,5,2] [] Required := by
  refine advance 1 3 ?_ step420166
  decide +kernel

theorem step308185 : Forces 13 101 13 [1,10,4,0,6,3,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step380507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380508⟩, True.intro⟩, True.intro⟩, step380509⟩, True.intro⟩, step380510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215400 : Forces 13 101 12 [1,10,4,0,6,3,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step308181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308182⟩, True.intro⟩, True.intro⟩, step308183⟩, True.intro⟩, step308184⟩, step308185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138272 : Forces 13 101 11 [1,10,4,0,6,3,0,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step215400
  decide +kernel

theorem step138273 : Forces 13 101 11 [1,0,4,10,6,3,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step138274 : Forces 13 101 11 [1,0,4,0,6,3,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0x1964c4a0524e25261292911c831a3082),(357,p 0x1964c4a0524e252612928f1c83162882),(1310,p 0x32a92940b10830e1882),(357,p 0x25290a1082)] ?_
  decide +kernel

theorem step215401 : Forces 13 101 12 [1,0,4,0,6,3,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step380511 : Forces 13 101 14 [1,11,4,0,6,3,0,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380512 : Forces 13 101 14 [1,11,4,13,6,3,0,8,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380513 : Forces 13 101 14 [1,11,4,0,6,3,13,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step380514 : Forces 13 101 14 [1,11,4,0,6,3,0,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step308186 : Forces 13 101 13 [1,11,4,0,6,3,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step380511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380512⟩, True.intro⟩, True.intro⟩, step380513⟩, True.intro⟩, True.intro⟩, step380514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215402 : Forces 13 101 12 [1,11,4,0,6,3,0,8,10,0,5,2] [] Required := by
  refine advance 0 2 ?_ step308186
  decide +kernel

theorem step215403 : Forces 13 101 12 [1,0,4,11,6,3,0,8,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step215404 : Forces 13 101 12 [1,0,4,0,6,3,11,8,10,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x326292314814a38f1883162882),(370,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step215405 : Forces 13 101 12 [1,0,4,0,6,3,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138275 : Forces 13 101 11 [1,0,4,0,6,3,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step215401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215402⟩, True.intro⟩, step215403⟩, True.intro⟩, True.intro⟩, step215404⟩, True.intro⟩, True.intro⟩, step215405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215406 : Forces 13 101 12 [1,0,4,0,6,3,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step215407 : Forces 13 101 12 [1,11,4,0,6,3,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step215408 : Forces 13 101 12 [1,0,4,11,6,3,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step215409 : Forces 13 101 12 [1,0,4,0,6,3,11,8,0,10,5,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step215410 : Forces 13 101 12 [1,0,4,0,6,3,0,8,11,10,5,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step138276 : Forces 13 101 11 [1,0,4,0,6,3,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step215406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215407⟩, True.intro⟩, step215408⟩, True.intro⟩, True.intro⟩, step215409⟩, True.intro⟩, step215410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77962 : Forces 13 101 10 [1,0,4,0,6,3,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step138271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138272⟩, True.intro⟩, step138273⟩, True.intro⟩, True.intro⟩, step138274⟩, True.intro⟩, step138275⟩, step138276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36949 : Forces 13 101 9 [1,0,4,0,6,3,0,8,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step77962
  decide +kernel

theorem step138277 : Forces 13 101 11 [1,0,4,0,6,3,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step308187 : Forces 13 101 13 [1,10,4,0,6,3,0,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308188 : Forces 13 101 13 [1,10,4,12,6,3,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step308189 : Forces 13 101 13 [1,10,4,0,6,3,12,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step380515 : Forces 13 101 14 [1,10,4,0,6,3,0,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380516 : Forces 13 101 14 [1,10,4,13,6,3,0,12,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380517 : Forces 13 101 14 [1,10,4,0,6,3,13,12,8,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40a51c78e41862083102),(2857,p 0x5294)] ?_
  decide +kernel

theorem step380518 : Forces 13 101 14 [1,10,4,0,6,3,0,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step308190 : Forces 13 101 13 [1,10,4,0,6,3,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step380515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380516⟩, True.intro⟩, True.intro⟩, step380517⟩, True.intro⟩, True.intro⟩, step380518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380519 : Forces 13 101 14 [1,10,4,0,6,3,0,0,8,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step380520 : Forces 13 101 14 [1,10,4,13,6,3,0,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step380521 : Forces 13 101 14 [1,10,4,0,6,3,13,0,8,12,5,2] [] Required := by
  refine priced 2 [(1,p 0x2508122106)] ?_
  decide +kernel

theorem step447111 : Forces 13 101 17 [1,10,4,0,6,3,0,13,8,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447112 : Forces 13 101 17 [1,10,4,16,6,3,0,13,8,12,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step447113 : Forces 13 101 17 [1,10,4,0,6,3,16,13,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step439318 : Forces 13 101 16 [1,10,4,0,6,3,0,13,8,12,5,2] [] Required := by
  refine splitGap ?_ step447111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447112⟩, True.intro⟩, True.intro⟩, step447113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420167 : Forces 13 101 15 [1,10,4,0,6,3,0,13,8,12,5,2] [] Required := by
  refine advance 0 3 ?_ step439318
  decide +kernel

theorem step380522 : Forces 13 101 14 [1,10,4,0,6,3,0,13,8,12,5,2] [] Required := by
  refine advance 1 3 ?_ step420167
  decide +kernel

theorem step308191 : Forces 13 101 13 [1,10,4,0,6,3,0,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step380519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380520⟩, True.intro⟩, True.intro⟩, step380521⟩, step380522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215411 : Forces 13 101 12 [1,10,4,0,6,3,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step308187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308188⟩, True.intro⟩, True.intro⟩, step308189⟩, step308190⟩, True.intro⟩, step308191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138278 : Forces 13 101 11 [1,10,4,0,6,3,0,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step215411
  decide +kernel

theorem step138279 : Forces 13 101 11 [1,0,4,10,6,3,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step215412 : Forces 13 101 12 [1,0,4,0,6,3,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step215413 : Forces 13 101 12 [1,11,4,0,6,3,10,0,8,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0xc98a499250712830941478e41862083102),(527,p 0x19314926420e21061a2906),(2105,p 0xa5284210)] ?_
  decide +kernel

theorem step215414 : Forces 13 101 12 [1,0,4,11,6,3,10,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step215415 : Forces 13 101 12 [1,0,4,0,6,3,10,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step215416 : Forces 13 101 12 [1,0,4,0,6,3,10,0,8,11,5,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step138280 : Forces 13 101 11 [1,0,4,0,6,3,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step215412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215413⟩, True.intro⟩, step215414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215415⟩, True.intro⟩, step215416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215417 : Forces 13 101 12 [1,0,4,0,6,3,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step380523 : Forces 13 101 14 [1,11,4,0,6,3,0,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380524 : Forces 13 101 14 [1,11,4,13,6,3,0,10,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step380525 : Forces 13 101 14 [1,11,4,0,6,3,13,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step380526 : Forces 13 101 14 [1,11,4,0,6,3,0,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step308192 : Forces 13 101 13 [1,11,4,0,6,3,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step380523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380524⟩, True.intro⟩, True.intro⟩, step380525⟩, True.intro⟩, True.intro⟩, step380526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215418 : Forces 13 101 12 [1,11,4,0,6,3,0,10,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step308192
  decide +kernel

theorem step215419 : Forces 13 101 12 [1,0,4,11,6,3,0,10,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step215420 : Forces 13 101 12 [1,0,4,0,6,3,11,10,8,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x326292314814a38f1883162882),(370,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step215421 : Forces 13 101 12 [1,0,4,0,6,3,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138281 : Forces 13 101 11 [1,0,4,0,6,3,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step215417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215418⟩, True.intro⟩, step215419⟩, True.intro⟩, True.intro⟩, step215420⟩, True.intro⟩, True.intro⟩, step215421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138282 : Forces 13 101 11 [1,0,4,0,6,3,0,0,8,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step77963 : Forces 13 101 10 [1,0,4,0,6,3,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step138277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138278⟩, True.intro⟩, step138279⟩, True.intro⟩, True.intro⟩, step138280⟩, step138281⟩, True.intro⟩, step138282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36950 : Forces 13 101 9 [1,0,4,0,6,3,0,0,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step77963
  decide +kernel

theorem step36951 : Forces 13 101 9 [1,0,4,0,6,3,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(385,p 0x1955120e610728d1883122082),(384,p 0x1955120e610728d18830e1882),(769,p 0x1955120e60e728d14830e1882),(770,p 0x2689e39cc10840e1882),(769,p 0x4210)] ?_
  decide +kernel

theorem step16570 : Forces 13 101 8 [1,0,4,0,6,3,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36946⟩, True.intro⟩, step36947⟩, True.intro⟩, True.intro⟩, step36948⟩, step36949⟩, step36950⟩, step36951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7582 : Forces 13 101 7 [1,0,4,0,6,3,0,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16570
  decide +kernel

theorem step36952 : Forces 13 101 9 [1,0,4,0,0,3,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step36953 : Forces 13 101 9 [1,8,4,0,0,3,6,0,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step36954 : Forces 13 101 9 [1,0,4,8,0,3,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1000,p 0x32caa4a0e25061e394818a3122082),(667,p 0x19553210710830d14a4122082),(333,p 0xa5284210)] ?_
  decide +kernel

theorem step36955 : Forces 13 101 9 [1,0,4,0,8,3,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(577,p 0x32caa4a0e250610828f1c83122082),(1154,p 0x19553210710830b10830e1882),(288,p 0xcaa890838910830e1882),(193,p 0xaa6421010840e1882),(1153,p 0x4a52)] ?_
  decide +kernel

theorem step36956 : Forces 13 101 9 [1,0,4,0,0,3,6,8,0,0,5,2] [] Required := by
  refine priced 10006 [(38,p 0x32c98940c49c624c55320831e3882),(316,p 0x32c98940c49c624c4d120831a3082),(517,p 0x32a92940949c4a4c3cb1083122082),(126,p 0x32a92940949c4a4c3c910830e1882),(695,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step138283 : Forces 13 101 11 [1,0,4,0,0,3,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step308193 : Forces 13 101 13 [1,10,4,0,0,3,6,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308194 : Forces 13 101 13 [1,10,4,12,0,3,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c62903146),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step308195 : Forces 13 101 13 [1,10,4,0,12,3,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step380527 : Forces 13 101 14 [1,10,4,0,0,3,6,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step380528 : Forces 13 101 14 [1,10,4,13,0,3,6,12,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1931491e3148),(1,p 0x1929491e3148)] ?_
  decide +kernel

theorem step380529 : Forces 13 101 14 [1,10,4,0,13,3,6,12,8,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x314a122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step380530 : Forces 13 101 14 [1,10,4,0,0,3,6,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step308196 : Forces 13 101 13 [1,10,4,0,0,3,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step380527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380528⟩, step380529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308197 : Forces 13 101 13 [1,10,4,0,0,3,6,0,8,12,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x264a0e25061e68a41842082102),(741,p 0x99083884187922106),(370,p 0x84207922106)] ?_
  decide +kernel

theorem step215422 : Forces 13 101 12 [1,10,4,0,0,3,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step308193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308194⟩, step308195⟩, True.intro⟩, True.intro⟩, step308196⟩, True.intro⟩, step308197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138284 : Forces 13 101 11 [1,10,4,0,0,3,6,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step215422
  decide +kernel

theorem step138285 : Forces 13 101 11 [1,0,4,10,0,3,6,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1931492a4a0e25062239481ca3122082),(2,p 0x1931492a4a0e25061e314814a3122082),(1,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step215423 : Forces 13 101 12 [1,0,4,0,10,3,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step420168 : Forces 13 101 15 [1,11,4,0,10,3,6,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420169 : Forces 13 101 15 [1,11,4,14,10,3,6,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420170 : Forces 13 101 15 [1,11,4,0,10,3,6,14,8,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x64c52478c41842082102),(1250,p 0x192949122106)] ?_
  decide +kernel

theorem step420171 : Forces 13 101 15 [1,11,4,0,10,3,6,0,8,14,5,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step380531 : Forces 13 101 14 [1,11,4,0,10,3,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step420168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420170⟩, True.intro⟩, step420171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308198 : Forces 13 101 13 [1,11,4,0,10,3,6,0,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step380531
  decide +kernel

theorem step215424 : Forces 13 101 12 [1,11,4,0,10,3,6,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step308198
  decide +kernel

theorem step215425 : Forces 13 101 12 [1,0,4,11,10,3,6,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step215426 : Forces 13 101 12 [1,0,4,0,10,3,6,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step215427 : Forces 13 101 12 [1,0,4,0,10,3,6,0,8,11,5,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step138286 : Forces 13 101 11 [1,0,4,0,10,3,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step215423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215424⟩, True.intro⟩, step215425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215426⟩, True.intro⟩, step215427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138287 : Forces 13 101 11 [1,0,4,0,0,3,6,10,8,0,5,2] [] Required := by
  refine priced 10007 [(233,p 0x19314918a40c51c628c55320831e3882),(814,p 0x3262923cd1083122082),(348,p 0x3252923c910830e1882)] ?_
  decide +kernel

theorem step138288 : Forces 13 101 11 [1,0,4,0,0,3,6,0,8,10,5,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step77964 : Forces 13 101 10 [1,0,4,0,0,3,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step138283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138284⟩, True.intro⟩, step138285⟩, step138286⟩, True.intro⟩, True.intro⟩, step138287⟩, True.intro⟩, step138288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36957 : Forces 13 101 9 [1,0,4,0,0,3,6,0,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step77964
  decide +kernel

theorem step36958 : Forces 13 101 9 [1,0,4,0,0,3,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(91,p 0x1964a41c4a0c44f1c83122082),(91,p 0x1954941c4a0c44f1883122082),(636,p 0x1954941c4a0c3cf1883122082),(637,p 0x1744841c420c3c910830e1882),(636,p 0x1544841c420c34910830e1882)] ?_
  decide +kernel

theorem step16571 : Forces 13 101 8 [1,0,4,0,0,3,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36953⟩, True.intro⟩, step36954⟩, step36955⟩, True.intro⟩, True.intro⟩, step36956⟩, step36957⟩, step36958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7583 : Forces 13 101 7 [1,0,4,0,0,3,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16571
  decide +kernel

end Pure13L101
