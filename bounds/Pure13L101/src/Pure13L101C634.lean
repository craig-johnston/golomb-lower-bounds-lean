import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30357 : Forces 13 101 9 [1,0,4,0,0,6,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step118501 : Forces 13 101 11 [1,8,4,0,0,6,0,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step118502 : Forces 13 101 11 [1,8,4,10,0,6,0,7,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a099273111ca40c51862883142),(1905,p 0xca64a50447398314a)] ?_
  decide +kernel

theorem step188719 : Forces 13 101 12 [1,8,4,0,10,6,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188720 : Forces 13 101 12 [1,8,4,11,10,6,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step188721 : Forces 13 101 12 [1,8,4,0,10,6,11,7,0,0,2,3] [] Required := by
  refine priced 4 [(1,p 0x6532528122106),(1,p 0x5532528122106)] ?_
  decide +kernel

theorem step410249 : Forces 13 101 15 [1,8,4,0,10,6,0,7,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410250 : Forces 13 101 15 [1,8,4,14,10,6,0,7,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step434902 : Forces 13 101 16 [1,8,4,0,10,6,14,7,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434903 : Forces 13 101 16 [1,8,4,15,10,6,14,7,11,0,2,3] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step434904 : Forces 13 101 16 [1,8,4,0,10,6,14,7,11,15,2,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step410251 : Forces 13 101 15 [1,8,4,0,10,6,14,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step434902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410252 : Forces 13 101 15 [1,8,4,0,10,6,0,7,11,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361579 : Forces 13 101 14 [1,8,4,0,10,6,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step410249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410250⟩, True.intro⟩, True.intro⟩, step410251⟩, True.intro⟩, True.intro⟩, step410252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276289 : Forces 13 101 13 [1,8,4,0,10,6,0,7,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361579
  decide +kernel

theorem step188722 : Forces 13 101 12 [1,8,4,0,10,6,0,7,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276289
  decide +kernel

theorem step188723 : Forces 13 101 12 [1,8,4,0,10,6,0,7,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step118503 : Forces 13 101 11 [1,8,4,0,10,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step188719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188720⟩, True.intro⟩, True.intro⟩, step188721⟩, True.intro⟩, step188722⟩, step188723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118504 : Forces 13 101 11 [1,8,4,0,0,6,10,7,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a46922106)] ?_
  decide +kernel

theorem step188724 : Forces 13 101 12 [1,8,4,0,0,6,0,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step410253 : Forces 13 101 15 [1,8,4,11,0,6,0,7,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step445486 : Forces 13 101 17 [1,8,4,11,14,6,0,7,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445487 : Forces 13 101 17 [1,8,4,11,14,6,16,7,10,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step445488 : Forces 13 101 17 [1,8,4,11,14,6,0,7,10,16,2,3] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step434905 : Forces 13 101 16 [1,8,4,11,14,6,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step445486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445487⟩, True.intro⟩, True.intro⟩, step445488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410254 : Forces 13 101 15 [1,8,4,11,14,6,0,7,10,0,2,3] [] Required := by
  refine advance 2 4 ?_ step434905
  decide +kernel

theorem step410255 : Forces 13 101 15 [1,8,4,11,0,6,14,7,10,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0xc528314a),(3334,p 0x294a)] ?_
  decide +kernel

theorem step410256 : Forces 13 101 15 [1,8,4,11,0,6,0,7,10,14,2,3] [] Required := by
  refine collision 0 4 8 10 24 ?_
  decide +kernel

theorem step361580 : Forces 13 101 14 [1,8,4,11,0,6,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step410253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410254⟩, True.intro⟩, step410255⟩, True.intro⟩, True.intro⟩, step410256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276290 : Forces 13 101 13 [1,8,4,11,0,6,0,7,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361580
  decide +kernel

theorem step188725 : Forces 13 101 12 [1,8,4,11,0,6,0,7,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276290
  decide +kernel

theorem step188726 : Forces 13 101 12 [1,8,4,0,11,6,0,7,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step188727 : Forces 13 101 12 [1,8,4,0,0,6,11,7,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step188728 : Forces 13 101 12 [1,8,4,0,0,6,0,7,10,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118505 : Forces 13 101 11 [1,8,4,0,0,6,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step188724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188725⟩, step188726⟩, True.intro⟩, step188727⟩, True.intro⟩, True.intro⟩, step188728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118506 : Forces 13 101 11 [1,8,4,0,0,6,0,7,0,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64270 : Forces 13 101 10 [1,8,4,0,0,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step118501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118502⟩, step118503⟩, True.intro⟩, step118504⟩, True.intro⟩, step118505⟩, step118506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30358 : Forces 13 101 9 [1,8,4,0,0,6,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64270
  decide +kernel

theorem step64271 : Forces 13 101 10 [1,0,4,8,0,6,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64272 : Forces 13 101 10 [1,9,4,8,0,6,0,7,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1964c4a0992730f18a40c51852882942),(666,p 0x32992941320e61a2948),(667,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step64273 : Forces 13 101 10 [1,0,4,8,9,6,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step118507 : Forces 13 101 11 [1,0,4,8,0,6,9,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118508 : Forces 13 101 11 [1,10,4,8,0,6,9,7,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step118509 : Forces 13 101 11 [1,0,4,8,10,6,9,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118510 : Forces 13 101 11 [1,0,4,8,0,6,9,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118511 : Forces 13 101 11 [1,0,4,8,0,6,9,7,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64274 : Forces 13 101 10 [1,0,4,8,0,6,9,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step118507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118508⟩, True.intro⟩, True.intro⟩, step118509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118510⟩, step118511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64275 : Forces 13 101 10 [1,0,4,8,0,6,0,7,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x19314914a41324e61e314818a3122082),(834,p 0xc96a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step64276 : Forces 13 101 10 [1,0,4,8,0,6,0,7,0,9,2,3] [] Required := by
  refine priced 10001 [(1154,p 0xc96941320e61e314818a3122082),(577,p 0x94a4890730d14a40e1882),(192,p 0x25292239cc14a50e1882)] ?_
  decide +kernel

theorem step30359 : Forces 13 101 9 [1,0,4,8,0,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64272⟩, True.intro⟩, True.intro⟩, step64273⟩, True.intro⟩, step64274⟩, True.intro⟩, step64275⟩, step64276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64277 : Forces 13 101 10 [1,0,4,0,8,6,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step64278 : Forces 13 101 10 [1,9,4,0,8,6,0,7,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step64279 : Forces 13 101 10 [1,0,4,9,8,6,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step118512 : Forces 13 101 11 [1,0,4,0,8,6,9,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118513 : Forces 13 101 11 [1,10,4,0,8,6,9,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118514 : Forces 13 101 11 [1,0,4,10,8,6,9,7,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step188729 : Forces 13 101 12 [1,0,4,0,8,6,9,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188730 : Forces 13 101 12 [1,11,4,0,8,6,9,7,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step188731 : Forces 13 101 12 [1,0,4,11,8,6,9,7,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step188732 : Forces 13 101 12 [1,0,4,0,8,6,9,7,10,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step118515 : Forces 13 101 11 [1,0,4,0,8,6,9,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step188729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188730⟩, True.intro⟩, step188731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118516 : Forces 13 101 11 [1,0,4,0,8,6,9,7,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64280 : Forces 13 101 10 [1,0,4,0,8,6,9,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step118512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118513⟩, True.intro⟩, step118514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118515⟩, step118516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118517 : Forces 13 101 11 [1,0,4,0,8,6,0,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118518 : Forces 13 101 11 [1,10,4,0,8,6,0,7,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step118519 : Forces 13 101 11 [1,0,4,10,8,6,0,7,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step118520 : Forces 13 101 11 [1,0,4,0,8,6,10,7,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118521 : Forces 13 101 11 [1,0,4,0,8,6,0,7,9,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64281 : Forces 13 101 10 [1,0,4,0,8,6,0,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step118517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118518⟩, True.intro⟩, step118519⟩, True.intro⟩, True.intro⟩, step118520⟩, True.intro⟩, True.intro⟩, step118521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64282 : Forces 13 101 10 [1,0,4,0,8,6,0,7,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step30360 : Forces 13 101 9 [1,0,4,0,8,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64278⟩, True.intro⟩, step64279⟩, True.intro⟩, True.intro⟩, step64280⟩, True.intro⟩, step64281⟩, step64282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64283 : Forces 13 101 10 [1,0,4,0,0,6,8,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step64284 : Forces 13 101 10 [1,9,4,0,0,6,8,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step118522 : Forces 13 101 11 [1,0,4,9,0,6,8,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118523 : Forces 13 101 11 [1,10,4,9,0,6,8,7,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118524 : Forces 13 101 11 [1,0,4,9,10,6,8,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step118525 : Forces 13 101 11 [1,0,4,9,0,6,8,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step118526 : Forces 13 101 11 [1,0,4,9,0,6,8,7,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64285 : Forces 13 101 10 [1,0,4,9,0,6,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step118522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118523⟩, True.intro⟩, True.intro⟩, step118524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118525⟩, step118526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64286 : Forces 13 101 10 [1,0,4,0,9,6,8,7,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step118527 : Forces 13 101 11 [1,0,4,0,0,6,8,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118528 : Forces 13 101 11 [1,10,4,0,0,6,8,7,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118529 : Forces 13 101 11 [1,0,4,10,0,6,8,7,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step118530 : Forces 13 101 11 [1,0,4,0,10,6,8,7,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step118531 : Forces 13 101 11 [1,0,4,0,0,6,8,7,9,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64287 : Forces 13 101 10 [1,0,4,0,0,6,8,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step118527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118528⟩, True.intro⟩, step118529⟩, step118530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64288 : Forces 13 101 10 [1,0,4,0,0,6,8,7,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30361 : Forces 13 101 9 [1,0,4,0,0,6,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64284⟩, True.intro⟩, step64285⟩, step64286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64287⟩, step64288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64289 : Forces 13 101 10 [1,0,4,0,0,6,0,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step188733 : Forces 13 101 12 [1,9,4,0,0,6,0,7,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step188734 : Forces 13 101 12 [1,9,4,11,0,6,0,7,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step276291 : Forces 13 101 13 [1,9,4,0,11,6,0,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276292 : Forces 13 101 13 [1,9,4,12,11,6,0,7,8,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step445489 : Forces 13 101 17 [1,9,4,0,11,6,12,7,8,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445490 : Forces 13 101 17 [1,9,4,16,11,6,12,7,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step445491 : Forces 13 101 17 [1,9,4,0,11,6,12,7,8,16,2,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step434906 : Forces 13 101 16 [1,9,4,0,11,6,12,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step445489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410257 : Forces 13 101 15 [1,9,4,0,11,6,12,7,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step434906
  decide +kernel

theorem step361581 : Forces 13 101 14 [1,9,4,0,11,6,12,7,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410257
  decide +kernel

theorem step276293 : Forces 13 101 13 [1,9,4,0,11,6,12,7,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361581
  decide +kernel

theorem step276294 : Forces 13 101 13 [1,9,4,0,11,6,0,7,8,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188735 : Forces 13 101 12 [1,9,4,0,11,6,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step276291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276292⟩, True.intro⟩, True.intro⟩, step276293⟩, True.intro⟩, True.intro⟩, step276294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276295 : Forces 13 101 13 [1,9,4,0,0,6,11,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step276296 : Forces 13 101 13 [1,9,4,12,0,6,11,7,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step276297 : Forces 13 101 13 [1,9,4,0,12,6,11,7,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step276298 : Forces 13 101 13 [1,9,4,0,0,6,11,7,8,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step188736 : Forces 13 101 12 [1,9,4,0,0,6,11,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step276295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276296⟩, step276297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188737 : Forces 13 101 12 [1,9,4,0,0,6,0,7,8,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118532 : Forces 13 101 11 [1,9,4,0,0,6,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step188733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188734⟩, step188735⟩, True.intro⟩, step188736⟩, True.intro⟩, True.intro⟩, step188737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64290 : Forces 13 101 10 [1,9,4,0,0,6,0,7,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118532
  decide +kernel

theorem step64291 : Forces 13 101 10 [1,0,4,9,0,6,0,7,8,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x19314916a41324e61e314818a3122082),(909,p 0x19314914a41324e61e314818a3122082),(454,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step64292 : Forces 13 101 10 [1,0,4,0,9,6,0,7,8,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step64293 : Forces 13 101 10 [1,0,4,0,0,6,9,7,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64294 : Forces 13 101 10 [1,0,4,0,0,6,0,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step30362 : Forces 13 101 9 [1,0,4,0,0,6,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step64289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64290⟩, True.intro⟩, step64291⟩, step64292⟩, True.intro⟩, step64293⟩, True.intro⟩, True.intro⟩, step64294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30363 : Forces 13 101 9 [1,0,4,0,0,6,0,7,0,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step13962 : Forces 13 101 8 [1,0,4,0,0,6,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30358⟩, True.intro⟩, step30359⟩, step30360⟩, True.intro⟩, step30361⟩, True.intro⟩, step30362⟩, step30363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30364 : Forces 13 101 9 [1,0,4,0,0,6,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step118533 : Forces 13 101 11 [1,8,4,0,0,6,0,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step118534 : Forces 13 101 11 [1,8,4,10,0,6,0,0,7,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924d11ce61a2948),(5000,p 0x44739c294a)] ?_
  decide +kernel

theorem step188738 : Forces 13 101 12 [1,8,4,0,10,6,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188739 : Forces 13 101 12 [1,8,4,11,10,6,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step410258 : Forces 13 101 15 [1,8,4,0,10,6,11,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410259 : Forces 13 101 15 [1,8,4,14,10,6,11,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step434907 : Forces 13 101 16 [1,8,4,0,10,6,11,14,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434908 : Forces 13 101 16 [1,8,4,15,10,6,11,14,7,0,2,3] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step434909 : Forces 13 101 16 [1,8,4,0,10,6,11,14,7,15,2,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step410260 : Forces 13 101 15 [1,8,4,0,10,6,11,14,7,0,2,3] [] Required := by
  refine splitGap ?_ step434907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410261 : Forces 13 101 15 [1,8,4,0,10,6,11,0,7,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361582 : Forces 13 101 14 [1,8,4,0,10,6,11,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step410258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410260⟩, True.intro⟩, step410261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276299 : Forces 13 101 13 [1,8,4,0,10,6,11,0,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361582
  decide +kernel

theorem step188740 : Forces 13 101 12 [1,8,4,0,10,6,11,0,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276299
  decide +kernel

theorem step410262 : Forces 13 101 15 [1,8,4,0,10,6,0,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410263 : Forces 13 101 15 [1,8,4,14,10,6,0,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step434910 : Forces 13 101 16 [1,8,4,0,10,6,14,11,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434911 : Forces 13 101 16 [1,8,4,15,10,6,14,11,7,0,2,3] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step434912 : Forces 13 101 16 [1,8,4,0,10,6,14,11,7,15,2,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step410264 : Forces 13 101 15 [1,8,4,0,10,6,14,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step434910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410265 : Forces 13 101 15 [1,8,4,0,10,6,0,11,7,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361583 : Forces 13 101 14 [1,8,4,0,10,6,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step410262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410263⟩, True.intro⟩, True.intro⟩, step410264⟩, True.intro⟩, True.intro⟩, step410265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276300 : Forces 13 101 13 [1,8,4,0,10,6,0,11,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361583
  decide +kernel

theorem step188741 : Forces 13 101 12 [1,8,4,0,10,6,0,11,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276300
  decide +kernel

theorem step188742 : Forces 13 101 12 [1,8,4,0,10,6,0,0,7,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step118535 : Forces 13 101 11 [1,8,4,0,10,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188739⟩, True.intro⟩, True.intro⟩, step188740⟩, step188741⟩, True.intro⟩, step188742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188743 : Forces 13 101 12 [1,8,4,0,0,6,10,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188744 : Forces 13 101 12 [1,8,4,11,0,6,10,0,7,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step410266 : Forces 13 101 15 [1,8,4,0,11,6,10,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410267 : Forces 13 101 15 [1,8,4,14,11,6,10,0,7,0,2,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step434913 : Forces 13 101 16 [1,8,4,0,11,6,10,14,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434914 : Forces 13 101 16 [1,8,4,15,11,6,10,14,7,0,2,3] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step434915 : Forces 13 101 16 [1,8,4,0,11,6,10,14,7,15,2,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step410268 : Forces 13 101 15 [1,8,4,0,11,6,10,14,7,0,2,3] [] Required := by
  refine splitGap ?_ step434913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410269 : Forces 13 101 15 [1,8,4,0,11,6,10,0,7,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step361584 : Forces 13 101 14 [1,8,4,0,11,6,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step410266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410268⟩, True.intro⟩, step410269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276301 : Forces 13 101 13 [1,8,4,0,11,6,10,0,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361584
  decide +kernel

theorem step188745 : Forces 13 101 12 [1,8,4,0,11,6,10,0,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276301
  decide +kernel

theorem step410270 : Forces 13 101 15 [1,8,4,0,0,6,10,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step410271 : Forces 13 101 15 [1,8,4,14,0,6,10,11,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step434916 : Forces 13 101 16 [1,8,4,0,14,6,10,11,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434917 : Forces 13 101 16 [1,8,4,15,14,6,10,11,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step434918 : Forces 13 101 16 [1,8,4,0,14,6,10,11,7,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step410272 : Forces 13 101 15 [1,8,4,0,14,6,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step434916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410273 : Forces 13 101 15 [1,8,4,0,0,6,10,11,7,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step361585 : Forces 13 101 14 [1,8,4,0,0,6,10,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step410270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410271⟩, step410272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276302 : Forces 13 101 13 [1,8,4,0,0,6,10,11,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361585
  decide +kernel

theorem step188746 : Forces 13 101 12 [1,8,4,0,0,6,10,11,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276302
  decide +kernel

theorem step188747 : Forces 13 101 12 [1,8,4,0,0,6,10,0,7,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118536 : Forces 13 101 11 [1,8,4,0,0,6,10,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step188743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188744⟩, step188745⟩, True.intro⟩, True.intro⟩, step188746⟩, True.intro⟩, step188747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188748 : Forces 13 101 12 [1,8,4,0,0,6,0,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step410274 : Forces 13 101 15 [1,8,4,11,0,6,0,10,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step410275 : Forces 13 101 15 [1,8,4,11,14,6,0,10,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step410276 : Forces 13 101 15 [1,8,4,11,0,6,14,10,7,0,2,3] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step410277 : Forces 13 101 15 [1,8,4,11,0,6,0,10,7,14,2,3] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step361586 : Forces 13 101 14 [1,8,4,11,0,6,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step410274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410275⟩, True.intro⟩, step410276⟩, True.intro⟩, True.intro⟩, step410277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276303 : Forces 13 101 13 [1,8,4,11,0,6,0,10,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361586
  decide +kernel

theorem step188749 : Forces 13 101 12 [1,8,4,11,0,6,0,10,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276303
  decide +kernel

theorem step188750 : Forces 13 101 12 [1,8,4,0,11,6,0,10,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step188751 : Forces 13 101 12 [1,8,4,0,0,6,11,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step188752 : Forces 13 101 12 [1,8,4,0,0,6,0,10,7,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118537 : Forces 13 101 11 [1,8,4,0,0,6,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step188748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188749⟩, step188750⟩, True.intro⟩, step188751⟩, True.intro⟩, True.intro⟩, step188752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118538 : Forces 13 101 11 [1,8,4,0,0,6,0,0,7,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64295 : Forces 13 101 10 [1,8,4,0,0,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118534⟩, step118535⟩, True.intro⟩, step118536⟩, step118537⟩, True.intro⟩, step118538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30365 : Forces 13 101 9 [1,8,4,0,0,6,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64295
  decide +kernel

theorem step30366 : Forces 13 101 9 [1,0,4,8,0,6,0,0,7,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step64296 : Forces 13 101 10 [1,0,4,0,8,6,0,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step64297 : Forces 13 101 10 [1,9,4,0,8,6,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step64298 : Forces 13 101 10 [1,0,4,9,8,6,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step118539 : Forces 13 101 11 [1,0,4,0,8,6,9,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118540 : Forces 13 101 11 [1,10,4,0,8,6,9,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118541 : Forces 13 101 11 [1,0,4,10,8,6,9,0,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step188753 : Forces 13 101 12 [1,0,4,0,8,6,9,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188754 : Forces 13 101 12 [1,11,4,0,8,6,9,10,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step188755 : Forces 13 101 12 [1,0,4,11,8,6,9,10,7,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step188756 : Forces 13 101 12 [1,0,4,0,8,6,9,10,7,11,2,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step118542 : Forces 13 101 11 [1,0,4,0,8,6,9,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step188753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188754⟩, True.intro⟩, step188755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118543 : Forces 13 101 11 [1,0,4,0,8,6,9,0,7,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64299 : Forces 13 101 10 [1,0,4,0,8,6,9,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118540⟩, True.intro⟩, step118541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118542⟩, True.intro⟩, step118543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118544 : Forces 13 101 11 [1,0,4,0,8,6,0,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118545 : Forces 13 101 11 [1,10,4,0,8,6,0,9,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step118546 : Forces 13 101 11 [1,0,4,10,8,6,0,9,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step118547 : Forces 13 101 11 [1,0,4,0,8,6,10,9,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118548 : Forces 13 101 11 [1,0,4,0,8,6,0,9,7,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64300 : Forces 13 101 10 [1,0,4,0,8,6,0,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step118544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118545⟩, True.intro⟩, step118546⟩, True.intro⟩, True.intro⟩, step118547⟩, True.intro⟩, True.intro⟩, step118548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64301 : Forces 13 101 10 [1,0,4,0,8,6,0,0,7,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step30367 : Forces 13 101 9 [1,0,4,0,8,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step64296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64297⟩, True.intro⟩, step64298⟩, True.intro⟩, True.intro⟩, step64299⟩, step64300⟩, True.intro⟩, step64301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64302 : Forces 13 101 10 [1,0,4,0,0,6,8,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step64303 : Forces 13 101 10 [1,9,4,0,0,6,8,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step64304 : Forces 13 101 10 [1,0,4,9,0,6,8,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step118549 : Forces 13 101 11 [1,0,4,0,9,6,8,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118550 : Forces 13 101 11 [1,10,4,0,9,6,8,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118551 : Forces 13 101 11 [1,0,4,10,9,6,8,0,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step188757 : Forces 13 101 12 [1,0,4,0,9,6,8,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188758 : Forces 13 101 12 [1,11,4,0,9,6,8,10,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step188759 : Forces 13 101 12 [1,0,4,11,9,6,8,10,7,0,2,3] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step188760 : Forces 13 101 12 [1,0,4,0,9,6,8,10,7,11,2,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step118552 : Forces 13 101 11 [1,0,4,0,9,6,8,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step188757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188758⟩, True.intro⟩, step188759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118553 : Forces 13 101 11 [1,0,4,0,9,6,8,0,7,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64305 : Forces 13 101 10 [1,0,4,0,9,6,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step118549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118550⟩, True.intro⟩, step118551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118552⟩, True.intro⟩, step118553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118554 : Forces 13 101 11 [1,0,4,0,0,6,8,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118555 : Forces 13 101 11 [1,10,4,0,0,6,8,9,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118556 : Forces 13 101 11 [1,0,4,10,0,6,8,9,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step118557 : Forces 13 101 11 [1,0,4,0,10,6,8,9,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step118558 : Forces 13 101 11 [1,0,4,0,0,6,8,9,7,10,2,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step64306 : Forces 13 101 10 [1,0,4,0,0,6,8,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step118554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118555⟩, True.intro⟩, step118556⟩, step118557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64307 : Forces 13 101 10 [1,0,4,0,0,6,8,0,7,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30368 : Forces 13 101 9 [1,0,4,0,0,6,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step64302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64303⟩, True.intro⟩, step64304⟩, step64305⟩, True.intro⟩, True.intro⟩, step64306⟩, True.intro⟩, step64307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64308 : Forces 13 101 10 [1,0,4,0,0,6,0,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step188761 : Forces 13 101 12 [1,9,4,0,0,6,0,8,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step188762 : Forces 13 101 12 [1,9,4,11,0,6,0,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step276304 : Forces 13 101 13 [1,9,4,0,11,6,0,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276305 : Forces 13 101 13 [1,9,4,12,11,6,0,8,7,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step445492 : Forces 13 101 17 [1,9,4,0,11,6,12,8,7,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445493 : Forces 13 101 17 [1,9,4,16,11,6,12,8,7,0,2,3] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step445494 : Forces 13 101 17 [1,9,4,0,11,6,12,8,7,16,2,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step434919 : Forces 13 101 16 [1,9,4,0,11,6,12,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step445492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410278 : Forces 13 101 15 [1,9,4,0,11,6,12,8,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step434919
  decide +kernel

theorem step361587 : Forces 13 101 14 [1,9,4,0,11,6,12,8,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410278
  decide +kernel

theorem step276306 : Forces 13 101 13 [1,9,4,0,11,6,12,8,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361587
  decide +kernel

theorem step276307 : Forces 13 101 13 [1,9,4,0,11,6,0,8,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188763 : Forces 13 101 12 [1,9,4,0,11,6,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step276304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276305⟩, True.intro⟩, True.intro⟩, step276306⟩, True.intro⟩, True.intro⟩, step276307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276308 : Forces 13 101 13 [1,9,4,0,0,6,11,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step276309 : Forces 13 101 13 [1,9,4,12,0,6,11,8,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step445495 : Forces 13 101 17 [1,9,4,0,12,6,11,8,7,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445496 : Forces 13 101 17 [1,9,4,16,12,6,11,8,7,0,2,3] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step445497 : Forces 13 101 17 [1,9,4,0,12,6,11,8,7,16,2,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step434920 : Forces 13 101 16 [1,9,4,0,12,6,11,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step445495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410279 : Forces 13 101 15 [1,9,4,0,12,6,11,8,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step434920
  decide +kernel

theorem step361588 : Forces 13 101 14 [1,9,4,0,12,6,11,8,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410279
  decide +kernel

theorem step276310 : Forces 13 101 13 [1,9,4,0,12,6,11,8,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361588
  decide +kernel

theorem step276311 : Forces 13 101 13 [1,9,4,0,0,6,11,8,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step188764 : Forces 13 101 12 [1,9,4,0,0,6,11,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step276308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276309⟩, step276310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188765 : Forces 13 101 12 [1,9,4,0,0,6,0,8,7,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118559 : Forces 13 101 11 [1,9,4,0,0,6,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step188761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188762⟩, step188763⟩, True.intro⟩, step188764⟩, True.intro⟩, True.intro⟩, step188765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64309 : Forces 13 101 10 [1,9,4,0,0,6,0,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118559
  decide +kernel

theorem step64310 : Forces 13 101 10 [1,0,4,9,0,6,0,8,7,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x19314916a41324e61e314818a3122082),(909,p 0x19314914a41324e61e314818a3122082),(454,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step64311 : Forces 13 101 10 [1,0,4,0,9,6,0,8,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step64312 : Forces 13 101 10 [1,0,4,0,0,6,9,8,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64313 : Forces 13 101 10 [1,0,4,0,0,6,0,8,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step30369 : Forces 13 101 9 [1,0,4,0,0,6,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step64308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64309⟩, True.intro⟩, step64310⟩, step64311⟩, True.intro⟩, step64312⟩, True.intro⟩, True.intro⟩, step64313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30370 : Forces 13 101 9 [1,0,4,0,0,6,0,0,7,8,2,3] [] Required := by
  refine priced 10003 [(556,p 0xca649cc44d1883162882),(555,p 0x9a641cc3cb1483122082),(556,p 0x9a239cc3c910830e1882)] ?_
  decide +kernel

theorem step13963 : Forces 13 101 8 [1,0,4,0,0,6,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30365⟩, True.intro⟩, step30366⟩, step30367⟩, True.intro⟩, step30368⟩, step30369⟩, True.intro⟩, step30370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30371 : Forces 13 101 9 [1,0,4,0,0,6,0,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step30372 : Forces 13 101 9 [1,8,4,0,0,6,0,0,0,7,2,3] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step30373 : Forces 13 101 9 [1,0,4,8,0,6,0,0,0,7,2,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step30374 : Forces 13 101 9 [1,0,4,0,8,6,0,0,0,7,2,3] [] Required := by
  refine priced 10001 [(102,p 0x1965320e60e728d1883162882),(1735,p 0x194d120e60e728d14830e1882),(306,p 0x9a239ce10840e1882),(102,p 0x4d11ce70e1882),(306,p 0x111ce70a1082),(1531,p 0x4210)] ?_
  decide +kernel

theorem step118560 : Forces 13 101 11 [1,0,4,0,0,6,8,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step118561 : Forces 13 101 11 [1,10,4,0,0,6,8,0,0,7,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step118562 : Forces 13 101 11 [1,0,4,10,0,6,8,0,0,7,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step118563 : Forces 13 101 11 [1,0,4,0,10,6,8,0,0,7,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x653210710830d14830e1882),(208,p 0x653210710830910830e1882),(625,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step118564 : Forces 13 101 11 [1,0,4,0,0,6,8,10,0,7,2,3] [] Required := by
  refine priced 9998 [(694,p 0xc98940a49c4a4c44f1883122082),(139,p 0x64b4a04a4e44f1883122082),(1250,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step118565 : Forces 13 101 11 [1,0,4,0,0,6,8,0,10,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step64314 : Forces 13 101 10 [1,0,4,0,0,6,8,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step118560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118561⟩, True.intro⟩, step118562⟩, step118563⟩, True.intro⟩, True.intro⟩, step118564⟩, step118565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30375 : Forces 13 101 9 [1,0,4,0,0,6,8,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64314
  decide +kernel

theorem step30376 : Forces 13 101 9 [1,0,4,0,0,6,0,8,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step30377 : Forces 13 101 9 [1,0,4,0,0,6,0,0,8,7,2,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13964 : Forces 13 101 8 [1,0,4,0,0,6,0,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30372⟩, True.intro⟩, step30373⟩, step30374⟩, True.intro⟩, step30375⟩, step30376⟩, step30377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13965 : Forces 13 101 8 [1,0,4,0,0,0,6,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

end Pure13L101
