import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16404 : Forces 13 101 8 [1,0,0,0,3,0,0,0,0,5,4,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d320c51e5962882),(1,p 0x6534d11cc51a4922082),(1,p 0x4d344f18c51638e1882)] ?_
  decide +kernel

theorem step16405 : Forces 13 101 8 [1,7,0,0,3,0,0,0,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x4d13cd18c51618c6),(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step36592 : Forces 13 101 9 [1,0,7,0,3,0,0,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step36593 : Forces 13 101 9 [1,8,7,0,3,0,0,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step36594 : Forces 13 101 9 [1,0,7,8,3,0,0,0,0,5,4,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step36595 : Forces 13 101 9 [1,0,7,0,3,8,0,0,0,5,4,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step137552 : Forces 13 101 11 [1,0,7,0,3,0,8,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step137553 : Forces 13 101 11 [1,10,7,0,3,0,8,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step137554 : Forces 13 101 11 [1,0,7,10,3,0,8,0,0,5,4,2] [] Required := by
  refine priced 9998 [(833,p 0xcb2520e448314398818c3162882),(500,p 0x55121071e398a18c40e1882),(667,p 0x1321080a1082)] ?_
  decide +kernel

theorem step137555 : Forces 13 101 11 [1,0,7,0,3,10,8,0,0,5,4,2] [] Required := by
  refine priced 16 [(2,p 0xca6420e210610828d14830e1882),(1,p 0x32890838b10830e1882),(1,p 0x2a890838b10830e1882),(2,p 0x4210)] ?_
  decide +kernel

theorem step306884 : Forces 13 101 13 [1,0,7,0,3,0,8,10,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419669 : Forces 13 101 15 [1,12,7,0,3,0,8,10,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419670 : Forces 13 101 15 [1,12,7,14,3,0,8,10,0,5,4,2] [] Required := by
  refine priced 10001 [(1429,p 0x1925281e398a),(1428,p 0x29291e318a)] ?_
  decide +kernel

theorem step439139 : Forces 13 101 16 [1,12,7,0,3,14,8,10,0,5,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step439140 : Forces 13 101 16 [1,12,7,15,3,14,8,10,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step439141 : Forces 13 101 16 [1,12,7,0,3,14,8,10,15,5,4,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step419671 : Forces 13 101 15 [1,12,7,0,3,14,8,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step439139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419672 : Forces 13 101 15 [1,12,7,0,3,0,8,10,14,5,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step379458 : Forces 13 101 14 [1,12,7,0,3,0,8,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step419669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419670⟩, True.intro⟩, step419671⟩, True.intro⟩, True.intro⟩, step419672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306885 : Forces 13 101 13 [1,12,7,0,3,0,8,10,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step379458
  decide +kernel

theorem step306886 : Forces 13 101 13 [1,0,7,12,3,0,8,10,0,5,4,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a05a4e448314398818c3162882),(1364,p 0x18c60a1082)] ?_
  decide +kernel

theorem step379459 : Forces 13 101 14 [1,0,7,0,3,12,8,10,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step379460 : Forces 13 101 14 [1,13,7,0,3,12,8,10,0,5,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step379461 : Forces 13 101 14 [1,0,7,13,3,12,8,10,0,5,4,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step379462 : Forces 13 101 14 [1,0,7,0,3,12,8,10,13,5,4,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step306887 : Forces 13 101 13 [1,0,7,0,3,12,8,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step379459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step379460⟩, True.intro⟩, step379461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306888 : Forces 13 101 13 [1,0,7,0,3,0,8,10,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step214353 : Forces 13 101 12 [1,0,7,0,3,0,8,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step306884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306885⟩, True.intro⟩, step306886⟩, True.intro⟩, step306887⟩, True.intro⟩, True.intro⟩, step306888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137556 : Forces 13 101 11 [1,0,7,0,3,0,8,10,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step214353
  decide +kernel

theorem step137557 : Forces 13 101 11 [1,0,7,0,3,0,8,0,10,5,4,2] [] Required := by
  refine priced 16 [(1,p 0x64a41c890628f1c83162882),(2,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step77351 : Forces 13 101 10 [1,0,7,0,3,0,8,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step137552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137553⟩, True.intro⟩, step137554⟩, True.intro⟩, step137555⟩, True.intro⟩, step137556⟩, step137557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36596 : Forces 13 101 9 [1,0,7,0,3,0,8,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step77351
  decide +kernel

theorem step137558 : Forces 13 101 11 [1,0,7,0,3,0,0,8,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step137559 : Forces 13 101 11 [1,10,7,0,3,0,0,8,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step137560 : Forces 13 101 11 [1,0,7,10,3,0,0,8,0,5,4,2] [] Required := by
  refine priced 9998 [(294,p 0xc98941544831441881cc3162882),(882,p 0xc989411447314318818c3162882),(295,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step137561 : Forces 13 101 11 [1,0,7,0,3,10,0,8,0,5,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step306889 : Forces 13 101 13 [1,0,7,0,3,0,10,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419673 : Forces 13 101 15 [1,12,7,0,3,0,10,8,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419674 : Forces 13 101 15 [1,12,7,14,3,0,10,8,0,5,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98940a49c89062873103186)] ?_
  decide +kernel

theorem step439142 : Forces 13 101 16 [1,12,7,0,3,14,10,8,0,5,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step439143 : Forces 13 101 16 [1,12,7,15,3,14,10,8,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step439144 : Forces 13 101 16 [1,12,7,0,3,14,10,8,15,5,4,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step419675 : Forces 13 101 15 [1,12,7,0,3,14,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step439142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419676 : Forces 13 101 15 [1,12,7,0,3,0,10,8,14,5,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step379463 : Forces 13 101 14 [1,12,7,0,3,0,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step419673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419674⟩, True.intro⟩, step419675⟩, True.intro⟩, True.intro⟩, step419676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306890 : Forces 13 101 13 [1,12,7,0,3,0,10,8,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step379463
  decide +kernel

theorem step306891 : Forces 13 101 13 [1,0,7,12,3,0,10,8,0,5,4,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a05a4e448314398818c3162882),(1364,p 0x18c60a1082)] ?_
  decide +kernel

theorem step379464 : Forces 13 101 14 [1,0,7,0,3,12,10,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step447035 : Forces 13 101 17 [1,13,7,0,3,12,10,8,0,5,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step449968 : Forces 13 101 18 [1,13,7,16,3,12,10,8,0,5,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449969 : Forces 13 101 18 [1,13,7,16,3,12,10,8,17,5,4,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step447036 : Forces 13 101 17 [1,13,7,16,3,12,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step449968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447037 : Forces 13 101 17 [1,13,7,0,3,12,10,8,16,5,4,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step439145 : Forces 13 101 16 [1,13,7,0,3,12,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step447035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419677 : Forces 13 101 15 [1,13,7,0,3,12,10,8,0,5,4,2] [] Required := by
  refine advance 4 6 ?_ step439145
  decide +kernel

theorem step379465 : Forces 13 101 14 [1,13,7,0,3,12,10,8,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step419677
  decide +kernel

theorem step379466 : Forces 13 101 14 [1,0,7,13,3,12,10,8,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step379467 : Forces 13 101 14 [1,0,7,0,3,12,10,8,13,5,4,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step306892 : Forces 13 101 13 [1,0,7,0,3,12,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step379464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step379465⟩, True.intro⟩, step379466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306893 : Forces 13 101 13 [1,0,7,0,3,0,10,8,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step214354 : Forces 13 101 12 [1,0,7,0,3,0,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step306889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306890⟩, True.intro⟩, step306891⟩, True.intro⟩, step306892⟩, True.intro⟩, True.intro⟩, step306893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137562 : Forces 13 101 11 [1,0,7,0,3,0,10,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step214354
  decide +kernel

theorem step137563 : Forces 13 101 11 [1,0,7,0,3,0,0,8,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step77352 : Forces 13 101 10 [1,0,7,0,3,0,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step137558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137559⟩, True.intro⟩, step137560⟩, True.intro⟩, step137561⟩, step137562⟩, True.intro⟩, step137563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36597 : Forces 13 101 9 [1,0,7,0,3,0,0,8,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step77352
  decide +kernel

theorem step36598 : Forces 13 101 9 [1,0,7,0,3,0,0,0,8,5,4,2] [] Required := by
  refine priced 8 [(1,p 0xaa678e628b14830e1882),(1,p 0x9a278c628b14830e1882)] ?_
  decide +kernel

theorem step16406 : Forces 13 101 8 [1,0,7,0,3,0,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step36592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36593⟩, True.intro⟩, step36594⟩, True.intro⟩, step36595⟩, step36596⟩, step36597⟩, step36598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16407 : Forces 13 101 8 [1,0,0,7,3,0,0,0,0,5,4,2] [] Required := by
  refine priced 10002 [(301,p 0x32caa89062883106962882),(188,p 0x32caa89062873106962882),(150,p 0x32caa88e62873105962882),(188,p 0x32aa288e62873105962882),(414,p 0x32aa278e628631058e1882),(864,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step16408 : Forces 13 101 8 [1,0,0,0,3,7,0,0,0,5,4,2] [] Required := by
  refine priced 10001 [(357,p 0x32ca641cc20e51e6962882),(804,p 0x32aa241cc20e51a58e1882),(89,p 0x2a8a239cc1ce51638e1882),(89,p 0x2689e39cc1ce51638a1082),(1697,p 0x4d11ce71238a1082)] ?_
  decide +kernel

theorem step36599 : Forces 13 101 9 [1,0,0,0,3,0,7,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step36600 : Forces 13 101 9 [1,8,0,0,3,0,7,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step137564 : Forces 13 101 11 [1,0,8,0,3,0,7,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step137565 : Forces 13 101 11 [1,10,8,0,3,0,7,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step137566 : Forces 13 101 11 [1,0,8,10,3,0,7,0,0,5,4,2] [] Required := by
  refine priced 9998 [(833,p 0xcb2520e448314398818c3162882),(500,p 0x55121071e398a18c40e1882),(667,p 0x1321080a1082)] ?_
  decide +kernel

theorem step137567 : Forces 13 101 11 [1,0,8,0,3,10,7,0,0,5,4,2] [] Required := by
  refine priced 16 [(2,p 0xca6420e210610828d14830e1882),(1,p 0x32890838b10830e1882),(1,p 0x2a890838b10830e1882),(2,p 0x4210)] ?_
  decide +kernel

theorem step306894 : Forces 13 101 13 [1,0,8,0,3,0,7,10,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419678 : Forces 13 101 15 [1,12,8,0,3,0,7,10,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419679 : Forces 13 101 15 [1,12,8,14,3,0,7,10,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step419680 : Forces 13 101 15 [1,12,8,0,3,14,7,10,0,5,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step419681 : Forces 13 101 15 [1,12,8,0,3,0,7,10,14,5,4,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step379468 : Forces 13 101 14 [1,12,8,0,3,0,7,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step419678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419679⟩, True.intro⟩, step419680⟩, True.intro⟩, True.intro⟩, step419681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306895 : Forces 13 101 13 [1,12,8,0,3,0,7,10,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step379468
  decide +kernel

theorem step306896 : Forces 13 101 13 [1,0,8,12,3,0,7,10,0,5,4,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a05a4e448314398818c3162882),(1364,p 0x18c60a1082)] ?_
  decide +kernel

theorem step379469 : Forces 13 101 14 [1,0,8,0,3,12,7,10,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step379470 : Forces 13 101 14 [1,13,8,0,3,12,7,10,0,5,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step379471 : Forces 13 101 14 [1,0,8,13,3,12,7,10,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step379472 : Forces 13 101 14 [1,0,8,0,3,12,7,10,13,5,4,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step306897 : Forces 13 101 13 [1,0,8,0,3,12,7,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step379469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step379470⟩, True.intro⟩, step379471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306898 : Forces 13 101 13 [1,0,8,0,3,0,7,10,12,5,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step214355 : Forces 13 101 12 [1,0,8,0,3,0,7,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step306894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306895⟩, True.intro⟩, step306896⟩, True.intro⟩, step306897⟩, True.intro⟩, True.intro⟩, step306898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137568 : Forces 13 101 11 [1,0,8,0,3,0,7,10,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step214355
  decide +kernel

theorem step137569 : Forces 13 101 11 [1,0,8,0,3,0,7,0,10,5,4,2] [] Required := by
  refine priced 16 [(1,p 0x64a41c890628f1c83162882),(2,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step77353 : Forces 13 101 10 [1,0,8,0,3,0,7,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step137564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137565⟩, True.intro⟩, step137566⟩, True.intro⟩, step137567⟩, True.intro⟩, step137568⟩, step137569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36601 : Forces 13 101 9 [1,0,8,0,3,0,7,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step77353
  decide +kernel

theorem step36602 : Forces 13 101 9 [1,0,0,8,3,0,7,0,0,5,4,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step36603 : Forces 13 101 9 [1,0,0,0,3,8,7,0,0,5,4,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step137570 : Forces 13 101 11 [1,0,0,0,3,0,7,8,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step137571 : Forces 13 101 11 [1,10,0,0,3,0,7,8,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step306899 : Forces 13 101 13 [1,0,10,0,3,0,7,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419682 : Forces 13 101 15 [1,12,10,0,3,0,7,8,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419683 : Forces 13 101 15 [1,12,10,14,3,0,7,8,0,5,4,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c89062873103186),(2000,p 0x25291a318a)] ?_
  decide +kernel

theorem step447038 : Forces 13 101 17 [1,12,10,0,3,14,7,8,0,5,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447039 : Forces 13 101 17 [1,12,10,16,3,14,7,8,0,5,4,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step447040 : Forces 13 101 17 [1,12,10,0,3,14,7,8,16,5,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step439146 : Forces 13 101 16 [1,12,10,0,3,14,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step447038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419684 : Forces 13 101 15 [1,12,10,0,3,14,7,8,0,5,4,2] [] Required := by
  refine advance 6 8 ?_ step439146
  decide +kernel

theorem step419685 : Forces 13 101 15 [1,12,10,0,3,0,7,8,14,5,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step379473 : Forces 13 101 14 [1,12,10,0,3,0,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step419682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419683⟩, True.intro⟩, step419684⟩, True.intro⟩, True.intro⟩, step419685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306900 : Forces 13 101 13 [1,12,10,0,3,0,7,8,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step379473
  decide +kernel

theorem step306901 : Forces 13 101 13 [1,0,10,12,3,0,7,8,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step306902 : Forces 13 101 13 [1,0,10,0,3,12,7,8,0,5,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306903 : Forces 13 101 13 [1,0,10,0,3,0,7,8,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step214356 : Forces 13 101 12 [1,0,10,0,3,0,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step306899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306900⟩, True.intro⟩, step306901⟩, True.intro⟩, step306902⟩, True.intro⟩, True.intro⟩, step306903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137572 : Forces 13 101 11 [1,0,10,0,3,0,7,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step214356
  decide +kernel

theorem step137573 : Forces 13 101 11 [1,0,0,10,3,0,7,8,0,5,4,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c99062883106962882),(1333,p 0x4a5234631438a1082)] ?_
  decide +kernel

theorem step137574 : Forces 13 101 11 [1,0,0,0,3,10,7,8,0,5,4,2] [] Required := by
  refine priced 10005 [(385,p 0xc98940c49c524c25251e58e1882),(384,p 0x1325281638e1882),(3462,p 0x25291638a1082)] ?_
  decide +kernel

theorem step137575 : Forces 13 101 11 [1,0,0,0,3,0,7,8,10,5,4,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step77354 : Forces 13 101 10 [1,0,0,0,3,0,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step137570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137571⟩, step137572⟩, step137573⟩, True.intro⟩, step137574⟩, True.intro⟩, True.intro⟩, step137575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36604 : Forces 13 101 9 [1,0,0,0,3,0,7,8,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step77354
  decide +kernel

theorem step36605 : Forces 13 101 9 [1,0,0,0,3,0,7,0,8,5,4,2] [] Required := by
  refine priced 10000 [(192,p 0xc98839320c51e5962882),(770,p 0xa92838f1cc51e58e1882),(256,p 0x990838f18c51658e1882),(961,p 0x990838f18c51638e1882),(257,p 0x1638a1082)] ?_
  decide +kernel

theorem step16409 : Forces 13 101 8 [1,0,0,0,3,0,7,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step36599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36600⟩, step36601⟩, step36602⟩, True.intro⟩, step36603⟩, True.intro⟩, step36604⟩, step36605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36606 : Forces 13 101 9 [1,0,0,0,3,0,0,7,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step36607 : Forces 13 101 9 [1,8,0,0,3,0,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step137576 : Forces 13 101 11 [1,0,8,0,3,0,0,7,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step137577 : Forces 13 101 11 [1,10,8,0,3,0,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step137578 : Forces 13 101 11 [1,0,8,10,3,0,0,7,0,5,4,2] [] Required := by
  refine priced 9998 [(294,p 0xc98941544831441881cc3162882),(882,p 0xc989411447314318818c3162882),(295,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step137579 : Forces 13 101 11 [1,0,8,0,3,10,0,7,0,5,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step306904 : Forces 13 101 13 [1,0,8,0,3,0,10,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419686 : Forces 13 101 15 [1,12,8,0,3,0,10,7,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419687 : Forces 13 101 15 [1,12,8,14,3,0,10,7,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step419688 : Forces 13 101 15 [1,12,8,0,3,14,10,7,0,5,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step419689 : Forces 13 101 15 [1,12,8,0,3,0,10,7,14,5,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step379474 : Forces 13 101 14 [1,12,8,0,3,0,10,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step419686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419687⟩, True.intro⟩, step419688⟩, True.intro⟩, True.intro⟩, step419689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306905 : Forces 13 101 13 [1,12,8,0,3,0,10,7,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step379474
  decide +kernel

theorem step306906 : Forces 13 101 13 [1,0,8,12,3,0,10,7,0,5,4,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a05a4e448314398818c3162882),(1364,p 0x18c60a1082)] ?_
  decide +kernel

theorem step379475 : Forces 13 101 14 [1,0,8,0,3,12,10,7,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step379476 : Forces 13 101 14 [1,13,8,0,3,12,10,7,0,5,4,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step379477 : Forces 13 101 14 [1,0,8,13,3,12,10,7,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step379478 : Forces 13 101 14 [1,0,8,0,3,12,10,7,13,5,4,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step306907 : Forces 13 101 13 [1,0,8,0,3,12,10,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step379475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step379476⟩, True.intro⟩, step379477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306908 : Forces 13 101 13 [1,0,8,0,3,0,10,7,12,5,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step214357 : Forces 13 101 12 [1,0,8,0,3,0,10,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step306904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306905⟩, True.intro⟩, step306906⟩, True.intro⟩, step306907⟩, True.intro⟩, True.intro⟩, step306908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137580 : Forces 13 101 11 [1,0,8,0,3,0,10,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step214357
  decide +kernel

theorem step137581 : Forces 13 101 11 [1,0,8,0,3,0,0,7,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step77355 : Forces 13 101 10 [1,0,8,0,3,0,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step137576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137577⟩, True.intro⟩, step137578⟩, True.intro⟩, step137579⟩, step137580⟩, True.intro⟩, step137581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36608 : Forces 13 101 9 [1,0,8,0,3,0,0,7,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step77355
  decide +kernel

theorem step36609 : Forces 13 101 9 [1,0,0,8,3,0,0,7,0,5,4,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step36610 : Forces 13 101 9 [1,0,0,0,3,8,0,7,0,5,4,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step137582 : Forces 13 101 11 [1,0,0,0,3,0,8,7,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step137583 : Forces 13 101 11 [1,10,0,0,3,0,8,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step306909 : Forces 13 101 13 [1,0,10,0,3,0,8,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419690 : Forces 13 101 15 [1,12,10,0,3,0,8,7,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419691 : Forces 13 101 15 [1,12,10,14,3,0,8,7,0,5,4,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c89062873103186),(2000,p 0x25291a318a)] ?_
  decide +kernel

theorem step419692 : Forces 13 101 15 [1,12,10,0,3,14,8,7,0,5,4,2] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step419693 : Forces 13 101 15 [1,12,10,0,3,0,8,7,14,5,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step379479 : Forces 13 101 14 [1,12,10,0,3,0,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step419690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419691⟩, True.intro⟩, step419692⟩, True.intro⟩, True.intro⟩, step419693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306910 : Forces 13 101 13 [1,12,10,0,3,0,8,7,0,5,4,2] [] Required := by
  refine advance 0 2 ?_ step379479
  decide +kernel

theorem step306911 : Forces 13 101 13 [1,0,10,12,3,0,8,7,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step306912 : Forces 13 101 13 [1,0,10,0,3,12,8,7,0,5,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306913 : Forces 13 101 13 [1,0,10,0,3,0,8,7,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step214358 : Forces 13 101 12 [1,0,10,0,3,0,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step306909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306910⟩, True.intro⟩, step306911⟩, True.intro⟩, step306912⟩, True.intro⟩, True.intro⟩, step306913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137584 : Forces 13 101 11 [1,0,10,0,3,0,8,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step214358
  decide +kernel

theorem step137585 : Forces 13 101 11 [1,0,0,10,3,0,8,7,0,5,4,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062873105962882),(1667,p 0x34631438a1082)] ?_
  decide +kernel

theorem step137586 : Forces 13 101 11 [1,0,0,0,3,10,8,7,0,5,4,2] [] Required := by
  refine priced 10005 [(385,p 0xc98940c49c524c25251e58e1882),(384,p 0x1325281638e1882),(3462,p 0x25291638a1082)] ?_
  decide +kernel

theorem step137587 : Forces 13 101 11 [1,0,0,0,3,0,8,7,10,5,4,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step77356 : Forces 13 101 10 [1,0,0,0,3,0,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step137582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137583⟩, step137584⟩, step137585⟩, True.intro⟩, step137586⟩, True.intro⟩, True.intro⟩, step137587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36611 : Forces 13 101 9 [1,0,0,0,3,0,8,7,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step77356
  decide +kernel

theorem step36612 : Forces 13 101 9 [1,0,0,0,3,0,0,7,8,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step16410 : Forces 13 101 8 [1,0,0,0,3,0,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step36606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36607⟩, step36608⟩, step36609⟩, True.intro⟩, step36610⟩, step36611⟩, True.intro⟩, step36612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16411 : Forces 13 101 8 [1,0,0,0,3,0,0,0,7,5,4,2] [] Required := by
  refine priced 9998 [(105,p 0x1955320c51e6962882),(489,p 0x194d320c51e5962882),(105,p 0x194cf1cc51e5962882),(175,p 0x1344f1cc51a58e1882),(839,p 0x1344f18c51638e1882),(175,p 0x113cf18c51638a1082)] ?_
  decide +kernel

theorem step7528 : Forces 13 101 7 [1,0,0,0,3,0,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step16404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16405⟩, step16406⟩, step16407⟩, True.intro⟩, step16408⟩, step16409⟩, step16410⟩, step16411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2978 : Forces 13 101 6 [1,0,0,0,3,0,0,0,0,5,4,2] [] Required := by
  refine advance 10 12 ?_ step7528
  decide +kernel

theorem step939 : Forces 13 101 5 [1,0,0,0,0,3,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594c939889e5962882),(1,p 0x6596534c839879a4922082),(1,p 0x6594d344739869638e1882)] ?_
  decide +kernel

theorem step7529 : Forces 13 101 7 [1,4,0,0,0,3,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
