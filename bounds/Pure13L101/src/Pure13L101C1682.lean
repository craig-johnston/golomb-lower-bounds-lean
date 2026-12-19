import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43053 : Forces 13 101 9 [1,0,6,0,7,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step152245 : Forces 13 101 11 [1,8,6,0,7,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step152246 : Forces 13 101 11 [1,8,6,10,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a318a),(1,p 0x154c94a089a318a)] ?_
  decide +kernel

theorem step232836 : Forces 13 101 12 [1,8,6,0,7,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step232837 : Forces 13 101 12 [1,8,6,11,7,10,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step232838 : Forces 13 101 12 [1,8,6,0,7,10,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step232839 : Forces 13 101 12 [1,8,6,0,7,10,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step232840 : Forces 13 101 12 [1,8,6,0,7,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step152247 : Forces 13 101 11 [1,8,6,0,7,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232837⟩, True.intro⟩, True.intro⟩, step232838⟩, True.intro⟩, step232839⟩, step232840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152248 : Forces 13 101 11 [1,8,6,0,7,0,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step152249 : Forces 13 101 11 [1,8,6,0,7,0,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step152250 : Forces 13 101 11 [1,8,6,0,7,0,0,4,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89459 : Forces 13 101 10 [1,8,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152246⟩, True.intro⟩, step152247⟩, step152248⟩, True.intro⟩, step152249⟩, step152250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43054 : Forces 13 101 9 [1,8,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89459
  decide +kernel

theorem step43055 : Forces 13 101 9 [1,0,6,8,7,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x32c989413448314398818c3162882),(333,p 0xca64a504cf18c5122082)] ?_
  decide +kernel

theorem step89460 : Forces 13 101 10 [1,0,6,0,7,8,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step89461 : Forces 13 101 10 [1,9,6,0,7,8,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step89462 : Forces 13 101 10 [1,0,6,9,7,8,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step152251 : Forces 13 101 11 [1,0,6,0,7,8,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step152252 : Forces 13 101 11 [1,10,6,0,7,8,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step152253 : Forces 13 101 11 [1,0,6,10,7,8,9,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step232841 : Forces 13 101 12 [1,0,6,0,7,8,9,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step232842 : Forces 13 101 12 [1,11,6,0,7,8,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step232843 : Forces 13 101 12 [1,0,6,11,7,8,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step232844 : Forces 13 101 12 [1,0,6,0,7,8,9,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152254 : Forces 13 101 11 [1,0,6,0,7,8,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232842⟩, True.intro⟩, step232843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152255 : Forces 13 101 11 [1,0,6,0,7,8,9,4,0,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89463 : Forces 13 101 10 [1,0,6,0,7,8,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152252⟩, True.intro⟩, step152253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152254⟩, step152255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152256 : Forces 13 101 11 [1,0,6,0,7,8,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step327642 : Forces 13 101 13 [1,10,6,0,7,8,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step327643 : Forces 13 101 13 [1,10,6,12,7,8,0,4,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step327644 : Forces 13 101 13 [1,10,6,0,7,8,12,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327645 : Forces 13 101 13 [1,10,6,0,7,8,0,4,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232845 : Forces 13 101 12 [1,10,6,0,7,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step327642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327643⟩, True.intro⟩, True.intro⟩, step327644⟩, True.intro⟩, True.intro⟩, step327645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152257 : Forces 13 101 11 [1,10,6,0,7,8,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232845
  decide +kernel

theorem step152258 : Forces 13 101 11 [1,0,6,10,7,8,0,4,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step152259 : Forces 13 101 11 [1,0,6,0,7,8,10,4,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step152260 : Forces 13 101 11 [1,0,6,0,7,8,0,4,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89464 : Forces 13 101 10 [1,0,6,0,7,8,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152257⟩, True.intro⟩, step152258⟩, True.intro⟩, True.intro⟩, step152259⟩, True.intro⟩, True.intro⟩, step152260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152261 : Forces 13 101 11 [1,0,6,0,7,8,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step393656 : Forces 13 101 14 [1,10,6,0,7,8,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step393657 : Forces 13 101 14 [1,10,6,13,7,8,0,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step393658 : Forces 13 101 14 [1,10,6,0,7,8,13,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393659 : Forces 13 101 14 [1,10,6,0,7,8,0,4,13,9,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step327646 : Forces 13 101 13 [1,10,6,0,7,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393657⟩, True.intro⟩, True.intro⟩, step393658⟩, True.intro⟩, step393659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232846 : Forces 13 101 12 [1,10,6,0,7,8,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step327646
  decide +kernel

theorem step152262 : Forces 13 101 11 [1,10,6,0,7,8,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step232846
  decide +kernel

theorem step152263 : Forces 13 101 11 [1,0,6,10,7,8,0,4,0,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step152264 : Forces 13 101 11 [1,0,6,0,7,8,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152265 : Forces 13 101 11 [1,0,6,0,7,8,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89465 : Forces 13 101 10 [1,0,6,0,7,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152262⟩, True.intro⟩, step152263⟩, True.intro⟩, True.intro⟩, step152264⟩, True.intro⟩, step152265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43056 : Forces 13 101 9 [1,0,6,0,7,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89461⟩, True.intro⟩, step89462⟩, True.intro⟩, True.intro⟩, step89463⟩, True.intro⟩, step89464⟩, step89465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89466 : Forces 13 101 10 [1,0,6,0,7,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step232847 : Forces 13 101 12 [1,9,6,0,7,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step393660 : Forces 13 101 14 [1,9,6,11,7,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393661 : Forces 13 101 14 [1,9,6,11,7,13,8,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a50)] ?_
  decide +kernel

theorem step393662 : Forces 13 101 14 [1,9,6,11,7,0,8,4,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step393663 : Forces 13 101 14 [1,9,6,11,7,0,8,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step327647 : Forces 13 101 13 [1,9,6,11,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393661⟩, True.intro⟩, True.intro⟩, step393662⟩, step393663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232848 : Forces 13 101 12 [1,9,6,11,7,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327647
  decide +kernel

theorem step393664 : Forces 13 101 14 [1,9,6,0,7,11,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step393665 : Forces 13 101 14 [1,9,6,13,7,11,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step427904 : Forces 13 101 15 [1,9,6,0,7,11,8,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427905 : Forces 13 101 15 [1,9,6,14,7,11,8,4,13,0,3,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step427906 : Forces 13 101 15 [1,9,6,0,7,11,8,4,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393666 : Forces 13 101 14 [1,9,6,0,7,11,8,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393667 : Forces 13 101 14 [1,9,6,0,7,11,8,4,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step327648 : Forces 13 101 13 [1,9,6,0,7,11,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393666⟩, step393667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232849 : Forces 13 101 12 [1,9,6,0,7,11,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327648
  decide +kernel

theorem step232850 : Forces 13 101 12 [1,9,6,0,7,0,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232851 : Forces 13 101 12 [1,9,6,0,7,0,8,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152266 : Forces 13 101 11 [1,9,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232848⟩, True.intro⟩, step232849⟩, True.intro⟩, True.intro⟩, step232850⟩, step232851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89467 : Forces 13 101 10 [1,9,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152266
  decide +kernel

theorem step152267 : Forces 13 101 11 [1,0,6,9,7,0,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152268 : Forces 13 101 11 [1,10,6,9,7,0,8,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step152269 : Forces 13 101 11 [1,0,6,9,7,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step152270 : Forces 13 101 11 [1,0,6,9,7,0,8,4,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step152271 : Forces 13 101 11 [1,0,6,9,7,0,8,4,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89468 : Forces 13 101 10 [1,0,6,9,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152269⟩, True.intro⟩, True.intro⟩, step152270⟩, step152271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152272 : Forces 13 101 11 [1,0,6,0,7,9,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step152273 : Forces 13 101 11 [1,10,6,0,7,9,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step152274 : Forces 13 101 11 [1,0,6,10,7,9,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152275 : Forces 13 101 11 [1,0,6,0,7,9,8,4,10,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step152276 : Forces 13 101 11 [1,0,6,0,7,9,8,4,0,10,3,2] [] Required := by
  refine priced 10003 [(313,p 0x64c4a0624e29261292911c83162882),(312,p 0x19292812938b14830e1882),(1562,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step89469 : Forces 13 101 10 [1,0,6,0,7,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152273⟩, True.intro⟩, step152274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152275⟩, step152276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152277 : Forces 13 101 11 [1,0,6,0,7,0,8,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step427907 : Forces 13 101 15 [1,10,6,0,7,0,8,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427908 : Forces 13 101 15 [1,10,6,14,7,0,8,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step427909 : Forces 13 101 15 [1,10,6,0,7,14,8,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step427910 : Forces 13 101 15 [1,10,6,0,7,0,8,4,9,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393668 : Forces 13 101 14 [1,10,6,0,7,0,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427908⟩, True.intro⟩, step427909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327649 : Forces 13 101 13 [1,10,6,0,7,0,8,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393668
  decide +kernel

theorem step232852 : Forces 13 101 12 [1,10,6,0,7,0,8,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327649
  decide +kernel

theorem step152278 : Forces 13 101 11 [1,10,6,0,7,0,8,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232852
  decide +kernel

theorem step152279 : Forces 13 101 11 [1,0,6,10,7,0,8,4,9,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step152280 : Forces 13 101 11 [1,0,6,0,7,10,8,4,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step152281 : Forces 13 101 11 [1,0,6,0,7,0,8,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89470 : Forces 13 101 10 [1,0,6,0,7,0,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152278⟩, True.intro⟩, step152279⟩, True.intro⟩, step152280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89471 : Forces 13 101 10 [1,0,6,0,7,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43057 : Forces 13 101 9 [1,0,6,0,7,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89467⟩, True.intro⟩, step89468⟩, True.intro⟩, step89469⟩, True.intro⟩, True.intro⟩, step89470⟩, step89471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89472 : Forces 13 101 10 [1,0,6,0,7,0,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step232853 : Forces 13 101 12 [1,9,6,0,7,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step232854 : Forces 13 101 12 [1,9,6,11,7,0,0,4,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062863103186),(1,p 0x39ce)] ?_
  decide +kernel

theorem step393669 : Forces 13 101 14 [1,9,6,0,7,11,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step393670 : Forces 13 101 14 [1,9,6,13,7,11,0,4,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step427911 : Forces 13 101 15 [1,9,6,0,7,11,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427912 : Forces 13 101 15 [1,9,6,14,7,11,13,4,8,0,3,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step427913 : Forces 13 101 15 [1,9,6,0,7,11,13,4,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393671 : Forces 13 101 14 [1,9,6,0,7,11,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393672 : Forces 13 101 14 [1,9,6,0,7,11,0,4,8,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step327650 : Forces 13 101 13 [1,9,6,0,7,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393670⟩, True.intro⟩, True.intro⟩, step393671⟩, True.intro⟩, True.intro⟩, step393672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232855 : Forces 13 101 12 [1,9,6,0,7,11,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327650
  decide +kernel

theorem step232856 : Forces 13 101 12 [1,9,6,0,7,0,11,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232857 : Forces 13 101 12 [1,9,6,0,7,0,0,4,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152282 : Forces 13 101 11 [1,9,6,0,7,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232854⟩, True.intro⟩, step232855⟩, step232856⟩, True.intro⟩, True.intro⟩, step232857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89473 : Forces 13 101 10 [1,9,6,0,7,0,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152282
  decide +kernel

theorem step89474 : Forces 13 101 10 [1,0,6,9,7,0,0,4,8,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step152283 : Forces 13 101 11 [1,0,6,0,7,9,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step152284 : Forces 13 101 11 [1,10,6,0,7,9,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step152285 : Forces 13 101 11 [1,0,6,10,7,9,0,4,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152286 : Forces 13 101 11 [1,0,6,0,7,9,10,4,8,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step152287 : Forces 13 101 11 [1,0,6,0,7,9,0,4,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step89475 : Forces 13 101 10 [1,0,6,0,7,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152284⟩, True.intro⟩, step152285⟩, True.intro⟩, True.intro⟩, step152286⟩, True.intro⟩, True.intro⟩, step152287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89476 : Forces 13 101 10 [1,0,6,0,7,0,9,4,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step89477 : Forces 13 101 10 [1,0,6,0,7,0,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43058 : Forces 13 101 9 [1,0,6,0,7,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89473⟩, True.intro⟩, step89474⟩, True.intro⟩, step89475⟩, step89476⟩, True.intro⟩, True.intro⟩, step89477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89478 : Forces 13 101 10 [1,0,6,0,7,0,0,4,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step89479 : Forces 13 101 10 [1,9,6,0,7,0,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x2a4a5044d18c5162106),(1666,p 0x99294113463142908),(1667,p 0x1294913463142108)] ?_
  decide +kernel

theorem step89480 : Forces 13 101 10 [1,0,6,9,7,0,0,4,0,8,3,2] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step152288 : Forces 13 101 11 [1,0,6,0,7,9,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step152289 : Forces 13 101 11 [1,10,6,0,7,9,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152290 : Forces 13 101 11 [1,0,6,10,7,9,0,4,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step327651 : Forces 13 101 13 [1,0,6,0,7,9,10,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step327652 : Forces 13 101 13 [1,12,6,0,7,9,10,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step327653 : Forces 13 101 13 [1,0,6,12,7,9,10,4,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step327654 : Forces 13 101 13 [1,0,6,0,7,9,10,4,12,8,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step232858 : Forces 13 101 12 [1,0,6,0,7,9,10,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step327652⟩, True.intro⟩, step327653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152291 : Forces 13 101 11 [1,0,6,0,7,9,10,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232858
  decide +kernel

theorem step152292 : Forces 13 101 11 [1,0,6,0,7,9,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step89481 : Forces 13 101 10 [1,0,6,0,7,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152289⟩, True.intro⟩, step152290⟩, True.intro⟩, True.intro⟩, step152291⟩, True.intro⟩, step152292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89482 : Forces 13 101 10 [1,0,6,0,7,0,9,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89483 : Forces 13 101 10 [1,0,6,0,7,0,0,4,9,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step43059 : Forces 13 101 9 [1,0,6,0,7,0,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step89478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89479⟩, True.intro⟩, step89480⟩, True.intro⟩, step89481⟩, step89482⟩, True.intro⟩, step89483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19305 : Forces 13 101 8 [1,0,6,0,7,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43054⟩, True.intro⟩, step43055⟩, True.intro⟩, step43056⟩, step43057⟩, True.intro⟩, step43058⟩, step43059⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
