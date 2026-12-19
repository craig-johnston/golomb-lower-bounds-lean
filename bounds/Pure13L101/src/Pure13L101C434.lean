import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2237 : Forces 13 101 6 [1,0,4,0,0,0,0,2,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f1483162882),(1,p 0x32cb24a504d13cd1083122082),(1,p 0xcb299294113cd14840e1882)] ?_
  decide +kernel

theorem step2238 : Forces 13 101 6 [1,5,4,0,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10003 [(64,p 0x1965931282a9a268c41862083102),(321,p 0x1965931282a9a268c41852082902),(128,p 0x1965529282689e58a41842082102),(384,p 0x1965529282289a58a41842082102),(385,p 0x1965529282289a58841842082102),(1026,p 0x1955325282269a2108),(641,p 0x64a52879a294a)] ?_
  decide +kernel

theorem step2239 : Forces 13 101 6 [1,0,4,5,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10006 [(179,p 0x1965931282a9a2414820a31a3082),(357,p 0x196593128269a2394814a3162882),(893,p 0x1965529282689a294814a3122082),(535,p 0x64a528318c)] ?_
  decide +kernel

theorem step5859 : Forces 13 101 7 [1,0,4,0,5,0,0,2,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step5860 : Forces 13 101 7 [1,6,4,0,5,0,0,2,0,0,0,3] [] Required := by
  refine priced 9998 [(833,p 0xcb2c98941544831468c41852082902),(1667,p 0x32a9294913463142108)] ?_
  decide +kernel

theorem step5861 : Forces 13 101 7 [1,0,4,6,5,0,0,2,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step5862 : Forces 13 101 7 [1,0,4,0,5,6,0,2,0,0,0,3] [] Required := by
  refine priced 10002 [(893,p 0xcb2c98941324e610728d1883162882),(268,p 0xcb2992941120e610728b10830e1882),(268,p 0x1965325282241cc10840e1882),(178,p 0x3252941ce70e1882),(179,p 0x2e5294)] ?_
  decide +kernel

theorem step5863 : Forces 13 101 7 [1,0,4,0,5,0,6,2,0,0,0,3] [] Required := by
  refine priced 10003 [(39,p 0xcb2c98940c49ca94629120831a3082),(552,p 0xcb2c98940b49c990628f1883162882),(551,p 0xcb2a94940949c890628b1483122082),(472,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step5864 : Forces 13 101 7 [1,0,4,0,5,0,0,2,6,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d1883162882)] ?_
  decide +kernel

theorem step5865 : Forces 13 101 7 [1,0,4,0,5,0,0,2,0,6,0,3] [] Required := by
  refine priced 10000 [(781,p 0xc98b51931282a890628d1883162882),(313,p 0xc98b51529282288e628b10830e1882),(312,p 0xc98b51525282288e628b10830e1882),(313,p 0x64c5a889a318a10840e1882)] ?_
  decide +kernel

theorem step12800 : Forces 13 101 8 [1,0,4,0,5,0,0,2,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step112853 : Forces 13 101 11 [1,7,4,0,5,0,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112854 : Forces 13 101 11 [1,7,4,10,5,0,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step112855 : Forces 13 101 11 [1,7,4,0,5,10,0,2,0,0,6,3] [] Required := by
  refine priced 9999 [(769,p 0x1964c4a0990730839468c41852082902),(769,p 0x2e992940839c2108),(1539,p 0xa92948839c2108)] ?_
  decide +kernel

theorem step112856 : Forces 13 101 11 [1,7,4,0,5,0,10,2,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step112857 : Forces 13 101 11 [1,7,4,0,5,0,0,2,10,0,6,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step112858 : Forces 13 101 11 [1,7,4,0,5,0,0,2,0,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step60258 : Forces 13 101 10 [1,7,4,0,5,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112854⟩, True.intro⟩, step112855⟩, step112856⟩, True.intro⟩, step112857⟩, step112858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28101 : Forces 13 101 9 [1,7,4,0,5,0,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60258
  decide +kernel

theorem step12801 : Forces 13 101 8 [1,7,4,0,5,0,0,2,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28101
  decide +kernel

theorem step12802 : Forces 13 101 8 [1,0,4,7,5,0,0,2,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step28102 : Forces 13 101 9 [1,0,4,0,5,7,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step28103 : Forces 13 101 9 [1,8,4,0,5,7,0,2,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step28104 : Forces 13 101 9 [1,0,4,8,5,7,0,2,0,0,6,3] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step28105 : Forces 13 101 9 [1,0,4,0,5,7,8,2,0,0,6,3] [] Required := by
  refine priced 10000 [(156,p 0x1964c4a0524e252612928d1883162882),(625,p 0xcb26250252712930d1883162882),(625,p 0x32992940b10830e1882),(313,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step28106 : Forces 13 101 9 [1,0,4,0,5,7,0,2,8,0,6,3] [] Required := by
  refine priced 10002 [(975,p 0x19314918a41324e612728d1883162882),(83,p 0x19314918a41324e610728b10830e1882),(96,p 0x64a524529020e70e1882),(371,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step28107 : Forces 13 101 9 [1,0,4,0,5,7,0,2,0,8,6,3] [] Required := by
  refine priced 9999 [(714,p 0xc98941320e610728d1883162882),(143,p 0xc98941320e610728d1883122082),(286,p 0xa94941120e610728b14830e1882),(571,p 0x1325282241cc10840e1882)] ?_
  decide +kernel

theorem step12803 : Forces 13 101 8 [1,0,4,0,5,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step28102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28103⟩, True.intro⟩, step28104⟩, True.intro⟩, True.intro⟩, step28105⟩, True.intro⟩, step28106⟩, step28107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12804 : Forces 13 101 8 [1,0,4,0,5,0,7,2,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12805 : Forces 13 101 8 [1,0,4,0,5,0,0,2,7,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step12806 : Forces 13 101 8 [1,0,4,0,5,0,0,2,0,7,6,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x15292822890628b14830e1882),(417,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step5866 : Forces 13 101 7 [1,0,4,0,5,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step12800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12801⟩, True.intro⟩, step12802⟩, True.intro⟩, step12803⟩, step12804⟩, True.intro⟩, step12805⟩, step12806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2240 : Forces 13 101 6 [1,0,4,0,5,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step5859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5860⟩, True.intro⟩, step5861⟩, True.intro⟩, step5862⟩, step5863⟩, True.intro⟩, step5864⟩, step5865⟩, step5866⟩, True.intro⟩
  decide +kernel

theorem step2241 : Forces 13 101 6 [1,0,4,0,0,5,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc44d1883162882),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step2242 : Forces 13 101 6 [1,0,4,0,0,0,5,2,0,0,0,3] [] Required := by
  refine priced 6 [(1,p 0x19657292812939144b1483122082)] ?_
  decide +kernel

theorem step2243 : Forces 13 101 6 [1,0,4,0,0,0,0,2,5,0,0,3] [] Required := by
  refine priced 10003 [(867,p 0x1964c52462905534cd1883162882),(133,p 0x1964c52462904d334b1083122082),(67,p 0x3252944d32c910830e1882),(66,p 0x64a52878c630910830e1882),(67,p 0xc5ac78c630910830e1882),(267,p 0xc5ac318c10840e1882)] ?_
  decide +kernel

theorem step2244 : Forces 13 101 6 [1,0,4,0,0,0,0,2,0,5,0,3] [] Required := by
  refine priced 10000 [(536,p 0x19316a32625055344d1883162882),(178,p 0x19316a3262504d144d1883162882),(834,p 0x19316a2a4a5045134b10830e1882),(59,p 0x3262d445134b10830e1882),(179,p 0xc98b51134b10840e1882)] ?_
  decide +kernel

theorem step5867 : Forces 13 101 7 [1,0,4,0,0,0,0,2,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step5868 : Forces 13 101 7 [1,6,4,0,0,0,0,2,0,0,5,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a089a6922106)] ?_
  decide +kernel

theorem step5869 : Forces 13 101 7 [1,0,4,6,0,0,0,2,0,0,5,3] [] Required := by
  refine priced 10001 [(114,p 0x659312832ba2414820a31a3082),(113,p 0x6593128269a2394818a3162882),(228,p 0x6593128269a2394814a3162882),(113,p 0x6593128269a2314814a3122082),(114,p 0x6572d282699a314814a3122082),(113,p 0x6572d282689a314814a3122082),(682,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step12807 : Forces 13 101 8 [1,0,4,0,6,0,0,2,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step12808 : Forces 13 101 8 [1,7,4,0,6,0,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12809 : Forces 13 101 8 [1,0,4,7,6,0,0,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step60259 : Forces 13 101 10 [1,0,4,0,6,7,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step60260 : Forces 13 101 10 [1,9,4,0,6,7,0,2,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step60261 : Forces 13 101 10 [1,0,4,9,6,7,0,2,0,0,5,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step60262 : Forces 13 101 10 [1,0,4,0,6,7,9,2,0,0,5,3] [] Required := by
  refine priced 10000 [(313,p 0x1964c4a0624e312612929120831e3882),(138,p 0xcb2625031271693111c83162882),(487,p 0x653252812938910830e1882),(312,p 0xc92948910830e1882),(486,p 0xb92948910830e1882)] ?_
  decide +kernel

theorem step60263 : Forces 13 101 10 [1,0,4,0,6,7,0,2,9,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step112859 : Forces 13 101 11 [1,0,4,0,6,7,0,2,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step112860 : Forces 13 101 11 [1,10,4,0,6,7,0,2,0,9,5,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112861 : Forces 13 101 11 [1,0,4,10,6,7,0,2,0,9,5,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step112862 : Forces 13 101 11 [1,0,4,0,6,7,10,2,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step112863 : Forces 13 101 11 [1,0,4,0,6,7,0,2,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step60264 : Forces 13 101 10 [1,0,4,0,6,7,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step112859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step112860⟩, True.intro⟩, step112861⟩, True.intro⟩, True.intro⟩, step112862⟩, True.intro⟩, step112863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28108 : Forces 13 101 9 [1,0,4,0,6,7,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60260⟩, True.intro⟩, step60261⟩, True.intro⟩, True.intro⟩, step60262⟩, True.intro⟩, step60263⟩, step60264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12810 : Forces 13 101 8 [1,0,4,0,6,7,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28108
  decide +kernel

theorem step112864 : Forces 13 101 11 [1,0,4,0,6,0,7,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step268440 : Forces 13 101 13 [1,10,4,0,6,0,7,2,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step268441 : Forces 13 101 13 [1,10,4,12,6,0,7,2,0,0,5,3] [] Required := by
  refine priced 10003 [(571,p 0x1964c4a0524e4483143188),(858,p 0x1954a4a04a4e4483143188)] ?_
  decide +kernel

theorem step268442 : Forces 13 101 13 [1,10,4,0,6,12,7,2,0,0,5,3] [] Required := by
  refine priced 10001 [(526,p 0x32a92940949c68a41842082102),(1579,p 0xcaa4a502527162106),(527,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step268443 : Forces 13 101 13 [1,10,4,0,6,0,7,2,12,0,5,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step357923 : Forces 13 101 14 [1,10,4,0,6,0,7,2,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step357924 : Forces 13 101 14 [1,10,4,13,6,0,7,2,0,12,5,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step357925 : Forces 13 101 14 [1,10,4,0,6,13,7,2,0,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step357926 : Forces 13 101 14 [1,10,4,0,6,0,7,2,13,12,5,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step268444 : Forces 13 101 13 [1,10,4,0,6,0,7,2,0,12,5,3] [] Required := by
  refine splitGap ?_ step357923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357924⟩, True.intro⟩, step357925⟩, True.intro⟩, True.intro⟩, step357926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180519 : Forces 13 101 12 [1,10,4,0,6,0,7,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step268440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268441⟩, True.intro⟩, step268442⟩, True.intro⟩, True.intro⟩, step268443⟩, step268444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112865 : Forces 13 101 11 [1,10,4,0,6,0,7,2,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step180519
  decide +kernel

theorem step112866 : Forces 13 101 11 [1,0,4,10,6,0,7,2,0,0,5,3] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0624e4c831441881cc3162882),(714,p 0x655252812939118c5122082),(477,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step112867 : Forces 13 101 11 [1,0,4,0,6,10,7,2,0,0,5,3] [] Required := by
  refine priced 10002 [(139,p 0x1964c4a0624e2d2614929320831a3082),(139,p 0x1964c4a0624e292612929120831a3082),(1805,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step112868 : Forces 13 101 11 [1,0,4,0,6,0,7,2,10,0,5,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262911c83162882)] ?_
  decide +kernel

theorem step180520 : Forces 13 101 12 [1,0,4,0,6,0,7,2,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step180521 : Forces 13 101 12 [1,11,4,0,6,0,7,2,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step180522 : Forces 13 101 12 [1,0,4,11,6,0,7,2,0,10,5,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step180523 : Forces 13 101 12 [1,0,4,0,6,11,7,2,0,10,5,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step180524 : Forces 13 101 12 [1,0,4,0,6,0,7,2,11,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step112869 : Forces 13 101 11 [1,0,4,0,6,0,7,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step180520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step180521⟩, True.intro⟩, step180522⟩, True.intro⟩, step180523⟩, True.intro⟩, True.intro⟩, step180524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60265 : Forces 13 101 10 [1,0,4,0,6,0,7,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step112864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step112865⟩, True.intro⟩, step112866⟩, True.intro⟩, step112867⟩, True.intro⟩, True.intro⟩, step112868⟩, step112869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28109 : Forces 13 101 9 [1,0,4,0,6,0,7,2,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step60265
  decide +kernel

theorem step12811 : Forces 13 101 8 [1,0,4,0,6,0,7,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28109
  decide +kernel

theorem step12812 : Forces 13 101 8 [1,0,4,0,6,0,0,2,7,0,5,3] [] Required := by
  refine priced 9999 [(89,p 0x326292314832a9262911883162882),(179,p 0x326292314832a92628d1883162882),(89,p 0x32629231482a992628d1883162882),(625,p 0x326292314826990628d1883162882),(89,p 0x4d118c50e1882)] ?_
  decide +kernel

theorem step60266 : Forces 13 101 10 [1,0,4,0,6,0,0,2,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step60267 : Forces 13 101 10 [1,9,4,0,6,0,0,2,0,7,5,3] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step60268 : Forces 13 101 10 [1,0,4,9,6,0,0,2,0,7,5,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step60269 : Forces 13 101 10 [1,0,4,0,6,9,0,2,0,7,5,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step60270 : Forces 13 101 10 [1,0,4,0,6,0,9,2,0,7,5,3] [] Required := by
  refine priced 9999 [(500,p 0xc98940a49c890628d1883162882),(333,p 0xc98940a49c890628d1483122082),(834,p 0x4c94a088c628b10830e1882),(166,p 0x1a318a10840e1882)] ?_
  decide +kernel

theorem step60271 : Forces 13 101 10 [1,0,4,0,6,0,0,2,9,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step28110 : Forces 13 101 9 [1,0,4,0,6,0,0,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step60266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60267⟩, True.intro⟩, step60268⟩, True.intro⟩, step60269⟩, step60270⟩, True.intro⟩, step60271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12813 : Forces 13 101 8 [1,0,4,0,6,0,0,2,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step28110
  decide +kernel

theorem step5870 : Forces 13 101 7 [1,0,4,0,6,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step12807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12808⟩, True.intro⟩, step12809⟩, True.intro⟩, step12810⟩, step12811⟩, True.intro⟩, step12812⟩, step12813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5871 : Forces 13 101 7 [1,0,4,0,0,6,0,2,0,0,5,3] [] Required := by
  refine priced 10000 [(833,p 0x65931282649cc44d1883162882),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step5872 : Forces 13 101 7 [1,0,4,0,0,0,6,2,0,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step5873 : Forces 13 101 7 [1,0,4,0,0,0,0,2,6,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

theorem step5874 : Forces 13 101 7 [1,0,4,0,0,0,0,2,0,6,5,3] [] Required := by
  refine priced 10000 [(833,p 0x32625055144d1883162882),(834,p 0x264a5045134910830e1882)] ?_
  decide +kernel

theorem step2245 : Forces 13 101 6 [1,0,4,0,0,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step5867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5868⟩, True.intro⟩, step5869⟩, step5870⟩, step5871⟩, step5872⟩, True.intro⟩, step5873⟩, step5874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step717 : Forces 13 101 5 [1,0,4,0,0,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step2237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step2238⟩, True.intro⟩, step2239⟩, step2240⟩, step2241⟩, step2242⟩, True.intro⟩, step2243⟩, step2244⟩, step2245⟩, True.intro⟩
  decide +kernel

theorem step2246 : Forces 13 101 6 [1,0,0,4,0,0,0,2,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d34472905962882),(1,p 0x32cb24a504d13c62904922082),(1,p 0x32ca64a5044f34529038e1882)] ?_
  decide +kernel

end Pure13L101
