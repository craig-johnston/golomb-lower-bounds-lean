import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13754 : Forces 13 101 8 [1,0,5,0,0,3,0,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step13755 : Forces 13 101 8 [1,7,5,0,0,3,0,0,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x174d33c73986922106)] ?_
  decide +kernel

theorem step13756 : Forces 13 101 8 [1,0,5,7,0,3,0,0,0,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x6594d320e61e314814a3122082)] ?_
  decide +kernel

theorem step29896 : Forces 13 101 9 [1,0,5,0,7,3,0,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step29897 : Forces 13 101 9 [1,8,5,0,7,3,0,0,0,0,2,4] [] Required := by
  refine priced 50 [(4,p 0x32cb2992730839468c41862083102),(1,p 0x65344f1ce6122106),(1,p 0xca689e39cc),(7,p 0xaa689e39cc),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step29898 : Forces 13 101 9 [1,0,5,8,7,3,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step29899 : Forces 13 101 9 [1,0,5,0,7,3,8,0,0,0,2,4] [] Required := by
  refine priced 10005 [(455,p 0x32cb2520e250612828f1c831a3082),(454,p 0x32ca64a0e210610828d14830e1882),(455,p 0xcaa990838b10830e1882),(454,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step63564 : Forces 13 101 10 [1,0,5,0,7,3,0,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63565 : Forces 13 101 10 [1,9,5,0,7,3,0,8,0,0,2,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step63566 : Forces 13 101 10 [1,0,5,9,7,3,0,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63567 : Forces 13 101 10 [1,0,5,0,7,3,9,8,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63568 : Forces 13 101 10 [1,0,5,0,7,3,0,8,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63569 : Forces 13 101 10 [1,0,5,0,7,3,0,8,0,9,2,4] [] Required := by
  refine priced 10 [(2,p 0xc92941120e60e728d14830e1882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step29900 : Forces 13 101 9 [1,0,5,0,7,3,0,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63565⟩, True.intro⟩, step63566⟩, True.intro⟩, True.intro⟩, step63567⟩, True.intro⟩, step63568⟩, step63569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63570 : Forces 13 101 10 [1,0,5,0,7,3,0,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step63571 : Forces 13 101 10 [1,9,5,0,7,3,0,0,8,0,2,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step63572 : Forces 13 101 10 [1,0,5,9,7,3,0,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step63573 : Forces 13 101 10 [1,0,5,0,7,3,9,0,8,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x19314932520e250612828f1c831a3082),(1334,p 0xc96a493210710830d10830e1882),(666,p 0x21080a1082)] ?_
  decide +kernel

theorem step63574 : Forces 13 101 10 [1,0,5,0,7,3,0,9,8,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63575 : Forces 13 101 10 [1,0,5,0,7,3,0,0,8,9,2,4] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step29901 : Forces 13 101 9 [1,0,5,0,7,3,0,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63571⟩, True.intro⟩, step63572⟩, True.intro⟩, True.intro⟩, step63573⟩, step63574⟩, True.intro⟩, step63575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29902 : Forces 13 101 9 [1,0,5,0,7,3,0,0,0,8,2,4] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step13757 : Forces 13 101 8 [1,0,5,0,7,3,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29897⟩, True.intro⟩, step29898⟩, True.intro⟩, True.intro⟩, step29899⟩, step29900⟩, step29901⟩, step29902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29903 : Forces 13 101 9 [1,0,5,0,0,3,7,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step29904 : Forces 13 101 9 [1,8,5,0,0,3,7,0,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x5d344841c6922106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step29905 : Forces 13 101 9 [1,0,5,8,0,3,7,0,0,0,2,4] [] Required := by
  refine priced 10002 [(1333,p 0x32ca64a0e25061e314818a3122082),(334,p 0x6534c841c420c18a5122082),(500,p 0xb5284210)] ?_
  decide +kernel

theorem step29906 : Forces 13 101 9 [1,0,5,0,8,3,7,0,0,0,2,4] [] Required := by
  refine priced 10001 [(872,p 0x32ca64a0e250610828f1883122082),(282,p 0x19653210710830b10830e1882),(282,p 0x19653210710830910830e1882),(282,p 0x194d3210710830910830e1882),(179,p 0xca6421010840e1882),(334,p 0x1321080a1082)] ?_
  decide +kernel

theorem step29907 : Forces 13 101 9 [1,0,5,0,0,3,7,8,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step63576 : Forces 13 101 10 [1,0,5,0,0,3,7,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step63577 : Forces 13 101 10 [1,9,5,0,0,3,7,0,8,0,2,4] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step63578 : Forces 13 101 10 [1,0,5,9,0,3,7,0,8,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step63579 : Forces 13 101 10 [1,0,5,0,9,3,7,0,8,0,2,4] [] Required := by
  refine priced 9998 [(937,p 0x1931492a4a0e250610828f1883122082),(313,p 0xc98a493210710830b10830e1882),(312,p 0xc96a493210710830910830e1882),(938,p 0xa1082)] ?_
  decide +kernel

theorem step63580 : Forces 13 101 10 [1,0,5,0,0,3,7,9,8,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63581 : Forces 13 101 10 [1,0,5,0,0,3,7,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step29908 : Forces 13 101 9 [1,0,5,0,0,3,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63577⟩, True.intro⟩, step63578⟩, step63579⟩, True.intro⟩, True.intro⟩, step63580⟩, True.intro⟩, step63581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29909 : Forces 13 101 9 [1,0,5,0,0,3,7,0,0,8,2,4] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step13758 : Forces 13 101 8 [1,0,5,0,0,3,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29904⟩, True.intro⟩, step29905⟩, step29906⟩, True.intro⟩, True.intro⟩, step29907⟩, step29908⟩, step29909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29910 : Forces 13 101 9 [1,0,5,0,0,3,0,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step117410 : Forces 13 101 11 [1,8,5,0,0,3,0,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step117411 : Forces 13 101 11 [1,8,5,10,0,3,0,7,0,0,2,4] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a099273111ca40c51862883142),(1905,p 0xca64a50447398314a)] ?_
  decide +kernel

theorem step117412 : Forces 13 101 11 [1,8,5,0,10,3,0,7,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step117413 : Forces 13 101 11 [1,8,5,0,0,3,10,7,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step187243 : Forces 13 101 12 [1,8,5,0,0,3,0,7,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step275366 : Forces 13 101 13 [1,8,5,11,0,3,0,7,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275367 : Forces 13 101 13 [1,8,5,11,12,3,0,7,10,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step275368 : Forces 13 101 13 [1,8,5,11,0,3,12,7,10,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step275369 : Forces 13 101 13 [1,8,5,11,0,3,0,7,10,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step187244 : Forces 13 101 12 [1,8,5,11,0,3,0,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step275366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275367⟩, True.intro⟩, step275368⟩, True.intro⟩, True.intro⟩, step275369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187245 : Forces 13 101 12 [1,8,5,0,11,3,0,7,10,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step187246 : Forces 13 101 12 [1,8,5,0,0,3,11,7,10,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step187247 : Forces 13 101 12 [1,8,5,0,0,3,0,7,10,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step117414 : Forces 13 101 11 [1,8,5,0,0,3,0,7,10,0,2,4] [] Required := by
  refine splitGap ?_ step187243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187244⟩, step187245⟩, True.intro⟩, step187246⟩, True.intro⟩, True.intro⟩, step187247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117415 : Forces 13 101 11 [1,8,5,0,0,3,0,7,0,10,2,4] [] Required := by
  refine priced 10 [(1,p 0xb92941120e61a68841842082102),(1,p 0x2e4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step63582 : Forces 13 101 10 [1,8,5,0,0,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step117410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117411⟩, step117412⟩, True.intro⟩, step117413⟩, True.intro⟩, step117414⟩, step117415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29911 : Forces 13 101 9 [1,8,5,0,0,3,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63582
  decide +kernel

theorem step29912 : Forces 13 101 9 [1,0,5,8,0,3,0,7,0,0,2,4] [] Required := by
  refine priced 10000 [(43,p 0x32c98941324e62241481ca31a3082),(302,p 0x32c98941324e622394818a3122082),(258,p 0x32c96941324e61e314818a3122082),(431,p 0x32c94941320e61e314818a3122082),(604,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step63583 : Forces 13 101 10 [1,0,5,0,8,3,0,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step275370 : Forces 13 101 13 [1,9,5,0,8,3,0,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step275371 : Forces 13 101 13 [1,9,5,12,8,3,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step275372 : Forces 13 101 13 [1,9,5,0,8,3,12,7,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step361162 : Forces 13 101 14 [1,9,5,0,8,3,0,7,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361163 : Forces 13 101 14 [1,9,5,13,8,3,0,7,12,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step361164 : Forces 13 101 14 [1,9,5,0,8,3,13,7,12,0,2,4] [] Required := by
  refine priced 4999 [(263,p 0xc98a48c52078e41862083102),(1316,p 0xb5282108)] ?_
  decide +kernel

theorem step361165 : Forces 13 101 14 [1,9,5,0,8,3,0,7,12,13,2,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step275373 : Forces 13 101 13 [1,9,5,0,8,3,0,7,12,0,2,4] [] Required := by
  refine splitGap ?_ step361162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361163⟩, True.intro⟩, True.intro⟩, step361164⟩, True.intro⟩, True.intro⟩, step361165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275374 : Forces 13 101 13 [1,9,5,0,8,3,0,7,0,12,2,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step187248 : Forces 13 101 12 [1,9,5,0,8,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275371⟩, True.intro⟩, True.intro⟩, step275372⟩, True.intro⟩, step275373⟩, step275374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117416 : Forces 13 101 11 [1,9,5,0,8,3,0,7,0,0,2,4] [] Required := by
  refine advance 4 6 ?_ step187248
  decide +kernel

theorem step63584 : Forces 13 101 10 [1,9,5,0,8,3,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117416
  decide +kernel

theorem step63585 : Forces 13 101 10 [1,0,5,9,8,3,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63586 : Forces 13 101 10 [1,0,5,0,8,3,9,7,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63587 : Forces 13 101 10 [1,0,5,0,8,3,0,7,9,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63588 : Forces 13 101 10 [1,0,5,0,8,3,0,7,0,9,2,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29913 : Forces 13 101 9 [1,0,5,0,8,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63584⟩, True.intro⟩, step63585⟩, True.intro⟩, True.intro⟩, step63586⟩, True.intro⟩, step63587⟩, step63588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29914 : Forces 13 101 9 [1,0,5,0,0,3,8,7,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step29915 : Forces 13 101 9 [1,0,5,0,0,3,0,7,8,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step29916 : Forces 13 101 9 [1,0,5,0,0,3,0,7,0,8,2,4] [] Required := by
  refine priced 10001 [(1000,p 0x1931282641cc44d1883122082),(667,p 0x25292241cc34910830e1882),(333,p 0x94a439ce34910830e1882)] ?_
  decide +kernel

theorem step13759 : Forces 13 101 8 [1,0,5,0,0,3,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29911⟩, True.intro⟩, step29912⟩, step29913⟩, True.intro⟩, step29914⟩, True.intro⟩, step29915⟩, step29916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29917 : Forces 13 101 9 [1,0,5,0,0,3,0,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step117417 : Forces 13 101 11 [1,8,5,0,0,3,0,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step117418 : Forces 13 101 11 [1,8,5,10,0,3,0,0,7,0,2,4] [] Required := by
  refine priced 10002 [(833,p 0x64c5249a649cc3c62903146),(417,p 0x64c5249a641cc3c62902946),(417,p 0x3262924d120e61a3148)] ?_
  decide +kernel

theorem step117419 : Forces 13 101 11 [1,8,5,0,10,3,0,0,7,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step117420 : Forces 13 101 11 [1,8,5,0,0,3,10,0,7,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step187249 : Forces 13 101 12 [1,8,5,0,0,3,0,10,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step187250 : Forces 13 101 12 [1,8,5,11,0,3,0,10,7,0,2,4] [] Required := by
  refine priced 10003 [(476,p 0x32629231482649cc3c62903146),(953,p 0x1931492649cc3c62903146)] ?_
  decide +kernel

theorem step187251 : Forces 13 101 12 [1,8,5,0,11,3,0,10,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step187252 : Forces 13 101 12 [1,8,5,0,0,3,11,10,7,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step187253 : Forces 13 101 12 [1,8,5,0,0,3,0,10,7,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step117421 : Forces 13 101 11 [1,8,5,0,0,3,0,10,7,0,2,4] [] Required := by
  refine splitGap ?_ step187249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187250⟩, step187251⟩, True.intro⟩, step187252⟩, True.intro⟩, True.intro⟩, step187253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117422 : Forces 13 101 11 [1,8,5,0,0,3,0,0,7,10,2,4] [] Required := by
  refine priced 10000 [(227,p 0x5d320e61e68c41842082102),(682,p 0x4d320e61e68841842082102),(227,p 0x4d11ce61a68841842082102),(1137,p 0x4d11ce61a2908),(227,p 0x4cf1ce61a2908)] ?_
  decide +kernel

theorem step63589 : Forces 13 101 10 [1,8,5,0,0,3,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117418⟩, step117419⟩, True.intro⟩, step117420⟩, step117421⟩, True.intro⟩, step117422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29918 : Forces 13 101 9 [1,8,5,0,0,3,0,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63589
  decide +kernel

theorem step29919 : Forces 13 101 9 [1,0,5,8,0,3,0,0,7,0,2,4] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step63590 : Forces 13 101 10 [1,0,5,0,8,3,0,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step275375 : Forces 13 101 13 [1,9,5,0,8,3,0,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step275376 : Forces 13 101 13 [1,9,5,12,8,3,0,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step275377 : Forces 13 101 13 [1,9,5,0,8,3,12,0,7,0,2,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step361166 : Forces 13 101 14 [1,9,5,0,8,3,0,12,7,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361167 : Forces 13 101 14 [1,9,5,13,8,3,0,12,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449480 : Forces 13 101 18 [1,9,5,0,8,3,13,12,7,0,2,4] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449481 : Forces 13 101 18 [1,9,5,17,8,3,13,12,7,0,2,4] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step449482 : Forces 13 101 18 [1,9,5,0,8,3,13,12,7,17,2,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step445427 : Forces 13 101 17 [1,9,5,0,8,3,13,12,7,0,2,4] [] Required := by
  refine splitGap ?_ step449480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434808 : Forces 13 101 16 [1,9,5,0,8,3,13,12,7,0,2,4] [] Required := by
  refine advance 5 7 ?_ step445427
  decide +kernel

theorem step410002 : Forces 13 101 15 [1,9,5,0,8,3,13,12,7,0,2,4] [] Required := by
  refine advance 0 3 ?_ step434808
  decide +kernel

theorem step361168 : Forces 13 101 14 [1,9,5,0,8,3,13,12,7,0,2,4] [] Required := by
  refine advance 1 3 ?_ step410002
  decide +kernel

theorem step361169 : Forces 13 101 14 [1,9,5,0,8,3,0,12,7,13,2,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step275378 : Forces 13 101 13 [1,9,5,0,8,3,0,12,7,0,2,4] [] Required := by
  refine splitGap ?_ step361166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361167⟩, True.intro⟩, True.intro⟩, step361168⟩, True.intro⟩, True.intro⟩, step361169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275379 : Forces 13 101 13 [1,9,5,0,8,3,0,0,7,12,2,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step187254 : Forces 13 101 12 [1,9,5,0,8,3,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275376⟩, True.intro⟩, True.intro⟩, step275377⟩, step275378⟩, True.intro⟩, step275379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117423 : Forces 13 101 11 [1,9,5,0,8,3,0,0,7,0,2,4] [] Required := by
  refine advance 4 6 ?_ step187254
  decide +kernel

theorem step63591 : Forces 13 101 10 [1,9,5,0,8,3,0,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117423
  decide +kernel

theorem step63592 : Forces 13 101 10 [1,0,5,9,8,3,0,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step117424 : Forces 13 101 11 [1,0,5,0,8,3,9,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step117425 : Forces 13 101 11 [1,10,5,0,8,3,9,0,7,0,2,4] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step117426 : Forces 13 101 11 [1,0,5,10,8,3,9,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step117427 : Forces 13 101 11 [1,0,5,0,8,3,9,10,7,0,2,4] [] Required := by
  refine priced 10001 [(143,p 0x326292314816a38f18831a3082),(286,p 0x19314918a40f18831a3082),(142,p 0x19314918a40f1883162882),(572,p 0x19314916a40d14830e1882)] ?_
  decide +kernel

theorem step117428 : Forces 13 101 11 [1,0,5,0,8,3,9,0,7,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63593 : Forces 13 101 10 [1,0,5,0,8,3,9,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117425⟩, True.intro⟩, step117426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117427⟩, True.intro⟩, step117428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63594 : Forces 13 101 10 [1,0,5,0,8,3,0,9,7,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step63595 : Forces 13 101 10 [1,0,5,0,8,3,0,0,7,9,2,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29920 : Forces 13 101 9 [1,0,5,0,8,3,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63591⟩, True.intro⟩, step63592⟩, True.intro⟩, True.intro⟩, step63593⟩, step63594⟩, True.intro⟩, step63595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63596 : Forces 13 101 10 [1,0,5,0,0,3,8,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step275380 : Forces 13 101 13 [1,9,5,0,0,3,8,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step275381 : Forces 13 101 13 [1,9,5,12,0,3,8,0,7,0,2,4] [] Required := by
  refine priced 10003 [(417,p 0x3262924c941c4a0c4472903146),(1250,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step275382 : Forces 13 101 13 [1,9,5,0,12,3,8,0,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step361170 : Forces 13 101 14 [1,9,5,0,0,3,8,12,7,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step361171 : Forces 13 101 14 [1,9,5,13,0,3,8,12,7,0,2,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step449483 : Forces 13 101 18 [1,9,5,0,13,3,8,12,7,0,2,4] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449484 : Forces 13 101 18 [1,9,5,17,13,3,8,12,7,0,2,4] [] Required := by
  refine collision 3 5 5 9 30 ?_
  decide +kernel

theorem step449485 : Forces 13 101 18 [1,9,5,0,13,3,8,12,7,17,2,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step445428 : Forces 13 101 17 [1,9,5,0,13,3,8,12,7,0,2,4] [] Required := by
  refine splitGap ?_ step449483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434809 : Forces 13 101 16 [1,9,5,0,13,3,8,12,7,0,2,4] [] Required := by
  refine advance 4 6 ?_ step445428
  decide +kernel

theorem step410003 : Forces 13 101 15 [1,9,5,0,13,3,8,12,7,0,2,4] [] Required := by
  refine advance 0 3 ?_ step434809
  decide +kernel

theorem step361172 : Forces 13 101 14 [1,9,5,0,13,3,8,12,7,0,2,4] [] Required := by
  refine advance 1 3 ?_ step410003
  decide +kernel

theorem step361173 : Forces 13 101 14 [1,9,5,0,0,3,8,12,7,13,2,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step275383 : Forces 13 101 13 [1,9,5,0,0,3,8,12,7,0,2,4] [] Required := by
  refine splitGap ?_ step361170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361171⟩, step361172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275384 : Forces 13 101 13 [1,9,5,0,0,3,8,0,7,12,2,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step187255 : Forces 13 101 12 [1,9,5,0,0,3,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275381⟩, step275382⟩, True.intro⟩, True.intro⟩, step275383⟩, True.intro⟩, step275384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117429 : Forces 13 101 11 [1,9,5,0,0,3,8,0,7,0,2,4] [] Required := by
  refine advance 5 7 ?_ step187255
  decide +kernel

theorem step63597 : Forces 13 101 10 [1,9,5,0,0,3,8,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117429
  decide +kernel

theorem step63598 : Forces 13 101 10 [1,0,5,9,0,3,8,0,7,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step63599 : Forces 13 101 10 [1,0,5,0,9,3,8,0,7,0,2,4] [] Required := by
  refine priced 9998 [(937,p 0x1931492a4a0e250610828f1883122082),(313,p 0xc98a493210710830b10830e1882),(312,p 0xc96a493210710830910830e1882),(938,p 0xa1082)] ?_
  decide +kernel

theorem step63600 : Forces 13 101 10 [1,0,5,0,0,3,8,9,7,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63601 : Forces 13 101 10 [1,0,5,0,0,3,8,0,7,9,2,4] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step29921 : Forces 13 101 9 [1,0,5,0,0,3,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63597⟩, True.intro⟩, step63598⟩, step63599⟩, True.intro⟩, True.intro⟩, step63600⟩, True.intro⟩, step63601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29922 : Forces 13 101 9 [1,0,5,0,0,3,0,8,7,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step29923 : Forces 13 101 9 [1,0,5,0,0,3,0,0,7,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13760 : Forces 13 101 8 [1,0,5,0,0,3,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step29917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29918⟩, True.intro⟩, step29919⟩, step29920⟩, True.intro⟩, step29921⟩, step29922⟩, True.intro⟩, step29923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13761 : Forces 13 101 8 [1,0,5,0,0,3,0,0,0,7,2,4] [] Required := by
  refine priced 10 [(1,p 0x32ba641cc44d1883122082),(1,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6578 : Forces 13 101 7 [1,0,5,0,0,3,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13755⟩, True.intro⟩, step13756⟩, step13757⟩, True.intro⟩, step13758⟩, step13759⟩, step13760⟩, step13761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2653 : Forces 13 101 6 [1,0,5,0,0,3,0,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6578
  decide +kernel

theorem step13762 : Forces 13 101 8 [1,0,0,5,0,3,0,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

end Pure13L101
