import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97032 : Forces 13 101 10 [3,1,0,0,8,0,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97033 : Forces 13 101 10 [3,1,9,0,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a523c63182108)] ?_
  decide +kernel

theorem step162540 : Forces 13 101 11 [3,1,0,9,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step162541 : Forces 13 101 11 [3,1,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step248611 : Forces 13 101 12 [3,1,0,9,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step248612 : Forces 13 101 12 [3,1,11,9,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step248613 : Forces 13 101 12 [3,1,0,9,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step248614 : Forces 13 101 12 [3,1,0,9,8,10,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step248615 : Forces 13 101 12 [3,1,0,9,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162542 : Forces 13 101 11 [3,1,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248613⟩, True.intro⟩, step248614⟩, step248615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248616 : Forces 13 101 12 [3,1,0,9,8,0,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248617 : Forces 13 101 12 [3,1,11,9,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e4473143188)] ?_
  decide +kernel

theorem step345561 : Forces 13 101 13 [3,1,0,9,8,11,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345562 : Forces 13 101 13 [3,1,12,9,8,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step345563 : Forces 13 101 13 [3,1,0,9,8,11,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345564 : Forces 13 101 13 [3,1,0,9,8,11,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248618 : Forces 13 101 12 [3,1,0,9,8,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345563⟩, step345564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248619 : Forces 13 101 12 [3,1,0,9,8,0,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step248620 : Forces 13 101 12 [3,1,0,9,8,0,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162543 : Forces 13 101 11 [3,1,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248617⟩, True.intro⟩, True.intro⟩, step248618⟩, True.intro⟩, True.intro⟩, step248619⟩, step248620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248621 : Forces 13 101 12 [3,1,0,9,8,0,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248622 : Forces 13 101 12 [3,1,11,9,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step345565 : Forces 13 101 13 [3,1,0,9,8,11,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345566 : Forces 13 101 13 [3,1,12,9,8,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345567 : Forces 13 101 13 [3,1,0,9,8,11,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345568 : Forces 13 101 13 [3,1,0,9,8,11,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248623 : Forces 13 101 12 [3,1,0,9,8,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345567⟩, True.intro⟩, True.intro⟩, step345568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248624 : Forces 13 101 12 [3,1,0,9,8,0,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step248625 : Forces 13 101 12 [3,1,0,9,8,0,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162544 : Forces 13 101 11 [3,1,0,9,8,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248622⟩, True.intro⟩, True.intro⟩, step248623⟩, step248624⟩, True.intro⟩, True.intro⟩, step248625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162545 : Forces 13 101 11 [3,1,0,9,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step97034 : Forces 13 101 10 [3,1,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162541⟩, True.intro⟩, True.intro⟩, step162542⟩, step162543⟩, True.intro⟩, step162544⟩, step162545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162546 : Forces 13 101 11 [3,1,0,0,8,9,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step345569 : Forces 13 101 13 [3,1,10,0,8,9,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step402220 : Forces 13 101 14 [3,1,10,12,8,9,0,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step402221 : Forces 13 101 14 [3,1,10,12,8,9,13,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step444113 : Forces 13 101 16 [3,1,10,12,8,9,0,6,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444114 : Forces 13 101 16 [3,1,10,12,8,9,15,6,13,0,5,2] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step444115 : Forces 13 101 16 [3,1,10,12,8,9,0,6,13,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431331 : Forces 13 101 15 [3,1,10,12,8,9,0,6,13,0,5,2] [] Required := by
  refine splitGap ?_ step444113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444114⟩, True.intro⟩, True.intro⟩, step444115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402222 : Forces 13 101 14 [3,1,10,12,8,9,0,6,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431331
  decide +kernel

theorem step402223 : Forces 13 101 14 [3,1,10,12,8,9,0,6,0,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345570 : Forces 13 101 13 [3,1,10,12,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step402220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402221⟩, True.intro⟩, step402222⟩, step402223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402224 : Forces 13 101 14 [3,1,10,0,8,9,12,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step402225 : Forces 13 101 14 [3,1,10,13,8,9,12,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step444116 : Forces 13 101 16 [3,1,10,0,8,9,12,6,13,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444117 : Forces 13 101 16 [3,1,10,15,8,9,12,6,13,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step444118 : Forces 13 101 16 [3,1,10,0,8,9,12,6,13,15,5,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step431332 : Forces 13 101 15 [3,1,10,0,8,9,12,6,13,0,5,2] [] Required := by
  refine splitGap ?_ step444116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402226 : Forces 13 101 14 [3,1,10,0,8,9,12,6,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431332
  decide +kernel

theorem step402227 : Forces 13 101 14 [3,1,10,0,8,9,12,6,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step345571 : Forces 13 101 13 [3,1,10,0,8,9,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step402224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402226⟩, step402227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402228 : Forces 13 101 14 [3,1,10,0,8,9,0,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step444119 : Forces 13 101 16 [3,1,10,13,8,9,0,6,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444120 : Forces 13 101 16 [3,1,10,13,8,9,15,6,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step444121 : Forces 13 101 16 [3,1,10,13,8,9,0,6,12,15,5,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step431333 : Forces 13 101 15 [3,1,10,13,8,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step444119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444120⟩, True.intro⟩, True.intro⟩, step444121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402229 : Forces 13 101 14 [3,1,10,13,8,9,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431333
  decide +kernel

theorem step444122 : Forces 13 101 16 [3,1,10,0,8,9,13,6,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449105 : Forces 13 101 17 [3,1,10,15,8,9,13,6,12,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449106 : Forces 13 101 17 [3,1,10,15,8,9,13,6,12,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step444123 : Forces 13 101 16 [3,1,10,15,8,9,13,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step449105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444124 : Forces 13 101 16 [3,1,10,0,8,9,13,6,12,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step431334 : Forces 13 101 15 [3,1,10,0,8,9,13,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step444122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402230 : Forces 13 101 14 [3,1,10,0,8,9,13,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431334
  decide +kernel

theorem step402231 : Forces 13 101 14 [3,1,10,0,8,9,0,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step345572 : Forces 13 101 13 [3,1,10,0,8,9,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step402228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402229⟩, True.intro⟩, True.intro⟩, step402230⟩, True.intro⟩, True.intro⟩, step402231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345573 : Forces 13 101 13 [3,1,10,0,8,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248626 : Forces 13 101 12 [3,1,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step345570⟩, True.intro⟩, True.intro⟩, step345571⟩, True.intro⟩, step345572⟩, step345573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162547 : Forces 13 101 11 [3,1,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step248626
  decide +kernel

theorem step248627 : Forces 13 101 12 [3,1,0,10,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step248628 : Forces 13 101 12 [3,1,11,10,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step248629 : Forces 13 101 12 [3,1,0,10,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step248630 : Forces 13 101 12 [3,1,0,10,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step248631 : Forces 13 101 12 [3,1,0,10,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162548 : Forces 13 101 11 [3,1,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248629⟩, True.intro⟩, step248630⟩, step248631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248632 : Forces 13 101 12 [3,1,0,0,8,9,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step402232 : Forces 13 101 14 [3,1,11,0,8,9,10,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step402233 : Forces 13 101 14 [3,1,11,13,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step402234 : Forces 13 101 14 [3,1,11,0,8,9,10,6,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step402235 : Forces 13 101 14 [3,1,11,0,8,9,10,6,0,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step345574 : Forces 13 101 13 [3,1,11,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step402232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402234⟩, step402235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248633 : Forces 13 101 12 [3,1,11,0,8,9,10,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345574
  decide +kernel

theorem step248634 : Forces 13 101 12 [3,1,0,11,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step248635 : Forces 13 101 12 [3,1,0,0,8,9,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step248636 : Forces 13 101 12 [3,1,0,0,8,9,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162549 : Forces 13 101 11 [3,1,0,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248633⟩, step248634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248635⟩, step248636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248637 : Forces 13 101 12 [3,1,0,0,8,9,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step402236 : Forces 13 101 14 [3,1,11,0,8,9,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431335 : Forces 13 101 15 [3,1,11,13,8,9,0,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431336 : Forces 13 101 15 [3,1,11,13,8,9,14,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431337 : Forces 13 101 15 [3,1,11,13,8,9,0,6,10,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402237 : Forces 13 101 14 [3,1,11,13,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step431335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431336⟩, True.intro⟩, True.intro⟩, step431337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431338 : Forces 13 101 15 [3,1,11,0,8,9,13,6,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431339 : Forces 13 101 15 [3,1,11,14,8,9,13,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step431340 : Forces 13 101 15 [3,1,11,0,8,9,13,6,10,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step402238 : Forces 13 101 14 [3,1,11,0,8,9,13,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step431338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402239 : Forces 13 101 14 [3,1,11,0,8,9,0,6,10,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step345575 : Forces 13 101 13 [3,1,11,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402237⟩, True.intro⟩, True.intro⟩, step402238⟩, True.intro⟩, True.intro⟩, step402239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248638 : Forces 13 101 12 [3,1,11,0,8,9,0,6,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step345575
  decide +kernel

theorem step345576 : Forces 13 101 13 [3,1,0,11,8,9,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step345577 : Forces 13 101 13 [3,1,12,11,8,9,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345578 : Forces 13 101 13 [3,1,0,11,8,9,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step345579 : Forces 13 101 13 [3,1,0,11,8,9,0,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248639 : Forces 13 101 12 [3,1,0,11,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345578⟩, True.intro⟩, True.intro⟩, step345579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248640 : Forces 13 101 12 [3,1,0,0,8,9,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step248641 : Forces 13 101 12 [3,1,0,0,8,9,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162550 : Forces 13 101 11 [3,1,0,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248638⟩, step248639⟩, True.intro⟩, True.intro⟩, step248640⟩, True.intro⟩, True.intro⟩, step248641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162551 : Forces 13 101 11 [3,1,0,0,8,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step97035 : Forces 13 101 10 [3,1,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162547⟩, step162548⟩, True.intro⟩, True.intro⟩, step162549⟩, True.intro⟩, step162550⟩, step162551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162552 : Forces 13 101 11 [3,1,0,0,8,0,9,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step162553 : Forces 13 101 11 [3,1,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step248642 : Forces 13 101 12 [3,1,0,10,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step248643 : Forces 13 101 12 [3,1,11,10,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345580 : Forces 13 101 13 [3,1,0,10,8,11,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step345581 : Forces 13 101 13 [3,1,12,10,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step345582 : Forces 13 101 13 [3,1,0,10,8,11,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step345583 : Forces 13 101 13 [3,1,0,10,8,11,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248644 : Forces 13 101 12 [3,1,0,10,8,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step345580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345582⟩, step345583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345584 : Forces 13 101 13 [3,1,0,10,8,0,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345585 : Forces 13 101 13 [3,1,12,10,8,0,9,6,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step402240 : Forces 13 101 14 [3,1,0,10,8,12,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402241 : Forces 13 101 14 [3,1,13,10,8,12,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402242 : Forces 13 101 14 [3,1,0,10,8,12,9,6,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345586 : Forces 13 101 13 [3,1,0,10,8,12,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345587 : Forces 13 101 13 [3,1,0,10,8,0,9,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248645 : Forces 13 101 12 [3,1,0,10,8,0,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345585⟩, True.intro⟩, True.intro⟩, step345586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248646 : Forces 13 101 12 [3,1,0,10,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162554 : Forces 13 101 11 [3,1,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248643⟩, True.intro⟩, True.intro⟩, step248644⟩, True.intro⟩, True.intro⟩, step248645⟩, step248646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248647 : Forces 13 101 12 [3,1,0,0,8,10,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step248648 : Forces 13 101 12 [3,1,11,0,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step248649 : Forces 13 101 12 [3,1,0,11,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step345588 : Forces 13 101 13 [3,1,0,0,8,10,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345589 : Forces 13 101 13 [3,1,12,0,8,10,9,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step402243 : Forces 13 101 14 [3,1,0,12,8,10,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402244 : Forces 13 101 14 [3,1,13,12,8,10,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402245 : Forces 13 101 14 [3,1,0,12,8,10,9,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345590 : Forces 13 101 13 [3,1,0,12,8,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step402243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345591 : Forces 13 101 13 [3,1,0,0,8,10,9,6,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step248650 : Forces 13 101 12 [3,1,0,0,8,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step345588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345589⟩, step345590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248651 : Forces 13 101 12 [3,1,0,0,8,10,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162555 : Forces 13 101 11 [3,1,0,0,8,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step248647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248648⟩, step248649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248650⟩, step248651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248652 : Forces 13 101 12 [3,1,0,0,8,0,9,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248653 : Forces 13 101 12 [3,1,11,0,8,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step345592 : Forces 13 101 13 [3,1,0,11,8,0,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345593 : Forces 13 101 13 [3,1,12,11,8,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402246 : Forces 13 101 14 [3,1,0,11,8,12,9,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402247 : Forces 13 101 14 [3,1,13,11,8,12,9,6,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step402248 : Forces 13 101 14 [3,1,0,11,8,12,9,6,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345594 : Forces 13 101 13 [3,1,0,11,8,12,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step402246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345595 : Forces 13 101 13 [3,1,0,11,8,0,9,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248654 : Forces 13 101 12 [3,1,0,11,8,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345593⟩, True.intro⟩, True.intro⟩, step345594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345596 : Forces 13 101 13 [3,1,0,0,8,11,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345597 : Forces 13 101 13 [3,1,12,0,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step345598 : Forces 13 101 13 [3,1,0,12,8,11,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step345599 : Forces 13 101 13 [3,1,0,0,8,11,9,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248655 : Forces 13 101 12 [3,1,0,0,8,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step345596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345597⟩, step345598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248656 : Forces 13 101 12 [3,1,0,0,8,0,9,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162556 : Forces 13 101 11 [3,1,0,0,8,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step248652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248653⟩, step248654⟩, True.intro⟩, step248655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162557 : Forces 13 101 11 [3,1,0,0,8,0,9,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step97036 : Forces 13 101 10 [3,1,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step162552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162553⟩, step162554⟩, True.intro⟩, step162555⟩, True.intro⟩, True.intro⟩, step162556⟩, step162557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162558 : Forces 13 101 11 [3,1,0,0,8,0,0,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step162559 : Forces 13 101 11 [3,1,10,0,8,0,0,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step248657 : Forces 13 101 12 [3,1,0,10,8,0,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step248658 : Forces 13 101 12 [3,1,11,10,8,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345600 : Forces 13 101 13 [3,1,0,10,8,11,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step431341 : Forces 13 101 15 [3,1,12,10,8,11,0,6,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431342 : Forces 13 101 15 [3,1,12,10,8,11,14,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431343 : Forces 13 101 15 [3,1,12,10,8,11,0,6,9,14,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step402249 : Forces 13 101 14 [3,1,12,10,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step431341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431342⟩, True.intro⟩, True.intro⟩, step431343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345601 : Forces 13 101 13 [3,1,12,10,8,11,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402249
  decide +kernel

theorem step345602 : Forces 13 101 13 [3,1,0,10,8,11,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step345603 : Forces 13 101 13 [3,1,0,10,8,11,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248659 : Forces 13 101 12 [3,1,0,10,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345602⟩, True.intro⟩, True.intro⟩, step345603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345604 : Forces 13 101 13 [3,1,0,10,8,0,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345605 : Forces 13 101 13 [3,1,12,10,8,0,11,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step402250 : Forces 13 101 14 [3,1,0,10,8,12,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402251 : Forces 13 101 14 [3,1,13,10,8,12,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step402252 : Forces 13 101 14 [3,1,0,10,8,12,11,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345606 : Forces 13 101 13 [3,1,0,10,8,12,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345607 : Forces 13 101 13 [3,1,0,10,8,0,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248660 : Forces 13 101 12 [3,1,0,10,8,0,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345605⟩, True.intro⟩, True.intro⟩, step345606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248661 : Forces 13 101 12 [3,1,0,10,8,0,0,6,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162560 : Forces 13 101 11 [3,1,0,10,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248658⟩, True.intro⟩, True.intro⟩, step248659⟩, step248660⟩, True.intro⟩, True.intro⟩, step248661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248662 : Forces 13 101 12 [3,1,0,0,8,10,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step248663 : Forces 13 101 12 [3,1,11,0,8,10,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345608 : Forces 13 101 13 [3,1,0,11,8,10,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step431344 : Forces 13 101 15 [3,1,12,11,8,10,0,6,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431345 : Forces 13 101 15 [3,1,12,11,8,10,14,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431346 : Forces 13 101 15 [3,1,12,11,8,10,0,6,9,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step402253 : Forces 13 101 14 [3,1,12,11,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step431344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431345⟩, True.intro⟩, True.intro⟩, step431346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345609 : Forces 13 101 13 [3,1,12,11,8,10,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402253
  decide +kernel

theorem step345610 : Forces 13 101 13 [3,1,0,11,8,10,12,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345611 : Forces 13 101 13 [3,1,0,11,8,10,0,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248664 : Forces 13 101 12 [3,1,0,11,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345610⟩, True.intro⟩, True.intro⟩, step345611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345612 : Forces 13 101 13 [3,1,0,0,8,10,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431347 : Forces 13 101 15 [3,1,12,0,8,10,11,6,9,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431348 : Forces 13 101 15 [3,1,12,14,8,10,11,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step431349 : Forces 13 101 15 [3,1,12,0,8,10,11,6,9,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step402254 : Forces 13 101 14 [3,1,12,0,8,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step431347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345613 : Forces 13 101 13 [3,1,12,0,8,10,11,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402254
  decide +kernel

theorem step402255 : Forces 13 101 14 [3,1,0,12,8,10,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402256 : Forces 13 101 14 [3,1,13,12,8,10,11,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step402257 : Forces 13 101 14 [3,1,0,12,8,10,11,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345614 : Forces 13 101 13 [3,1,0,12,8,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345615 : Forces 13 101 13 [3,1,0,0,8,10,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step248665 : Forces 13 101 12 [3,1,0,0,8,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345613⟩, step345614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248666 : Forces 13 101 12 [3,1,0,0,8,10,0,6,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162561 : Forces 13 101 11 [3,1,0,0,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248663⟩, step248664⟩, True.intro⟩, True.intro⟩, step248665⟩, True.intro⟩, True.intro⟩, step248666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248667 : Forces 13 101 12 [3,1,0,0,8,0,10,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step248668 : Forces 13 101 12 [3,1,11,0,8,0,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step345616 : Forces 13 101 13 [3,1,0,11,8,0,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step345617 : Forces 13 101 13 [3,1,12,11,8,0,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402258 : Forces 13 101 14 [3,1,0,11,8,12,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402259 : Forces 13 101 14 [3,1,13,11,8,12,10,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step402260 : Forces 13 101 14 [3,1,0,11,8,12,10,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step345618 : Forces 13 101 13 [3,1,0,11,8,12,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345619 : Forces 13 101 13 [3,1,0,11,8,0,10,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248669 : Forces 13 101 12 [3,1,0,11,8,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345617⟩, True.intro⟩, True.intro⟩, step345618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345620 : Forces 13 101 13 [3,1,0,0,8,11,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step345621 : Forces 13 101 13 [3,1,12,0,8,11,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step402261 : Forces 13 101 14 [3,1,0,12,8,11,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402262 : Forces 13 101 14 [3,1,13,12,8,11,10,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step402263 : Forces 13 101 14 [3,1,0,12,8,11,10,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step345622 : Forces 13 101 13 [3,1,0,12,8,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step402261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345623 : Forces 13 101 13 [3,1,0,0,8,11,10,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step248670 : Forces 13 101 12 [3,1,0,0,8,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step345620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345621⟩, step345622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248671 : Forces 13 101 12 [3,1,0,0,8,0,10,6,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step162562 : Forces 13 101 11 [3,1,0,0,8,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step248667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248668⟩, step248669⟩, True.intro⟩, step248670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162563 : Forces 13 101 11 [3,1,0,0,8,0,0,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step97037 : Forces 13 101 10 [3,1,0,0,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step162558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162559⟩, step162560⟩, True.intro⟩, step162561⟩, step162562⟩, True.intro⟩, True.intro⟩, step162563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162564 : Forces 13 101 11 [3,1,0,0,8,0,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step162565 : Forces 13 101 11 [3,1,10,0,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248672 : Forces 13 101 12 [3,1,0,10,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step248673 : Forces 13 101 12 [3,1,11,10,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 16 [(1,p 0xc9894113c63143188),(4,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step345624 : Forces 13 101 13 [3,1,0,10,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345625 : Forces 13 101 13 [3,1,12,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345626 : Forces 13 101 13 [3,1,0,10,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step345627 : Forces 13 101 13 [3,1,0,10,8,11,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step248674 : Forces 13 101 12 [3,1,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345626⟩, True.intro⟩, step345627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345628 : Forces 13 101 13 [3,1,0,10,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step345629 : Forces 13 101 13 [3,1,12,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402264 : Forces 13 101 14 [3,1,0,10,8,12,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402265 : Forces 13 101 14 [3,1,13,10,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402266 : Forces 13 101 14 [3,1,0,10,8,12,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step345630 : Forces 13 101 13 [3,1,0,10,8,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345631 : Forces 13 101 13 [3,1,0,10,8,0,11,6,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step248675 : Forces 13 101 12 [3,1,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345629⟩, True.intro⟩, True.intro⟩, step345630⟩, True.intro⟩, True.intro⟩, step345631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345632 : Forces 13 101 13 [3,1,0,10,8,0,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step345633 : Forces 13 101 13 [3,1,12,10,8,0,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345634 : Forces 13 101 13 [3,1,0,10,8,12,0,6,11,9,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step345635 : Forces 13 101 13 [3,1,0,10,8,0,12,6,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step248676 : Forces 13 101 12 [3,1,0,10,8,0,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step345632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345633⟩, True.intro⟩, True.intro⟩, step345634⟩, step345635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162566 : Forces 13 101 11 [3,1,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step248672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248673⟩, True.intro⟩, True.intro⟩, step248674⟩, step248675⟩, True.intro⟩, step248676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248677 : Forces 13 101 12 [3,1,0,0,8,10,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step248678 : Forces 13 101 12 [3,1,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x264a504473982908),(1,p 0x992940739c2908)] ?_
  decide +kernel

theorem step345636 : Forces 13 101 13 [3,1,0,11,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step345637 : Forces 13 101 13 [3,1,12,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345638 : Forces 13 101 13 [3,1,0,11,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step345639 : Forces 13 101 13 [3,1,0,11,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step248679 : Forces 13 101 12 [3,1,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345638⟩, True.intro⟩, step345639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345640 : Forces 13 101 13 [3,1,0,0,8,10,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step345641 : Forces 13 101 13 [3,1,12,0,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402267 : Forces 13 101 14 [3,1,0,12,8,10,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402268 : Forces 13 101 14 [3,1,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402269 : Forces 13 101 14 [3,1,0,12,8,10,11,6,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step345642 : Forces 13 101 13 [3,1,0,12,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step402267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345643 : Forces 13 101 13 [3,1,0,0,8,10,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step248680 : Forces 13 101 12 [3,1,0,0,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step345640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345641⟩, step345642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step345643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step345644 : Forces 13 101 13 [3,1,0,0,8,10,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step345645 : Forces 13 101 13 [3,1,12,0,8,10,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step345646 : Forces 13 101 13 [3,1,0,12,8,10,0,6,11,9,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step345647 : Forces 13 101 13 [3,1,0,0,8,10,12,6,11,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step248681 : Forces 13 101 12 [3,1,0,0,8,10,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step345644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step345645⟩, step345646⟩, True.intro⟩, True.intro⟩, step345647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162567 : Forces 13 101 11 [3,1,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step248677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248678⟩, step248679⟩, True.intro⟩, True.intro⟩, step248680⟩, True.intro⟩, step248681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162568 : Forces 13 101 11 [3,1,0,0,8,0,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step162569 : Forces 13 101 11 [3,1,0,0,8,0,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step97038 : Forces 13 101 10 [3,1,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step162564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162565⟩, step162566⟩, True.intro⟩, step162567⟩, step162568⟩, True.intro⟩, step162569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47226 : Forces 13 101 9 [3,1,0,0,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step97032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97033⟩, step97034⟩, True.intro⟩, step97035⟩, step97036⟩, True.intro⟩, step97037⟩, step97038⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
