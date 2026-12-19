import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12720 : Forces 14 118 10 [1,5,0,0,0,0,0,2,0,0,8,4,3] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step12721 : Forces 14 118 10 [1,5,9,0,0,0,0,2,0,0,8,4,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step23875 : Forces 14 118 11 [1,5,0,9,0,0,0,2,0,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step23876 : Forces 14 118 11 [1,5,10,9,0,0,0,2,0,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step44624 : Forces 14 118 12 [1,5,0,9,10,0,0,2,0,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step44625 : Forces 14 118 12 [1,5,11,9,10,0,0,2,0,0,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x6db2d282a99062873103186),(2,p 0x36a9494134473143188),(2,p 0x154c94a089e318a)] ?_
  decide +kernel

theorem step131117 : Forces 14 118 14 [1,5,0,9,10,11,0,2,0,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step131118 : Forces 14 118 14 [1,5,13,9,10,11,0,2,0,0,8,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step131119 : Forces 14 118 14 [1,5,0,9,10,11,13,2,0,0,8,4,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step131120 : Forces 14 118 14 [1,5,0,9,10,11,0,2,13,0,8,4,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step131121 : Forces 14 118 14 [1,5,0,9,10,11,0,2,0,13,8,4,3] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step83374 : Forces 14 118 13 [1,5,0,9,10,11,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step131117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131119⟩, True.intro⟩, step131120⟩, step131121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44626 : Forces 14 118 12 [1,5,0,9,10,11,0,2,0,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83374
  decide +kernel

theorem step44627 : Forces 14 118 12 [1,5,0,9,10,0,11,2,0,0,8,4,3] [] Required := by
  refine priced 10003 [(286,p 0x1b6cd4a05a4e4c8314418834518828c2),(857,p 0x1b54a4a04a4e44831431882c418820c2),(143,p 0x154c94a0318c1c318818c2),(714,p 0x2a992940631818c6)] ?_
  decide +kernel

theorem step44628 : Forces 14 118 12 [1,5,0,9,10,0,0,2,11,0,8,4,3] [] Required := by
  refine priced 10003 [(463,p 0x1b35491aa4154c9314418834618830c2),(278,p 0x1b354918a4154c831439882c518828c2),(648,p 0x294a22318c1c318818c2),(370,p 0x1e318c)] ?_
  decide +kernel

theorem step44629 : Forces 14 118 12 [1,5,0,9,10,0,0,2,0,11,8,4,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step23877 : Forces 14 118 11 [1,5,0,9,10,0,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step44624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44625⟩, True.intro⟩, True.intro⟩, step44626⟩, step44627⟩, True.intro⟩, step44628⟩, step44629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44630 : Forces 14 118 12 [1,5,0,9,0,10,0,2,0,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44631 : Forces 14 118 12 [1,5,11,9,0,10,0,2,0,0,8,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d529282241cc3462902946),(1428,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step131122 : Forces 14 118 14 [1,5,0,9,11,10,0,2,0,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step131123 : Forces 14 118 14 [1,5,13,9,11,10,0,2,0,0,8,4,3] [] Required := by
  refine priced 6 [(1,p 0xdaa52504c839839ca)] ?_
  decide +kernel

theorem step131124 : Forces 14 118 14 [1,5,0,9,11,10,13,2,0,0,8,4,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step131125 : Forces 14 118 14 [1,5,0,9,11,10,0,2,13,0,8,4,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step131126 : Forces 14 118 14 [1,5,0,9,11,10,0,2,0,13,8,4,3] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step83375 : Forces 14 118 13 [1,5,0,9,11,10,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step131122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131124⟩, True.intro⟩, step131125⟩, step131126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44632 : Forces 14 118 12 [1,5,0,9,11,10,0,2,0,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83375
  decide +kernel

theorem step44633 : Forces 14 118 12 [1,5,0,9,0,10,11,2,0,0,8,4,3] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step44634 : Forces 14 118 12 [1,5,0,9,0,10,0,2,11,0,8,4,3] [] Required := by
  refine priced 10003 [(455,p 0x1b35491aa41524e626414834518828c2),(681,p 0x1b294914a41320e61a314824418820c2),(569,p 0x10738529418c6),(795,p 0x529418c6)] ?_
  decide +kernel

theorem step44635 : Forces 14 118 12 [1,5,0,9,0,10,0,2,0,11,8,4,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step23878 : Forces 14 118 11 [1,5,0,9,0,10,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step44630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44631⟩, True.intro⟩, step44632⟩, True.intro⟩, step44633⟩, True.intro⟩, step44634⟩, step44635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23879 : Forces 14 118 11 [1,5,0,9,0,0,10,2,0,0,8,4,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step23880 : Forces 14 118 11 [1,5,0,9,0,0,0,2,10,0,8,4,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step23881 : Forces 14 118 11 [1,5,0,9,0,0,0,2,0,10,8,4,3] [] Required := by
  refine priced 9999 [(133,p 0x1b35282e9a241482c518828c2),(400,p 0x172d282689e314824418820c2),(667,p 0x1529282689e314824418820c2),(400,p 0x1529282689a314824418820c2)] ?_
  decide +kernel

theorem step12722 : Forces 14 118 10 [1,5,0,9,0,0,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step23875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23876⟩, True.intro⟩, step23877⟩, step23878⟩, step23879⟩, True.intro⟩, step23880⟩, step23881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23882 : Forces 14 118 11 [1,5,0,0,9,0,0,2,0,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23883 : Forces 14 118 11 [1,5,10,0,9,0,0,2,0,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step44636 : Forces 14 118 12 [1,5,0,10,9,0,0,2,0,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step44637 : Forces 14 118 12 [1,5,11,10,9,0,0,2,0,0,8,4,3] [] Required := by
  refine priced 10000 [(517,p 0x6db2d282a99062873103186),(62,p 0x36b9494134483143988),(445,p 0x36b9494134473143188),(27,p 0x36b9294133c73143188),(10,p 0x3299294113c63143188),(99,p 0x174c94a089e318a),(275,p 0x154c94a089e318a),(89,p 0x154c94a089a318a),(10,p 0x15252922318c),(179,p 0x25291e318c)] ?_
  decide +kernel

theorem step44638 : Forces 14 118 12 [1,5,0,10,9,11,0,2,0,0,8,4,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step44639 : Forces 14 118 12 [1,5,0,10,9,0,11,2,0,0,8,4,3] [] Required := by
  refine priced 10003 [(286,p 0x1b6cd4a05a4e4c8314418834518828c2),(857,p 0x1b54a4a04a4e44831431882c418820c2),(143,p 0x154c94a0318c1c318818c2),(714,p 0x2a992940631818c6)] ?_
  decide +kernel

theorem step44640 : Forces 14 118 12 [1,5,0,10,9,0,0,2,11,0,8,4,3] [] Required := by
  refine priced 10003 [(463,p 0x1b35491aa4154c9314418834618830c2),(278,p 0x1b354918a4154c831439882c518828c2),(648,p 0x294a22318c1c318818c2),(370,p 0x1e318c)] ?_
  decide +kernel

theorem step44641 : Forces 14 118 12 [1,5,0,10,9,0,0,2,0,11,8,4,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step23884 : Forces 14 118 11 [1,5,0,10,9,0,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step44636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44637⟩, True.intro⟩, True.intro⟩, step44638⟩, step44639⟩, True.intro⟩, step44640⟩, step44641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23885 : Forces 14 118 11 [1,5,0,0,9,10,0,2,0,0,8,4,3] [] Required := by
  refine priced 9999 [(175,p 0x36d9a941524e612729134618830c2),(351,p 0x36d9a941524e610729134518828c2),(176,p 0x36a94941320e610728d2c418820c2),(702,p 0x174c94a088e730b1c318818c2),(350,p 0x5d3252810738b1c318818c2)] ?_
  decide +kernel

theorem step23886 : Forces 14 118 11 [1,5,0,0,9,0,10,2,0,0,8,4,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step23887 : Forces 14 118 11 [1,5,0,0,9,0,0,2,10,0,8,4,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step23888 : Forces 14 118 11 [1,5,0,0,9,0,0,2,0,10,8,4,3] [] Required := by
  refine priced 10004 [(286,p 0x1b35282a990628f34518828c2),(857,p 0x17292826890628d2c418820c2),(286,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step12723 : Forces 14 118 10 [1,5,0,0,9,0,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step23882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23883⟩, step23884⟩, True.intro⟩, step23885⟩, step23886⟩, True.intro⟩, step23887⟩, step23888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23889 : Forces 14 118 11 [1,5,0,0,0,9,0,2,0,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23890 : Forces 14 118 11 [1,5,10,0,0,9,0,2,0,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step44642 : Forces 14 118 12 [1,5,0,10,0,9,0,2,0,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step44643 : Forces 14 118 12 [1,5,11,10,0,9,0,2,0,0,8,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d529282241cc3462902946),(1428,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step131127 : Forces 14 118 14 [1,5,0,10,11,9,0,2,0,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step131128 : Forces 14 118 14 [1,5,13,10,11,9,0,2,0,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a041ce)] ?_
  decide +kernel

theorem step131129 : Forces 14 118 14 [1,5,0,10,11,9,13,2,0,0,8,4,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step131130 : Forces 14 118 14 [1,5,0,10,11,9,0,2,13,0,8,4,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step131131 : Forces 14 118 14 [1,5,0,10,11,9,0,2,0,13,8,4,3] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step83376 : Forces 14 118 13 [1,5,0,10,11,9,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step131127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131129⟩, True.intro⟩, step131130⟩, step131131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44644 : Forces 14 118 12 [1,5,0,10,11,9,0,2,0,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83376
  decide +kernel

theorem step44645 : Forces 14 118 12 [1,5,0,10,0,9,11,2,0,0,8,4,3] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step44646 : Forces 14 118 12 [1,5,0,10,0,9,0,2,11,0,8,4,3] [] Required := by
  refine priced 10003 [(455,p 0x1b35491aa41524e626414834518828c2),(681,p 0x1b294914a41320e61a314824418820c2),(569,p 0x10738529418c6),(795,p 0x529418c6)] ?_
  decide +kernel

theorem step44647 : Forces 14 118 12 [1,5,0,10,0,9,0,2,0,11,8,4,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step23891 : Forces 14 118 11 [1,5,0,10,0,9,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step44642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44643⟩, True.intro⟩, step44644⟩, True.intro⟩, step44645⟩, True.intro⟩, step44646⟩, step44647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44648 : Forces 14 118 12 [1,5,0,0,10,9,0,2,0,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step44649 : Forces 14 118 12 [1,5,11,0,10,9,0,2,0,0,8,4,3] [] Required := by
  refine priced 8 [(1,p 0xdaa525044839858841842082102),(2,p 0x2a992940839c2108)] ?_
  decide +kernel

theorem step131132 : Forces 14 118 14 [1,5,0,11,10,9,0,2,0,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step131133 : Forces 14 118 14 [1,5,13,11,10,9,0,2,0,0,8,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step131134 : Forces 14 118 14 [1,5,0,11,10,9,13,2,0,0,8,4,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step131135 : Forces 14 118 14 [1,5,0,11,10,9,0,2,13,0,8,4,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step131136 : Forces 14 118 14 [1,5,0,11,10,9,0,2,0,13,8,4,3] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step83377 : Forces 14 118 13 [1,5,0,11,10,9,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step131132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131134⟩, True.intro⟩, step131135⟩, step131136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44650 : Forces 14 118 12 [1,5,0,11,10,9,0,2,0,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83377
  decide +kernel

theorem step44651 : Forces 14 118 12 [1,5,0,0,10,9,11,2,0,0,8,4,3] [] Required := by
  refine priced 9999 [(370,p 0x1b6cc4a0524e25261292912c518828c2),(371,p 0x6d7292812938d24418820c2),(1481,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step44652 : Forces 14 118 12 [1,5,0,0,10,9,0,2,11,0,8,4,3] [] Required := by
  refine priced 10003 [(175,p 0x1b35491aa41728e612729134618830c2),(176,p 0x1b35491aa41524e612729134618830c2),(351,p 0x1b35491aa41524e612728f34618830c2),(526,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step44653 : Forces 14 118 12 [1,5,0,0,10,9,0,2,0,11,8,4,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step23892 : Forces 14 118 11 [1,5,0,0,10,9,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step44648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44649⟩, step44650⟩, True.intro⟩, True.intro⟩, step44651⟩, True.intro⟩, step44652⟩, step44653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23893 : Forces 14 118 11 [1,5,0,0,0,9,10,2,0,0,8,4,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step23894 : Forces 14 118 11 [1,5,0,0,0,9,0,2,10,0,8,4,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step23895 : Forces 14 118 11 [1,5,0,0,0,9,0,2,0,10,8,4,3] [] Required := by
  refine priced 10001 [(21,p 0x1b35283251cc4d134518828c2),(271,p 0x1b35282a49cc44d34518828c2),(21,p 0x1b35282a49cc44d2c518828c2),(42,p 0x1529282641cc44d24418820c2),(1086,p 0x1529282641cc3cd24418820c2),(41,p 0x1529282641cc3cb1c318818c2)] ?_
  decide +kernel

theorem step12724 : Forces 14 118 10 [1,5,0,0,0,9,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step23889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23890⟩, step23891⟩, step23892⟩, True.intro⟩, step23893⟩, True.intro⟩, step23894⟩, step23895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12725 : Forces 14 118 10 [1,5,0,0,0,0,9,2,0,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step12726 : Forces 14 118 10 [1,5,0,0,0,0,0,2,9,0,8,4,3] [] Required := by
  refine priced 9999 [(588,p 0x6cd5246a9055344d2c518828c2),(1569,p 0x529444d2c91c318818c2),(784,p 0x294a226962108),(2353,p 0x63182108)] ?_
  decide +kernel

theorem step12727 : Forces 14 118 10 [1,5,0,0,0,0,0,2,0,9,8,4,3] [] Required := by
  refine priced 9999 [(127,p 0x366a5055344f34518828c2),(63,p 0x366a5055344f2c518828c2),(126,p 0x366a504d144d2c518828c2),(1076,p 0x2a52504d13cd24418820c2),(190,p 0x2a525045134b1c318818c2),(64,p 0x1a294a)] ?_
  decide +kernel

theorem step6019 : Forces 14 118 9 [1,5,0,0,0,0,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step12720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12721⟩, step12722⟩, step12723⟩, step12724⟩, step12725⟩, True.intro⟩, step12726⟩, step12727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step546 : Forces 14 118 6 [1,0,5,0,0,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10003 [(315,p 0x36db66a505554d118831a3082),(35,p 0x36db66a5055344d18831a3082),(70,p 0x36daa52504d144d1483122082),(314,p 0x36daa52504d144b1483122082),(385,p 0x36daa52504d134b1483122082),(17,p 0x36baa525045134910830e1882),(210,p 0xdaa992941134d10840e1882),(245,p 0xcaa992941134d10840e1882)] ?_
  decide +kernel

theorem step547 : Forces 14 118 6 [1,0,0,5,0,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(87,p 0x36db66a505534c829069a3082),(393,p 0x36db66a505534482906962882),(306,p 0x36daa52504d34462905922082),(262,p 0x36daa52504d13462905922082),(175,p 0x36ba64a504d13452904922082),(131,p 0x2d6b0a1082),(633,p 0xa1082)] ?_
  decide +kernel

theorem step548 : Forces 14 118 6 [1,0,0,0,5,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(444,p 0x36db66a5055324c51e6962882),(112,p 0x36daa52504d120c51a5962882),(555,p 0x36daa52504d120c51a5922082),(222,p 0x36aa64a5044d18c51238e1882),(667,p 0xa1082)] ?_
  decide +kernel

theorem step549 : Forces 14 118 6 [1,0,0,0,0,5,0,2,0,0,0,4,3] [] Required := by
  refine priced 9998 [(526,p 0x36db66a5054a3989a269a3082),(263,p 0x36daa525044839869a4922082),(527,p 0x36ba64a5044839869248e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step550 : Forces 14 118 6 [1,0,0,0,0,0,5,2,0,0,0,4,3] [] Required := by
  refine collision 6 8 11 13 7 ?_
  decide +kernel

theorem step551 : Forces 14 118 6 [1,0,0,0,0,0,0,2,5,0,0,4,3] [] Required := by
  refine collision 7 9 11 13 7 ?_
  decide +kernel

theorem step552 : Forces 14 118 6 [1,0,0,0,0,0,0,2,0,5,0,4,3] [] Required := by
  refine priced 9998 [(173,p 0x366ad46cd4a0aaa9a269a3082),(110,p 0x366ad46cd4a0aaa89a69a3082),(150,p 0x366ad464b4a0aa289a5962882),(79,p 0x366ad464b4a0aa289a5922082),(55,p 0x366ad45ca4a0aa289a5922082),(94,p 0x366ad45ca4a09a289a5922082),(237,p 0x366ad454a4a09a289a5922082),(47,p 0x366ad454a4a09a28965922082),(236,p 0x366ad454a4a09a27964922082),(63,p 0x366ad454a4a08a279648e1882),(587,p 0xa1082)] ?_
  decide +kernel

theorem step553 : Forces 14 118 6 [1,0,0,0,0,0,0,2,0,0,5,4,3] [] Required := by
  refine priced 10001 [(417,p 0x1b6cd4a09a689e6962882),(357,p 0x1b5cb4a09a689a5922082),(59,p 0x1b54a4a09a279a4922082),(536,p 0x174c94a089e69648e1882),(60,p 0x154c94a089a69238e1882),(654,p 0x5494a489a59238a1082),(238,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step96 : Forces 14 118 4 [1,0,0,0,0,0,0,0,2,0,0,0,0] [3] Required := by
  refine priced 58 [(4,p 0x6db6db35492eaa689e6962882),(2,p 0x6db6db29492a9a279a4922082),(2,p 0x1b6db294a2689e69238e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step97 : Forces 14 118 4 [1,3,0,0,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 9999 [(771,p 0x36db6d9aa49755344f34518828c2),(143,p 0x36db6c98a4954d33cd24418820c2),(57,p 0x36db6a94a4934cf34b24418820c2),(39,p 0x36db6a94a49344f3491c318818c2),(228,p 0xdb6d94a51344f3491c318818c2),(57,p 0xdb6d94a51344f2c91c318818c2),(38,p 0xdb6d94a5133cf2c91c318818c2),(5,p 0x36d9ab5933c73182108),(5,p 0x36d9ab5863182108),(109,p 0x6cc630318c),(4319,p 0x6b5a)] ?_
  decide +kernel

theorem step98 : Forces 14 118 4 [1,0,3,0,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10002 [(30,p 0x36db6d9aa49b5554cf1c831a3082),(31,p 0x36db6d9aa4975554cf1c831a3082),(427,p 0x36db6d9aa49555344d1883162882),(183,p 0x36db6d98a4954d344d1883162882),(183,p 0x36db6d94a4954d144b1483122082),(122,p 0x36db6d94a4954d13cb1483122082),(365,p 0x36db6b94a49344f34910830e1882),(244,p 0x36db6a94a49344f34910830e1882),(61,p 0x1b358c14a5113cd14a50e1882),(366,p 0x366318)] ?_
  decide +kernel

theorem step99 : Forces 14 118 4 [1,0,0,3,0,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0x36db6d9aa49b5534c929079a3082),(651,p 0x36db6d9aa4975534472906962882),(10,p 0x36db6d9aa4954d33c72905922082),(19,p 0x36db6d94a4954d33c62904922082),(340,p 0x36db6d94a4954d13c62904922082),(9,p 0x36db6d94a4934d13c62904922082),(142,p 0xdb6d96a5134d13462904922082),(19,p 0xdb6d94a5134d12c52904922082),(113,p 0xdb66ad644f18c60a1082),(571,p 0x1b358c0a1082),(3107,p 0x6b5a)] ?_
  decide +kernel

theorem step100 : Forces 14 118 4 [1,0,0,0,3,0,0,0,2,0,0,0,0] [] Required := by
  refine priced 10001 [(135,p 0x36db6d9aa49955324c51e69a2882),(541,p 0x36db6d9aa49755320c51e6962882),(157,p 0x36db6d96a4954d120c51a5962882),(45,p 0x36db6d94a4954d120c51658e1882),(90,p 0x36db6d94a4934d120c51658e1882),(91,p 0x36db6c94a49344f1cc51638e1882),(45,p 0xdb6d94a51344f18c51638e1882),(157,p 0xdb6d94a51344f18c51238e1882),(45,p 0xdb6d94a51344d18c51238e1882),(1262,p 0x6cc6301084),(45,p 0xd6b41084),(3108,p 0x6b5a)] ?_
  decide +kernel

theorem step101 : Forces 14 118 4 [1,0,0,0,0,3,0,0,2,0,0,0,0] [] Required := by
  refine priced 9998 [(77,p 0x36db6d9aa49b5ca3989a679a3082),(36,p 0x36db6d9aa4995ca39899e79a3082),(78,p 0x36db6d9aa49954a39899e79a3082),(278,p 0x36db6d9aa49754939899e79a3082),(426,p 0x36db6d9aa4954c939879a4922082),(10,p 0x36db6b96a4934c939879a4922082),(80,p 0x36db6a94a4934473986924922082),(152,p 0xdb6d94a51344739869238e1882),(80,p 0xdb6d94a5133c739869238e1882),(106,p 0xdb65ad625081238a1082),(535,p 0x1b358c0a1082)] ?_
  decide +kernel

theorem step102 : Forces 14 118 4 [1,0,0,0,0,0,3,0,2,0,0,0,0] [] Required := by
  refine priced 10001 [(575,p 0x36db6d9aa49529072699e5962882),(230,p 0x36db6d96a49525072279a5922082),(344,p 0x36db6d94a4932507227964922082),(115,p 0x36db6d94a4932507227964921882),(115,p 0x36db6b94a4932507227964921882),(403,p 0x1b358c0a1082),(3218,p 0x6b5a)] ?_
  decide +kernel

theorem step103 : Forces 14 118 4 [1,0,0,0,0,0,0,3,2,0,0,0,0] [] Required := by
  refine priced 10001 [(70,p 0x36db6d9aa48d520caa9a679a3082),(71,p 0x36db6d9aa48d520aa689e6962882),(598,p 0x36db6d9aa48b520aa689e6962882),(71,p 0x36db6d9aa48b5209a669a6922082),(105,p 0x36db6a94a48a5209a66964922082),(36,p 0x6db6ca52889e69248e1882),(317,p 0x6db6ca52889e69238e1882),(35,p 0xdb66ad618c61238e1882),(598,p 0x1b358c0a1082)] ?_
  decide +kernel

theorem step104 : Forces 14 118 4 [1,0,0,0,0,0,0,0,2,3,0,0,0] [] Required := by
  refine priced 58 [(4,p 0x36db66ad435692eaa689e6962882),(2,p 0x1b6db356a2a9a279a4922082),(2,p 0x6db356b2689e69238e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step105 : Forces 14 118 4 [1,0,0,0,0,0,0,0,2,0,3,0,0] [] Required := by
  refine priced 10000 [(593,p 0x36d9ac59b35492e9a689e5962882),(85,p 0x36d9ac59b2d492e9a679a5922082),(169,p 0x36d9ac59b2d492a9a679a4922082),(170,p 0x36d9ac59b2d49269a279a4922082),(169,p 0xdb66b162d4a2689e69648e1882),(424,p 0xdb66b162d4a2689e69638e1882),(85,p 0x6db358b2679a59238a1082),(85,p 0x35ad0a1082)] ?_
  decide +kernel

theorem step106 : Forces 14 118 4 [1,0,0,0,0,0,0,0,2,0,0,3,0] [] Required := by
  refine priced 10000 [(76,p 0x366b586db354932aa699e69a3082),(382,p 0x366b586db35492eaa699e6962882),(76,p 0x366b586db35492a9a679e6962882),(229,p 0x366b586db35492a9a679a5922082),(153,p 0x366b586db31492a9a679a5922082),(382,p 0x366b586d529492699e69648e1882),(76,p 0x366b586d529492679e69248e1882),(76,p 0x366b5818c60a1082),(649,p 0x1b35ac0a1082)] ?_
  decide +kernel

theorem step246 : Forces 14 118 5 [1,0,0,0,0,0,0,0,2,0,0,0,3] [4] Required := by
  refine priced 58 [(4,p 0x1b6db35492eaa689e6962882),(2,p 0x1b6db29492a9a279a4922082),(2,p 0x6db294a2689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1339 : Forces 14 118 7 [1,4,0,0,0,0,0,0,2,0,0,0,3] [6] Required := by
  refine priced 58 [(4,p 0xdb6d9aa49755344f34518828c2),(2,p 0xdb6d94a4954d13cd24418820c2),(2,p 0x36d94a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1340 : Forces 14 118 7 [1,4,6,0,0,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x6db6cd524aaa9a268c41852082902),(834,p 0x1b6d529492689e6922106)] ?_
  decide +kernel

theorem step1341 : Forces 14 118 7 [1,4,0,6,0,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(769,p 0x6db6cd524baa9a2394834518828c2),(385,p 0x6db5cb5249a689a314824418820c2),(384,p 0x6cb5ac89e318c),(1539,p 0x6318)] ?_
  decide +kernel

theorem step1342 : Forces 14 118 7 [1,4,0,0,6,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 5002 [(435,p 0x6db6cd524baa990628f34518828c2),(217,p 0x1b6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step2528 : Forces 14 118 8 [1,4,0,0,0,6,0,0,2,0,0,0,3] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa49cc44f34518828c2),(2,p 0x6db6ca524aa641cc3cd24418820c2),(2,p 0x1b6ca5289a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2529 : Forces 14 118 8 [1,4,7,0,0,6,0,0,2,0,0,0,3] [] Required := by
  refine priced 10004 [(176,p 0x36db66a9265528e62678e41862083102),(265,p 0x36db66a925d528e62678e41862083102),(176,p 0x36db66a925d524e61e68c41862083102),(88,p 0x36dae5a9255324e61a58841842082102),(44,p 0x36dae52924d320e61a58841842082102),(44,p 0xdb6a94a4934c73986922106),(969,p 0x36daa52924cf1ce6162108)] ?_
  decide +kernel

theorem step2530 : Forces 14 118 8 [1,4,0,7,0,6,0,0,2,0,0,0,3] [] Required := by
  refine priced 10002 [(698,p 0x36db66a925d524e622394834518828c2),(116,p 0x36db66a925d524e61e39482c518820c2),(349,p 0x36dae52924d320e61a314824418820c2),(232,p 0x1b2d6b2239ce),(117,p 0x365ad6)] ?_
  decide +kernel

theorem step2531 : Forces 14 118 8 [1,4,0,0,7,6,0,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(395,p 0x36db66a925d524e612728f34618828c2),(131,p 0x36db66a925d524e612728f2c518828c2),(263,p 0x36db66a925d324e610728d2c518828c2),(264,p 0x36dae52924d31ce60e728b24418818c2),(263,p 0x1b6d729492688e730b1c318818c2)] ?_
  decide +kernel

theorem step2532 : Forces 14 118 8 [1,4,0,0,0,6,7,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(478,p 0x36db66a925ca41c4a0c4cf34518828c2),(170,p 0x36db66a9254941c4a0c3cf34518828c2),(216,p 0x36db6629254941c4a0c3cd24418820c2),(278,p 0x36dae5a924c941c4a0c3cb24418820c2),(185,p 0x6db54a5244a103491c318818c2),(16,p 0x325ad6)] ?_
  decide +kernel

theorem step2533 : Forces 14 118 8 [1,4,0,0,0,6,0,7,2,0,0,0,3] [] Required := by
  refine priced 10000 [(313,p 0x36db66a9235482e51cc4cf34618830c2),(312,p 0x36db66a9235482a49cc4cf34518828c2),(156,p 0x36dae529229482649cc34b24418820c2),(156,p 0x36dae529229482639cc34b24418820c2),(157,p 0x6cb5ac39ce2c91c318818c2),(781,p 0xd96b58739c59218c6)] ?_
  decide +kernel

theorem step2534 : Forces 14 118 8 [1,4,0,0,0,6,0,0,2,7,0,0,3] [] Required := by
  refine priced 10003 [(80,p 0x36d9ab50d5a4daa49cc4cf34618830c2),(16,p 0x36d9ab50d5a4baa49cc4cf34618830c2),(605,p 0x36d9ab50d5a4baa49cc44f34518828c2),(127,p 0x36d9ab50c5a4aa649cc3cd2c418820c2),(159,p 0x36d98b50b5a49a649cc3cb24418820c2),(32,p 0x6cd5ac9a639cc34b24418820c2),(255,p 0x6cd5ac9a239cc3491c318818c2),(1401,p 0x6318)] ?_
  decide +kernel

theorem step2535 : Forces 14 118 8 [1,4,0,0,0,6,0,0,2,0,7,0,3] [] Required := by
  refine priced 10000 [(464,p 0x366b166cd524baa49cc4cf34618830c2),(506,p 0x366b166cc524aa649cc3cd24418820c2),(85,p 0x366b1664b524aa649cc3cd24418820c2),(42,p 0x366b165ca5249a239cc34b24418820c2),(211,p 0xd9ac58a5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6020 : Forces 14 118 9 [1,4,0,0,0,6,0,0,2,0,0,7,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6021 : Forces 14 118 9 [1,4,8,0,0,6,0,0,2,0,0,7,3] [] Required := by
  refine priced 10003 [(154,p 0xdb66a9265528e62678e41862083102),(154,p 0xdb66a9265528e62278c41862083102),(154,p 0xdb66a925d528e62278c41862083102),(307,p 0xdb65a9255324e61e68841842082102),(308,p 0x36a94a4934473986922106),(615,p 0x36a94a4933c73986922106),(154,p 0x2e529444f1ce61a2108)] ?_
  decide +kernel

theorem step6022 : Forces 14 118 9 [1,4,0,8,0,6,0,0,2,0,0,7,3] [] Required := by
  refine priced 33 [(1,p 0xdb66a9265524e626394834618830c2),(1,p 0xdb66a9255324e61e39482c518828c2),(2,p 0xdb25a9255324e61e314824418820c2)] ?_
  decide +kernel

theorem step6023 : Forces 14 118 9 [1,4,0,0,8,6,0,0,2,0,0,7,3] [] Required := by
  refine priced 10000 [(190,p 0xdb66a9265524e612728f34618830c2),(381,p 0xdb66a925d524e612728f34618830c2),(191,p 0xdb66a925d524e612728f2c518828c2),(190,p 0xdae52924d11ce60e728b1c318818c2),(286,p 0x6d729492688e73091c318818c2),(286,p 0x5ad6)] ?_
  decide +kernel

theorem step6024 : Forces 14 118 9 [1,4,0,0,0,6,8,0,2,0,0,7,3] [] Required := by
  refine priced 10002 [(109,p 0xdb66a925ca41c4a0c4cf3c618830c2),(383,p 0xdb66a925ca41c4a0c4cf34518828c2),(328,p 0xdb66a9254941c4a0c3cd2c418820c2),(164,p 0xdae5a924c941c4a0c3cd24418820c2),(164,p 0xdae5a924c941c4a0c3cb24418820c2),(163,p 0x1b54a5244a103491c318818c2)] ?_
  decide +kernel

theorem step6025 : Forces 14 118 9 [1,4,0,0,0,6,0,8,2,0,0,7,3] [] Required := by
  refine collision 7 9 11 13 10 ?_
  decide +kernel

theorem step6026 : Forces 14 118 9 [1,4,0,0,0,6,0,0,2,8,0,7,3] [] Required := by
  refine collision 8 10 11 13 10 ?_
  decide +kernel

theorem step12728 : Forces 14 118 10 [1,4,0,0,0,6,0,0,2,0,8,7,3] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12729 : Forces 14 118 10 [1,4,9,0,0,6,0,0,2,0,8,7,3] [] Required := by
  refine priced 10000 [(333,p 0x366a925d324e62278a41852082102),(667,p 0x366a9255324e61e68a41852082102),(667,p 0x52944cf1ce61a2108),(1000,p 0x111ce7162108)] ?_
  decide +kernel

theorem step12730 : Forces 14 118 10 [1,4,0,9,0,6,0,0,2,0,8,7,3] [] Required := by
  refine priced 25 [(1,p 0x366a9265524e626394834618830c2),(1,p 0x36629255324e61e31482c418820c2),(1,p 0x325a924d324e61e314824418820c2)] ?_
  decide +kernel

theorem step12731 : Forces 14 118 10 [1,4,0,0,9,6,0,0,2,0,8,7,3] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step12732 : Forces 14 118 10 [1,4,0,0,0,6,9,0,2,0,8,7,3] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step12733 : Forces 14 118 10 [1,4,0,0,0,6,0,9,2,0,8,7,3] [] Required := by
  refine priced 9999 [(465,p 0x366a9231482a49cc4cf34618830c2),(271,p 0x36629229482649cc3cd24418820c2),(349,p 0x325a9229482649cc3cd24418820c2),(155,p 0x294a2239cc3491c318818c2),(78,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step12734 : Forces 14 118 10 [1,4,0,0,0,6,0,0,2,9,8,7,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6027 : Forces 14 118 9 [1,4,0,0,0,6,0,0,2,0,8,7,3] [] Required := by
  refine splitGap ?_ step12728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12729⟩, step12730⟩, step12731⟩, True.intro⟩, step12732⟩, step12733⟩, True.intro⟩, step12734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2536 : Forces 14 118 8 [1,4,0,0,0,6,0,0,2,0,0,7,3] [] Required := by
  refine splitGap ?_ step6020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6021⟩, step6022⟩, step6023⟩, True.intro⟩, step6024⟩, step6025⟩, True.intro⟩, step6026⟩, step6027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1343 : Forces 14 118 7 [1,4,0,0,0,6,0,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step2528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2529⟩, step2530⟩, step2531⟩, True.intro⟩, step2532⟩, step2533⟩, True.intro⟩, step2534⟩, step2535⟩, step2536⟩, True.intro⟩
  decide +kernel

theorem step1344 : Forces 14 118 7 [1,4,0,0,0,0,6,0,2,0,0,0,3] [] Required := by
  refine priced 10000 [(577,p 0x6db6cd524b9483934cf34518828c2),(192,p 0x6db6cd524a9283933cd2c418820c2),(321,p 0x6db5cb52499283913cb24418820c2),(128,p 0x6db5cb524992838f3cb24418820c2),(64,p 0x6db54a524990838f3491c318818c2),(64,p 0x325ad6)] ?_
  decide +kernel

theorem step1345 : Forces 14 118 7 [1,4,0,0,0,0,0,6,2,0,0,0,3] [] Required := by
  refine priced 10004 [(114,p 0x6db6cd5246a905d54d134618830c2),(227,p 0x6db6cd5246a905534d134618830c2),(38,p 0x6db6cd5246a905534cf34618830c2),(76,p 0x6db6cd5246a905534cf2c518828c2),(227,p 0x6db6cc5245a9055344d2c518828c2),(341,p 0x6db5ca52452904d134b24418820c2),(227,p 0xdb6529444f3491c318818c2)] ?_
  decide +kernel

theorem step1346 : Forces 14 118 7 [1,4,0,0,0,0,0,0,2,6,0,0,3] [] Required := by
  refine priced 10001 [(263,p 0x6db356a1ab4975534cf34618828c2),(263,p 0x6db356a1ab49755344f2c518828c2),(395,p 0x6db356a18b4954d33cd2c518820c2),(132,p 0x6db316a16b4954d33cd24418820c2),(263,p 0xd9ab59344f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
