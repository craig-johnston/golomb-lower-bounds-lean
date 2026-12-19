import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step99309 : Forces 13 101 10 [2,4,0,0,0,1,0,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165323 : Forces 13 101 11 [2,4,9,0,0,1,0,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step165324 : Forces 13 101 11 [2,4,9,10,0,1,0,7,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165325 : Forces 13 101 11 [2,4,9,0,10,1,0,7,0,0,5,3] [] Required := by
  refine priced 9998 [(588,p 0x1964c4a0992730839478c41862083102),(1765,p 0xba64a503c73982108),(588,p 0x2e4a523c73982108)] ?_
  decide +kernel

theorem step165326 : Forces 13 101 11 [2,4,9,0,0,1,10,7,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xcb24a5025271e68841842082102),(1,p 0x194c94a06962106),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step252578 : Forces 13 101 12 [2,4,9,0,0,1,0,7,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step348621 : Forces 13 101 13 [2,4,9,11,0,1,0,7,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348622 : Forces 13 101 13 [2,4,9,11,12,1,0,7,10,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348623 : Forces 13 101 13 [2,4,9,11,0,1,12,7,10,0,5,3] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step348624 : Forces 13 101 13 [2,4,9,11,0,1,0,7,10,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step252579 : Forces 13 101 12 [2,4,9,11,0,1,0,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step348621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348622⟩, True.intro⟩, step348623⟩, True.intro⟩, True.intro⟩, step348624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252580 : Forces 13 101 12 [2,4,9,0,11,1,0,7,10,0,5,3] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730839468c41862083102),(3,p 0x5a943c73982108),(1,p 0x52943c73982108)] ?_
  decide +kernel

theorem step252581 : Forces 13 101 12 [2,4,9,0,0,1,11,7,10,0,5,3] [] Required := by
  refine priced 10002 [(1429,p 0x1931491e68841842082102),(1428,p 0x294a1a2108)] ?_
  decide +kernel

theorem step252582 : Forces 13 101 12 [2,4,9,0,0,1,0,7,10,11,5,3] [] Required := by
  refine priced 10002 [(1429,p 0x1320e61e68841842082102),(714,p 0xf1ce61a2108),(714,p 0x1a2108)] ?_
  decide +kernel

theorem step165327 : Forces 13 101 11 [2,4,9,0,0,1,0,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step252578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252579⟩, step252580⟩, True.intro⟩, step252581⟩, True.intro⟩, True.intro⟩, step252582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165328 : Forces 13 101 11 [2,4,9,0,0,1,0,7,0,10,5,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step99310 : Forces 13 101 10 [2,4,9,0,0,1,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step165323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165324⟩, step165325⟩, True.intro⟩, step165326⟩, True.intro⟩, step165327⟩, step165328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165329 : Forces 13 101 11 [2,4,0,9,0,1,0,7,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165330 : Forces 13 101 11 [2,4,10,9,0,1,0,7,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165331 : Forces 13 101 11 [2,4,0,9,10,1,0,7,0,0,5,3] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step348625 : Forces 13 101 13 [2,4,0,9,0,1,10,7,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348626 : Forces 13 101 13 [2,4,12,9,0,1,10,7,0,0,5,3] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step348627 : Forces 13 101 13 [2,4,0,9,12,1,10,7,0,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x32a92940949c4a4c24418820c2),(1,p 0xca64a501c318818c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step348628 : Forces 13 101 13 [2,4,0,9,0,1,10,7,12,0,5,3] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step348629 : Forces 13 101 13 [2,4,0,9,0,1,10,7,0,12,5,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step252583 : Forces 13 101 12 [2,4,0,9,0,1,10,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step348625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348626⟩, True.intro⟩, step348627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348628⟩, step348629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165332 : Forces 13 101 11 [2,4,0,9,0,1,10,7,0,0,5,3] [] Required := by
  refine advance 5 7 ?_ step252583
  decide +kernel

theorem step252584 : Forces 13 101 12 [2,4,0,9,0,1,0,7,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252585 : Forces 13 101 12 [2,4,11,9,0,1,0,7,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step252586 : Forces 13 101 12 [2,4,0,9,11,1,0,7,10,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252587 : Forces 13 101 12 [2,4,0,9,0,1,11,7,10,0,5,3] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step348630 : Forces 13 101 13 [2,4,0,9,0,1,0,7,10,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348631 : Forces 13 101 13 [2,4,12,9,0,1,0,7,10,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step348632 : Forces 13 101 13 [2,4,0,9,12,1,0,7,10,11,5,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step348633 : Forces 13 101 13 [2,4,0,9,0,1,12,7,10,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step252588 : Forces 13 101 12 [2,4,0,9,0,1,0,7,10,11,5,3] [] Required := by
  refine splitGap ?_ step348630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348631⟩, True.intro⟩, step348632⟩, True.intro⟩, step348633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165333 : Forces 13 101 11 [2,4,0,9,0,1,0,7,10,0,5,3] [] Required := by
  refine splitGap ?_ step252584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252585⟩, True.intro⟩, step252586⟩, True.intro⟩, step252587⟩, True.intro⟩, True.intro⟩, step252588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252589 : Forces 13 101 12 [2,4,0,9,0,1,0,7,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252590 : Forces 13 101 12 [2,4,11,9,0,1,0,7,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step403638 : Forces 13 101 14 [2,4,0,9,11,1,0,7,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403639 : Forces 13 101 14 [2,4,13,9,11,1,0,7,0,10,5,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839439c8),(1,p 0x25291e39cc)] ?_
  decide +kernel

theorem step403640 : Forces 13 101 14 [2,4,0,9,11,1,13,7,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step403641 : Forces 13 101 14 [2,4,0,9,11,1,0,7,13,10,5,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step348634 : Forces 13 101 13 [2,4,0,9,11,1,0,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step403638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403640⟩, True.intro⟩, step403641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252591 : Forces 13 101 12 [2,4,0,9,11,1,0,7,0,10,5,3] [] Required := by
  refine advance 4 6 ?_ step348634
  decide +kernel

theorem step252592 : Forces 13 101 12 [2,4,0,9,0,1,11,7,0,10,5,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step252593 : Forces 13 101 12 [2,4,0,9,0,1,0,7,11,10,5,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step165334 : Forces 13 101 11 [2,4,0,9,0,1,0,7,0,10,5,3] [] Required := by
  refine splitGap ?_ step252589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252590⟩, True.intro⟩, step252591⟩, True.intro⟩, step252592⟩, True.intro⟩, step252593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99311 : Forces 13 101 10 [2,4,0,9,0,1,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step165329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165330⟩, True.intro⟩, step165331⟩, True.intro⟩, step165332⟩, True.intro⟩, step165333⟩, step165334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252594 : Forces 13 101 12 [2,4,0,0,9,1,0,7,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348635 : Forces 13 101 13 [2,4,11,0,9,1,0,7,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348636 : Forces 13 101 13 [2,4,11,12,9,1,0,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348637 : Forces 13 101 13 [2,4,11,0,9,1,12,7,0,0,5,3] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949488c41862083102),(1818,p 0x194c94a02908),(909,p 0x4a52)] ?_
  decide +kernel

theorem step403642 : Forces 13 101 14 [2,4,11,0,9,1,0,7,12,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step403643 : Forces 13 101 14 [2,4,11,13,9,1,0,7,12,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step403644 : Forces 13 101 14 [2,4,11,0,9,1,13,7,12,0,5,3] [] Required := by
  refine priced 10004 [(417,p 0xc98a48c52088c41862083102),(2083,p 0xc5282908)] ?_
  decide +kernel

theorem step431944 : Forces 13 101 15 [2,4,11,0,9,1,0,7,12,13,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step431945 : Forces 13 101 15 [2,4,11,14,9,1,0,7,12,13,5,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step431946 : Forces 13 101 15 [2,4,11,0,9,1,14,7,12,13,5,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step403645 : Forces 13 101 14 [2,4,11,0,9,1,0,7,12,13,5,3] [] Required := by
  refine splitGap ?_ step431944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431945⟩, True.intro⟩, True.intro⟩, step431946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348638 : Forces 13 101 13 [2,4,11,0,9,1,0,7,12,0,5,3] [] Required := by
  refine splitGap ?_ step403642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403643⟩, True.intro⟩, True.intro⟩, step403644⟩, True.intro⟩, True.intro⟩, step403645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348639 : Forces 13 101 13 [2,4,11,0,9,1,0,7,0,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step252595 : Forces 13 101 12 [2,4,11,0,9,1,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step348635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348636⟩, True.intro⟩, True.intro⟩, step348637⟩, True.intro⟩, step348638⟩, step348639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252596 : Forces 13 101 12 [2,4,0,11,9,1,0,7,0,0,5,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step252597 : Forces 13 101 12 [2,4,0,0,9,1,11,7,0,0,5,3] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a0624e292612929134618828c2),(362,p 0x1964c4a0524e252612929134618828c2),(120,p 0x1964c4a0524e25261292912c518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step348640 : Forces 13 101 13 [2,4,0,0,9,1,0,7,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348641 : Forces 13 101 13 [2,4,12,0,9,1,0,7,11,0,5,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step348642 : Forces 13 101 13 [2,4,0,12,9,1,0,7,11,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step348643 : Forces 13 101 13 [2,4,0,0,9,1,12,7,11,0,5,3] [] Required := by
  refine priced 10000 [(357,p 0x326292314814a39134618830c2),(1429,p 0xc94a48d1c318818c2),(714,p 0xa52848e18c4)] ?_
  decide +kernel

theorem step403646 : Forces 13 101 14 [2,4,0,0,9,1,0,7,11,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403647 : Forces 13 101 14 [2,4,13,0,9,1,0,7,11,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step403648 : Forces 13 101 14 [2,4,0,13,9,1,0,7,11,12,5,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step403649 : Forces 13 101 14 [2,4,0,0,9,1,13,7,11,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step348644 : Forces 13 101 13 [2,4,0,0,9,1,0,7,11,12,5,3] [] Required := by
  refine splitGap ?_ step403646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403647⟩, step403648⟩, True.intro⟩, True.intro⟩, step403649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252598 : Forces 13 101 12 [2,4,0,0,9,1,0,7,11,0,5,3] [] Required := by
  refine splitGap ?_ step348640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348641⟩, step348642⟩, True.intro⟩, True.intro⟩, step348643⟩, True.intro⟩, True.intro⟩, step348644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348645 : Forces 13 101 13 [2,4,0,0,9,1,0,7,0,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348646 : Forces 13 101 13 [2,4,12,0,9,1,0,7,0,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step403650 : Forces 13 101 14 [2,4,0,12,9,1,0,7,0,11,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403651 : Forces 13 101 14 [2,4,13,12,9,1,0,7,0,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step403652 : Forces 13 101 14 [2,4,0,12,9,1,13,7,0,11,5,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step431947 : Forces 13 101 15 [2,4,0,12,9,1,0,7,13,11,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431948 : Forces 13 101 15 [2,4,14,12,9,1,0,7,13,11,5,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step431949 : Forces 13 101 15 [2,4,0,12,9,1,14,7,13,11,5,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step403653 : Forces 13 101 14 [2,4,0,12,9,1,0,7,13,11,5,3] [] Required := by
  refine splitGap ?_ step431947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348647 : Forces 13 101 13 [2,4,0,12,9,1,0,7,0,11,5,3] [] Required := by
  refine splitGap ?_ step403650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403652⟩, True.intro⟩, step403653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348648 : Forces 13 101 13 [2,4,0,0,9,1,12,7,0,11,5,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step348649 : Forces 13 101 13 [2,4,0,0,9,1,0,7,12,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step252599 : Forces 13 101 12 [2,4,0,0,9,1,0,7,0,11,5,3] [] Required := by
  refine splitGap ?_ step348645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348646⟩, step348647⟩, True.intro⟩, True.intro⟩, step348648⟩, True.intro⟩, step348649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165335 : Forces 13 101 11 [2,4,0,0,9,1,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step252594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252595⟩, step252596⟩, True.intro⟩, True.intro⟩, step252597⟩, True.intro⟩, step252598⟩, step252599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99312 : Forces 13 101 10 [2,4,0,0,9,1,0,7,0,0,5,3] [] Required := by
  refine advance 4 6 ?_ step165335
  decide +kernel

theorem step99313 : Forces 13 101 10 [2,4,0,0,0,1,9,7,0,0,5,3] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c44f24418820c2),(313,p 0x32a92940949c4a4c44d24418820c2),(156,p 0xca64a503cd24318818c2),(938,p 0xca64a503491c318818c2),(1093,p 0x2108)] ?_
  decide +kernel

theorem step165336 : Forces 13 101 11 [2,4,0,0,0,1,0,7,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165337 : Forces 13 101 11 [2,4,10,0,0,1,0,7,9,0,5,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step252600 : Forces 13 101 12 [2,4,0,10,0,1,0,7,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348650 : Forces 13 101 13 [2,4,11,10,0,1,0,7,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348651 : Forces 13 101 13 [2,4,11,10,12,1,0,7,9,0,5,3] [] Required := by
  refine priced 10003 [(488,p 0x64c52462904c939841ca),(732,p 0x64c52452904c939839ca),(487,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step348652 : Forces 13 101 13 [2,4,11,10,0,1,12,7,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step348653 : Forces 13 101 13 [2,4,11,10,0,1,0,7,9,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step252601 : Forces 13 101 12 [2,4,11,10,0,1,0,7,9,0,5,3] [] Required := by
  refine splitGap ?_ step348650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348651⟩, True.intro⟩, step348652⟩, True.intro⟩, True.intro⟩, step348653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252602 : Forces 13 101 12 [2,4,0,10,11,1,0,7,9,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252603 : Forces 13 101 12 [2,4,0,10,0,1,11,7,9,0,5,3] [] Required := by
  refine priced 9997 [(185,p 0xc98a48c520528e294626414834618830c2),(741,p 0x326292294822314824418820c2),(555,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step252604 : Forces 13 101 12 [2,4,0,10,0,1,0,7,9,11,5,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step165338 : Forces 13 101 11 [2,4,0,10,0,1,0,7,9,0,5,3] [] Required := by
  refine splitGap ?_ step252600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252601⟩, True.intro⟩, step252602⟩, True.intro⟩, step252603⟩, True.intro⟩, True.intro⟩, step252604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348654 : Forces 13 101 13 [2,4,0,0,10,1,0,7,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step348655 : Forces 13 101 13 [2,4,12,0,10,1,0,7,9,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step348656 : Forces 13 101 13 [2,4,0,12,10,1,0,7,9,0,5,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step348657 : Forces 13 101 13 [2,4,0,0,10,1,12,7,9,0,5,3] [] Required := by
  refine priced 9998 [(312,p 0x64c5246290294714a31134618830c2),(938,p 0x19314914a40d24418820c2),(625,p 0x18c6)] ?_
  decide +kernel

theorem step403654 : Forces 13 101 14 [2,4,0,0,10,1,0,7,9,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403655 : Forces 13 101 14 [2,4,13,0,10,1,0,7,9,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step431950 : Forces 13 101 15 [2,4,0,13,10,1,0,7,9,12,5,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431951 : Forces 13 101 15 [2,4,14,13,10,1,0,7,9,12,5,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step431952 : Forces 13 101 15 [2,4,0,13,10,1,14,7,9,12,5,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step403656 : Forces 13 101 14 [2,4,0,13,10,1,0,7,9,12,5,3] [] Required := by
  refine splitGap ?_ step431950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403657 : Forces 13 101 14 [2,4,0,0,10,1,13,7,9,12,5,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step348658 : Forces 13 101 13 [2,4,0,0,10,1,0,7,9,12,5,3] [] Required := by
  refine splitGap ?_ step403654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403655⟩, step403656⟩, True.intro⟩, True.intro⟩, step403657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252605 : Forces 13 101 12 [2,4,0,0,10,1,0,7,9,0,5,3] [] Required := by
  refine splitGap ?_ step348654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348655⟩, step348656⟩, True.intro⟩, True.intro⟩, step348657⟩, True.intro⟩, True.intro⟩, step348658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165339 : Forces 13 101 11 [2,4,0,0,10,1,0,7,9,0,5,3] [] Required := by
  refine advance 4 6 ?_ step252605
  decide +kernel

theorem step165340 : Forces 13 101 11 [2,4,0,0,0,1,10,7,9,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step165341 : Forces 13 101 11 [2,4,0,0,0,1,0,7,9,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step99314 : Forces 13 101 10 [2,4,0,0,0,1,0,7,9,0,5,3] [] Required := by
  refine splitGap ?_ step165336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165337⟩, step165338⟩, step165339⟩, True.intro⟩, step165340⟩, True.intro⟩, True.intro⟩, step165341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165342 : Forces 13 101 11 [2,4,0,0,0,1,0,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165343 : Forces 13 101 11 [2,4,10,0,0,1,0,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step252606 : Forces 13 101 12 [2,4,0,10,0,1,0,7,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252607 : Forces 13 101 12 [2,4,11,10,0,1,0,7,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step403658 : Forces 13 101 14 [2,4,0,10,11,1,0,7,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403659 : Forces 13 101 14 [2,4,13,10,11,1,0,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403660 : Forces 13 101 14 [2,4,0,10,11,1,13,7,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step403661 : Forces 13 101 14 [2,4,0,10,11,1,0,7,13,9,5,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step348659 : Forces 13 101 13 [2,4,0,10,11,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step403658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403660⟩, True.intro⟩, step403661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252608 : Forces 13 101 12 [2,4,0,10,11,1,0,7,0,9,5,3] [] Required := by
  refine advance 4 6 ?_ step348659
  decide +kernel

theorem step403662 : Forces 13 101 14 [2,4,0,10,0,1,11,7,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403663 : Forces 13 101 14 [2,4,13,10,0,1,11,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403664 : Forces 13 101 14 [2,4,0,10,13,1,11,7,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403665 : Forces 13 101 14 [2,4,0,10,0,1,11,7,13,9,5,3] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step348660 : Forces 13 101 13 [2,4,0,10,0,1,11,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step403662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403663⟩, True.intro⟩, step403664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252609 : Forces 13 101 12 [2,4,0,10,0,1,11,7,0,9,5,3] [] Required := by
  refine advance 5 7 ?_ step348660
  decide +kernel

theorem step252610 : Forces 13 101 12 [2,4,0,10,0,1,0,7,11,9,5,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step165344 : Forces 13 101 11 [2,4,0,10,0,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step252606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252607⟩, True.intro⟩, step252608⟩, True.intro⟩, step252609⟩, True.intro⟩, step252610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348661 : Forces 13 101 13 [2,4,0,0,10,1,0,7,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step403666 : Forces 13 101 14 [2,4,12,0,10,1,0,7,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step403667 : Forces 13 101 14 [2,4,12,13,10,1,0,7,0,9,5,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0992730839439c8),(1,p 0x25291e39cc)] ?_
  decide +kernel

theorem step403668 : Forces 13 101 14 [2,4,12,0,10,1,13,7,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step403669 : Forces 13 101 14 [2,4,12,0,10,1,0,7,13,9,5,3] [] Required := by
  refine priced 2 [(1,p 0x3c73982108),(1,p 0x2108)] ?_
  decide +kernel

theorem step348662 : Forces 13 101 13 [2,4,12,0,10,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step403666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403667⟩, True.intro⟩, True.intro⟩, step403668⟩, True.intro⟩, step403669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403670 : Forces 13 101 14 [2,4,0,12,10,1,0,7,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403671 : Forces 13 101 14 [2,4,13,12,10,1,0,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403672 : Forces 13 101 14 [2,4,0,12,10,1,13,7,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step403673 : Forces 13 101 14 [2,4,0,12,10,1,0,7,13,9,5,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step348663 : Forces 13 101 13 [2,4,0,12,10,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step403670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403672⟩, True.intro⟩, step403673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348664 : Forces 13 101 13 [2,4,0,0,10,1,12,7,0,9,5,3] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step403674 : Forces 13 101 14 [2,4,0,0,10,1,0,7,12,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step403675 : Forces 13 101 14 [2,4,13,0,10,1,0,7,12,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step444462 : Forces 13 101 16 [2,4,0,13,10,1,0,7,12,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step444463 : Forces 13 101 16 [2,4,15,13,10,1,0,7,12,9,5,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step444464 : Forces 13 101 16 [2,4,0,13,10,1,15,7,12,9,5,3] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step431953 : Forces 13 101 15 [2,4,0,13,10,1,0,7,12,9,5,3] [] Required := by
  refine splitGap ?_ step444462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403676 : Forces 13 101 14 [2,4,0,13,10,1,0,7,12,9,5,3] [] Required := by
  refine advance 9 11 ?_ step431953
  decide +kernel

theorem step403677 : Forces 13 101 14 [2,4,0,0,10,1,13,7,12,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step348665 : Forces 13 101 13 [2,4,0,0,10,1,0,7,12,9,5,3] [] Required := by
  refine splitGap ?_ step403674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403675⟩, step403676⟩, True.intro⟩, True.intro⟩, step403677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252611 : Forces 13 101 12 [2,4,0,0,10,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step348661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348662⟩, step348663⟩, True.intro⟩, True.intro⟩, step348664⟩, True.intro⟩, step348665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165345 : Forces 13 101 11 [2,4,0,0,10,1,0,7,0,9,5,3] [] Required := by
  refine advance 4 6 ?_ step252611
  decide +kernel

theorem step165346 : Forces 13 101 11 [2,4,0,0,0,1,10,7,0,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step165347 : Forces 13 101 11 [2,4,0,0,0,1,0,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step99315 : Forces 13 101 10 [2,4,0,0,0,1,0,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step165342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165343⟩, step165344⟩, step165345⟩, True.intro⟩, step165346⟩, True.intro⟩, step165347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48691 : Forces 13 101 9 [2,4,0,0,0,1,0,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step99309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99310⟩, step99311⟩, step99312⟩, True.intro⟩, step99313⟩, True.intro⟩, step99314⟩, step99315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21358 : Forces 13 101 8 [2,4,0,0,0,1,0,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48691
  decide +kernel

end Pure13L101
