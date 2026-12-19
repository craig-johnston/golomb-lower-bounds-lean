import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9962 : Forces 13 101 7 [2,0,0,0,0,1,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step99347 : Forces 13 101 10 [2,6,0,0,0,1,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165410 : Forces 13 101 11 [2,6,9,0,0,1,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step252689 : Forces 13 101 12 [2,6,9,10,0,1,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step252690 : Forces 13 101 12 [2,6,9,10,11,1,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step252691 : Forces 13 101 12 [2,6,9,10,0,1,11,5,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step348727 : Forces 13 101 13 [2,6,9,10,0,1,0,5,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348728 : Forces 13 101 13 [2,6,9,10,12,1,0,5,11,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step348729 : Forces 13 101 13 [2,6,9,10,0,1,12,5,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step348730 : Forces 13 101 13 [2,6,9,10,0,1,0,5,11,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step252692 : Forces 13 101 12 [2,6,9,10,0,1,0,5,11,0,4,3] [] Required := by
  refine splitGap ?_ step348727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348728⟩, True.intro⟩, step348729⟩, True.intro⟩, True.intro⟩, step348730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252693 : Forces 13 101 12 [2,6,9,10,0,1,0,5,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step165411 : Forces 13 101 11 [2,6,9,10,0,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step252689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252690⟩, True.intro⟩, step252691⟩, True.intro⟩, step252692⟩, step252693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348731 : Forces 13 101 13 [2,6,9,0,10,1,0,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348732 : Forces 13 101 13 [2,6,9,12,10,1,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348733 : Forces 13 101 13 [2,6,9,0,10,1,12,5,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step348734 : Forces 13 101 13 [2,6,9,0,10,1,0,5,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step403720 : Forces 13 101 14 [2,6,9,0,10,1,0,5,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step403721 : Forces 13 101 14 [2,6,9,13,10,1,0,5,0,12,4,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0992730839439c8),(1,p 0x25291e39cc)] ?_
  decide +kernel

theorem step403722 : Forces 13 101 14 [2,6,9,0,10,1,13,5,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step431996 : Forces 13 101 15 [2,6,9,0,10,1,0,5,13,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step431997 : Forces 13 101 15 [2,6,9,14,10,1,0,5,13,12,4,3] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step431998 : Forces 13 101 15 [2,6,9,0,10,1,14,5,13,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step403723 : Forces 13 101 14 [2,6,9,0,10,1,0,5,13,12,4,3] [] Required := by
  refine splitGap ?_ step431996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431997⟩, True.intro⟩, True.intro⟩, step431998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348735 : Forces 13 101 13 [2,6,9,0,10,1,0,5,0,12,4,3] [] Required := by
  refine splitGap ?_ step403720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403721⟩, True.intro⟩, True.intro⟩, step403722⟩, True.intro⟩, step403723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252694 : Forces 13 101 12 [2,6,9,0,10,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step348731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348732⟩, True.intro⟩, True.intro⟩, step348733⟩, True.intro⟩, step348734⟩, step348735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165412 : Forces 13 101 11 [2,6,9,0,10,1,0,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step252694
  decide +kernel

theorem step165413 : Forces 13 101 11 [2,6,9,0,0,1,10,5,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step165414 : Forces 13 101 11 [2,6,9,0,0,1,0,5,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step165415 : Forces 13 101 11 [2,6,9,0,0,1,0,5,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step99348 : Forces 13 101 10 [2,6,9,0,0,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step165410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165411⟩, step165412⟩, True.intro⟩, step165413⟩, True.intro⟩, step165414⟩, step165415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165416 : Forces 13 101 11 [2,6,0,9,0,1,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252695 : Forces 13 101 12 [2,6,10,9,0,1,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step252696 : Forces 13 101 12 [2,6,10,9,11,1,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step252697 : Forces 13 101 12 [2,6,10,9,0,1,11,5,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step252698 : Forces 13 101 12 [2,6,10,9,0,1,0,5,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step252699 : Forces 13 101 12 [2,6,10,9,0,1,0,5,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step165417 : Forces 13 101 11 [2,6,10,9,0,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step252695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252696⟩, True.intro⟩, step252697⟩, True.intro⟩, step252698⟩, step252699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165418 : Forces 13 101 11 [2,6,0,9,10,1,0,5,0,0,4,3] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step165419 : Forces 13 101 11 [2,6,0,9,0,1,10,5,0,0,4,3] [] Required := by
  refine priced 9999 [(119,p 0x1964c4a0624e312626414844718830c2),(357,p 0x1964c4a0624e31262641483c618830c2),(238,p 0x65325281a294824318818c2),(476,p 0x194c94a0314a24318818c2),(239,p 0x194c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step252700 : Forces 13 101 12 [2,6,0,9,0,1,0,5,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348736 : Forces 13 101 13 [2,6,11,9,0,1,0,5,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step348737 : Forces 13 101 13 [2,6,11,9,12,1,0,5,10,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step348738 : Forces 13 101 13 [2,6,11,9,0,1,12,5,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step348739 : Forces 13 101 13 [2,6,11,9,0,1,0,5,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step252701 : Forces 13 101 12 [2,6,11,9,0,1,0,5,10,0,4,3] [] Required := by
  refine splitGap ?_ step348736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348737⟩, True.intro⟩, step348738⟩, True.intro⟩, True.intro⟩, step348739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252702 : Forces 13 101 12 [2,6,0,9,11,1,0,5,10,0,4,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252703 : Forces 13 101 12 [2,6,0,9,0,1,11,5,10,0,4,3] [] Required := by
  refine priced 9997 [(185,p 0xc98a48c520528e294626414834618830c2),(741,p 0x326292294822314824418820c2),(555,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step252704 : Forces 13 101 12 [2,6,0,9,0,1,0,5,10,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step165420 : Forces 13 101 11 [2,6,0,9,0,1,0,5,10,0,4,3] [] Required := by
  refine splitGap ?_ step252700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252701⟩, True.intro⟩, step252702⟩, True.intro⟩, step252703⟩, True.intro⟩, True.intro⟩, step252704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252705 : Forces 13 101 12 [2,6,0,9,0,1,0,5,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252706 : Forces 13 101 12 [2,6,11,9,0,1,0,5,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step403724 : Forces 13 101 14 [2,6,0,9,11,1,0,5,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403725 : Forces 13 101 14 [2,6,13,9,11,1,0,5,0,10,4,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step403726 : Forces 13 101 14 [2,6,0,9,11,1,13,5,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step403727 : Forces 13 101 14 [2,6,0,9,11,1,0,5,13,10,4,3] [] Required := by
  refine priced 10000 [(278,p 0x992730839439c834618830c2),(833,p 0x992730839439c834418820c2)] ?_
  decide +kernel

theorem step348740 : Forces 13 101 13 [2,6,0,9,11,1,0,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step403724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403726⟩, True.intro⟩, step403727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252707 : Forces 13 101 12 [2,6,0,9,11,1,0,5,0,10,4,3] [] Required := by
  refine advance 4 6 ?_ step348740
  decide +kernel

theorem step252708 : Forces 13 101 12 [2,6,0,9,0,1,11,5,0,10,4,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step252709 : Forces 13 101 12 [2,6,0,9,0,1,0,5,11,10,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165421 : Forces 13 101 11 [2,6,0,9,0,1,0,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step252705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252706⟩, True.intro⟩, step252707⟩, True.intro⟩, step252708⟩, True.intro⟩, step252709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99349 : Forces 13 101 10 [2,6,0,9,0,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step165416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165417⟩, True.intro⟩, step165418⟩, True.intro⟩, step165419⟩, True.intro⟩, step165420⟩, step165421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252710 : Forces 13 101 12 [2,6,0,0,9,1,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348741 : Forces 13 101 13 [2,6,11,0,9,1,0,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348742 : Forces 13 101 13 [2,6,11,12,9,1,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step348743 : Forces 13 101 13 [2,6,11,0,9,1,12,5,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step348744 : Forces 13 101 13 [2,6,11,0,9,1,0,5,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step348745 : Forces 13 101 13 [2,6,11,0,9,1,0,5,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step252711 : Forces 13 101 12 [2,6,11,0,9,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step348741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348742⟩, True.intro⟩, True.intro⟩, step348743⟩, True.intro⟩, step348744⟩, step348745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252712 : Forces 13 101 12 [2,6,0,11,9,1,0,5,0,0,4,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step252713 : Forces 13 101 12 [2,6,0,0,9,1,11,5,0,0,4,3] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step252714 : Forces 13 101 12 [2,6,0,0,9,1,0,5,11,0,4,3] [] Required := by
  refine priced 9998 [(301,p 0x19314918a4172ce612729134618830c2),(75,p 0x19314918a41324e610728f34618830c2),(601,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step348746 : Forces 13 101 13 [2,6,0,0,9,1,0,5,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348747 : Forces 13 101 13 [2,6,12,0,9,1,0,5,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step348748 : Forces 13 101 13 [2,6,0,12,9,1,0,5,0,11,4,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step348749 : Forces 13 101 13 [2,6,0,0,9,1,12,5,0,11,4,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step348750 : Forces 13 101 13 [2,6,0,0,9,1,0,5,12,11,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step252715 : Forces 13 101 12 [2,6,0,0,9,1,0,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step348746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348747⟩, step348748⟩, True.intro⟩, True.intro⟩, step348749⟩, True.intro⟩, step348750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165422 : Forces 13 101 11 [2,6,0,0,9,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step252710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252711⟩, step252712⟩, True.intro⟩, True.intro⟩, step252713⟩, True.intro⟩, step252714⟩, step252715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99350 : Forces 13 101 10 [2,6,0,0,9,1,0,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step165422
  decide +kernel

theorem step99351 : Forces 13 101 10 [2,6,0,0,0,1,9,5,0,0,4,3] [] Required := by
  refine priced 10002 [(781,p 0x32c94940949c4a4c44f24418820c2),(313,p 0x32a92940949c4a4c44d24418820c2),(156,p 0xca64a503cd24318818c2),(938,p 0xca64a503491c318818c2),(1093,p 0x2108)] ?_
  decide +kernel

theorem step99352 : Forces 13 101 10 [2,6,0,0,0,1,0,5,9,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d34418820c2)] ?_
  decide +kernel

theorem step165423 : Forces 13 101 11 [2,6,0,0,0,1,0,5,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165424 : Forces 13 101 11 [2,6,10,0,0,1,0,5,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step252716 : Forces 13 101 12 [2,6,0,10,0,1,0,5,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348751 : Forces 13 101 13 [2,6,11,10,0,1,0,5,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step348752 : Forces 13 101 13 [2,6,11,10,12,1,0,5,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step348753 : Forces 13 101 13 [2,6,11,10,0,1,12,5,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step348754 : Forces 13 101 13 [2,6,11,10,0,1,0,5,12,9,4,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step252717 : Forces 13 101 12 [2,6,11,10,0,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step348751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348752⟩, True.intro⟩, step348753⟩, True.intro⟩, step348754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431999 : Forces 13 101 15 [2,6,0,10,11,1,0,5,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step432000 : Forces 13 101 15 [2,6,14,10,11,1,0,5,0,9,4,3] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step432001 : Forces 13 101 15 [2,6,0,10,11,1,14,5,0,9,4,3] [] Required := by
  refine priced 4 [(1,p 0x264a501c318818c2),(1,p 0x4c94a018c6)] ?_
  decide +kernel

theorem step432002 : Forces 13 101 15 [2,6,0,10,11,1,0,5,14,9,4,3] [] Required := by
  refine priced 8 [(1,p 0x4c939841ca34418820c2)] ?_
  decide +kernel

theorem step403728 : Forces 13 101 14 [2,6,0,10,11,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step431999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432001⟩, True.intro⟩, step432002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348755 : Forces 13 101 13 [2,6,0,10,11,1,0,5,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step403728
  decide +kernel

theorem step252718 : Forces 13 101 12 [2,6,0,10,11,1,0,5,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step348755
  decide +kernel

theorem step252719 : Forces 13 101 12 [2,6,0,10,0,1,11,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step252720 : Forces 13 101 12 [2,6,0,10,0,1,0,5,11,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step165425 : Forces 13 101 11 [2,6,0,10,0,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step252716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252717⟩, True.intro⟩, step252718⟩, True.intro⟩, step252719⟩, True.intro⟩, step252720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348756 : Forces 13 101 13 [2,6,0,0,10,1,0,5,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step432003 : Forces 13 101 15 [2,6,12,0,10,1,0,5,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step444480 : Forces 13 101 16 [2,6,12,14,10,1,0,5,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step444481 : Forces 13 101 16 [2,6,12,14,10,1,15,5,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step444482 : Forces 13 101 16 [2,6,12,14,10,1,0,5,15,9,4,3] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step432004 : Forces 13 101 15 [2,6,12,14,10,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step444480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444481⟩, True.intro⟩, step444482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432005 : Forces 13 101 15 [2,6,12,0,10,1,14,5,0,9,4,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step432006 : Forces 13 101 15 [2,6,12,0,10,1,0,5,14,9,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step403729 : Forces 13 101 14 [2,6,12,0,10,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step432003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432004⟩, True.intro⟩, True.intro⟩, step432005⟩, True.intro⟩, step432006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348757 : Forces 13 101 13 [2,6,12,0,10,1,0,5,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step403729
  decide +kernel

theorem step432007 : Forces 13 101 15 [2,6,0,12,10,1,0,5,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step432008 : Forces 13 101 15 [2,6,14,12,10,1,0,5,0,9,4,3] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step432009 : Forces 13 101 15 [2,6,0,12,10,1,14,5,0,9,4,3] [] Required := by
  refine priced 4 [(1,p 0x264a501c318818c2),(1,p 0x4c94a018c6)] ?_
  decide +kernel

theorem step432010 : Forces 13 101 15 [2,6,0,12,10,1,0,5,14,9,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step403730 : Forces 13 101 14 [2,6,0,12,10,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step432007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432009⟩, True.intro⟩, step432010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348758 : Forces 13 101 13 [2,6,0,12,10,1,0,5,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step403730
  decide +kernel

theorem step348759 : Forces 13 101 13 [2,6,0,0,10,1,12,5,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step348760 : Forces 13 101 13 [2,6,0,0,10,1,0,5,12,9,4,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step252721 : Forces 13 101 12 [2,6,0,0,10,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step348756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348757⟩, step348758⟩, True.intro⟩, True.intro⟩, step348759⟩, True.intro⟩, step348760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165426 : Forces 13 101 11 [2,6,0,0,10,1,0,5,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step252721
  decide +kernel

theorem step165427 : Forces 13 101 11 [2,6,0,0,0,1,10,5,0,9,4,3] [] Required := by
  refine collision 5 8 9 12 16 ?_
  decide +kernel

theorem step165428 : Forces 13 101 11 [2,6,0,0,0,1,0,5,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99353 : Forces 13 101 10 [2,6,0,0,0,1,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step165423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165424⟩, step165425⟩, step165426⟩, True.intro⟩, step165427⟩, True.intro⟩, step165428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48730 : Forces 13 101 9 [2,6,0,0,0,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step99347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99348⟩, step99349⟩, step99350⟩, True.intro⟩, step99351⟩, True.intro⟩, step99352⟩, step99353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21374 : Forces 13 101 8 [2,6,0,0,0,1,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48730
  decide +kernel

theorem step9963 : Forces 13 101 7 [2,6,0,0,0,1,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21374
  decide +kernel

theorem step9964 : Forces 13 101 7 [2,0,6,0,0,1,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9965 : Forces 13 101 7 [2,0,0,6,0,1,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc4482906922082),(555,p 0x65931282649cc4472906922082),(556,p 0x65525282241cc3462904922082),(278,p 0x294a0a1082),(1111,p 0x1084)] ?_
  decide +kernel

theorem step9966 : Forces 13 101 7 [2,0,0,0,6,1,0,5,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9967 : Forces 13 101 7 [2,0,0,0,0,1,6,5,0,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step9968 : Forces 13 101 7 [2,0,0,0,0,1,0,5,6,0,4,3] [] Required := by
  refine priced 9999 [(180,p 0x64c524629064c3989a279a3082),(90,p 0x64c52462904c93989a269a3082),(721,p 0x64c52462904c939889a6922082),(270,p 0x1238a1082),(541,p 0x38a1082)] ?_
  decide +kernel

theorem step48731 : Forces 13 101 9 [2,0,0,0,0,1,0,5,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step48732 : Forces 13 101 9 [2,8,0,0,0,1,0,5,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step48733 : Forces 13 101 9 [2,0,8,0,0,1,0,5,0,6,4,3] [] Required := by
  refine priced 10001 [(517,p 0x1931282649cc44d1883122082),(345,p 0x192d282241cc3cd1883122082),(345,p 0x1525282241cc34d10830e1882),(345,p 0x1525282241cc34910830e1882),(345,p 0x25292241cc34910830e1882),(344,p 0xd10840a1082)] ?_
  decide +kernel

theorem step48734 : Forces 13 101 9 [2,0,0,8,0,1,0,5,0,6,4,3] [] Required := by
  refine priced 10001 [(385,p 0x1931282649cc4472906922082),(384,p 0x192d282241cc3c62904922082),(1154,p 0x1525282241cc34629048e1882)] ?_
  decide +kernel

theorem step48735 : Forces 13 101 9 [2,0,0,0,8,1,0,5,0,6,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931282649cc20e5226922082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step48736 : Forces 13 101 9 [2,0,0,0,0,1,8,5,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step48737 : Forces 13 101 9 [2,0,0,0,0,1,0,5,8,6,4,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step21375 : Forces 13 101 8 [2,0,0,0,0,1,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step48731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48732⟩, step48733⟩, step48734⟩, step48735⟩, True.intro⟩, step48736⟩, True.intro⟩, step48737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9969 : Forces 13 101 7 [2,0,0,0,0,1,0,5,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step21375
  decide +kernel

theorem step3954 : Forces 13 101 6 [2,0,0,0,0,1,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step9962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9963⟩, step9964⟩, step9965⟩, step9966⟩, True.intro⟩, step9967⟩, True.intro⟩, step9968⟩, step9969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9970 : Forces 13 101 7 [2,0,0,0,0,1,0,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step99354 : Forces 13 101 10 [2,6,0,0,0,1,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165429 : Forces 13 101 11 [2,6,9,0,0,1,0,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step165430 : Forces 13 101 11 [2,6,9,10,0,1,0,0,5,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step348761 : Forces 13 101 13 [2,6,9,0,10,1,0,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348762 : Forces 13 101 13 [2,6,9,12,10,1,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step432011 : Forces 13 101 15 [2,6,9,0,10,1,12,0,5,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432012 : Forces 13 101 15 [2,6,9,14,10,1,12,0,5,0,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step449244 : Forces 13 101 17 [2,6,9,0,10,1,12,14,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449245 : Forces 13 101 17 [2,6,9,16,10,1,12,14,5,0,4,3] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step449246 : Forces 13 101 17 [2,6,9,0,10,1,12,14,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step444483 : Forces 13 101 16 [2,6,9,0,10,1,12,14,5,0,4,3] [] Required := by
  refine splitGap ?_ step449244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432013 : Forces 13 101 15 [2,6,9,0,10,1,12,14,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step444483
  decide +kernel

theorem step432014 : Forces 13 101 15 [2,6,9,0,10,1,12,0,5,14,4,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step403731 : Forces 13 101 14 [2,6,9,0,10,1,12,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step432011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432013⟩, True.intro⟩, step432014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348763 : Forces 13 101 13 [2,6,9,0,10,1,12,0,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step403731
  decide +kernel

theorem step348764 : Forces 13 101 13 [2,6,9,0,10,1,0,12,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step348765 : Forces 13 101 13 [2,6,9,0,10,1,0,0,5,12,4,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step252722 : Forces 13 101 12 [2,6,9,0,10,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step348761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348762⟩, True.intro⟩, True.intro⟩, step348763⟩, step348764⟩, True.intro⟩, step348765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165431 : Forces 13 101 11 [2,6,9,0,10,1,0,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step252722
  decide +kernel

theorem step165432 : Forces 13 101 11 [2,6,9,0,0,1,10,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(833,p 0x314a)] ?_
  decide +kernel

theorem step165433 : Forces 13 101 11 [2,6,9,0,0,1,0,10,5,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step165434 : Forces 13 101 11 [2,6,9,0,0,1,0,0,5,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step99355 : Forces 13 101 10 [2,6,9,0,0,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step165429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165430⟩, step165431⟩, True.intro⟩, step165432⟩, step165433⟩, True.intro⟩, step165434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99356 : Forces 13 101 10 [2,6,0,9,0,1,0,0,5,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e394834418820c2)] ?_
  decide +kernel

theorem step252723 : Forces 13 101 12 [2,6,0,0,9,1,0,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step348766 : Forces 13 101 13 [2,6,11,0,9,1,0,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348767 : Forces 13 101 13 [2,6,11,12,9,1,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step432015 : Forces 13 101 15 [2,6,11,0,9,1,12,0,5,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432016 : Forces 13 101 15 [2,6,11,14,9,1,12,0,5,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x64c524c9283894184a0a),(417,p 0x64c5244a10)] ?_
  decide +kernel

theorem step432017 : Forces 13 101 15 [2,6,11,0,9,1,12,14,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step432018 : Forces 13 101 15 [2,6,11,0,9,1,12,0,5,14,4,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step403732 : Forces 13 101 14 [2,6,11,0,9,1,12,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step432015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432017⟩, True.intro⟩, step432018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348768 : Forces 13 101 13 [2,6,11,0,9,1,12,0,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step403732
  decide +kernel

theorem step348769 : Forces 13 101 13 [2,6,11,0,9,1,0,12,5,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step348770 : Forces 13 101 13 [2,6,11,0,9,1,0,0,5,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step252724 : Forces 13 101 12 [2,6,11,0,9,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step348766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348767⟩, True.intro⟩, True.intro⟩, step348768⟩, step348769⟩, True.intro⟩, step348770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252725 : Forces 13 101 12 [2,6,0,11,9,1,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c834618830c2),(147,p 0x19314932992730839439c834418820c2),(147,p 0x1931492e992730839439c834418820c2),(589,p 0xc98a49344839839ca24318818c2)] ?_
  decide +kernel

theorem step403733 : Forces 13 101 14 [2,6,0,0,9,1,11,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403734 : Forces 13 101 14 [2,6,13,0,9,1,11,0,5,0,4,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step403735 : Forces 13 101 14 [2,6,0,13,9,1,11,0,5,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a34418820c2),(1,p 0x3262924c841c420c24318818c2)] ?_
  decide +kernel

theorem step403736 : Forces 13 101 14 [2,6,0,0,9,1,11,13,5,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step403737 : Forces 13 101 14 [2,6,0,0,9,1,11,0,5,13,4,3] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step348771 : Forces 13 101 13 [2,6,0,0,9,1,11,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step403733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403734⟩, step403735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403736⟩, True.intro⟩, step403737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252726 : Forces 13 101 12 [2,6,0,0,9,1,11,0,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step348771
  decide +kernel

theorem step252727 : Forces 13 101 12 [2,6,0,0,9,1,0,11,5,0,4,3] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41528e612728f34618830c2),(263,p 0x19314918a41324e612728f34418820c2),(527,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step252728 : Forces 13 101 12 [2,6,0,0,9,1,0,0,5,11,4,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step165435 : Forces 13 101 11 [2,6,0,0,9,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step252723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252724⟩, step252725⟩, True.intro⟩, True.intro⟩, step252726⟩, step252727⟩, True.intro⟩, step252728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99357 : Forces 13 101 10 [2,6,0,0,9,1,0,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step165435
  decide +kernel

theorem step99358 : Forces 13 101 10 [2,6,0,0,0,1,9,0,5,0,4,3] [] Required := by
  refine priced 9999 [(81,p 0x32629264c41c620c4d33c718838c2),(1179,p 0x3262924c941c4a0c3cd24418820c2),(285,p 0x3262924c841c420c3cd24318818c2),(244,p 0x842069218c6),(81,p 0x69218c6),(244,p 0x629418c6)] ?_
  decide +kernel

theorem step99359 : Forces 13 101 10 [2,6,0,0,0,1,0,9,5,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d34418820c2)] ?_
  decide +kernel

theorem step99360 : Forces 13 101 10 [2,6,0,0,0,1,0,0,5,9,4,3] [] Required := by
  refine priced 10001 [(1667,p 0xaa241cc3cd24318818c2),(833,p 0x99e39cc34924318818c2)] ?_
  decide +kernel

theorem step48738 : Forces 13 101 9 [2,6,0,0,0,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step99354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99355⟩, step99356⟩, step99357⟩, True.intro⟩, step99358⟩, step99359⟩, True.intro⟩, step99360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21376 : Forces 13 101 8 [2,6,0,0,0,1,0,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48738
  decide +kernel

theorem step9971 : Forces 13 101 7 [2,6,0,0,0,1,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21376
  decide +kernel

theorem step48739 : Forces 13 101 9 [2,0,6,0,0,1,0,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step99361 : Forces 13 101 10 [2,8,6,0,0,1,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99362 : Forces 13 101 10 [2,8,6,9,0,1,0,0,5,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72903146)] ?_
  decide +kernel

theorem step99363 : Forces 13 101 10 [2,8,6,0,9,1,0,0,5,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99364 : Forces 13 101 10 [2,8,6,0,0,1,9,0,5,0,4,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99365 : Forces 13 101 10 [2,8,6,0,0,1,0,9,5,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step99366 : Forces 13 101 10 [2,8,6,0,0,1,0,0,5,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step48740 : Forces 13 101 9 [2,8,6,0,0,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step99361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99362⟩, step99363⟩, True.intro⟩, step99364⟩, step99365⟩, True.intro⟩, step99366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48741 : Forces 13 101 9 [2,0,6,8,0,1,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1250,p 0x32629255324e61e314818a3122082),(313,p 0x3252924d11ce61a294814a3122082),(312,p 0x44739c1884)] ?_
  decide +kernel

theorem step48742 : Forces 13 101 9 [2,0,6,0,8,1,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(364,p 0x32629265528e612728f1c831a3082),(60,p 0x32629265324e612728f18831a3082),(243,p 0x32629265324e610728d1883122082),(545,p 0x3262924d120e60e728d10830e1882),(2121,p 0x1084)] ?_
  decide +kernel

theorem step48743 : Forces 13 101 9 [2,0,6,0,0,1,8,0,5,0,4,3] [] Required := by
  refine priced 10000 [(156,p 0x32629254941c4a0c44d1883122082),(938,p 0x32629254941c4a0c3cd1883122082),(156,p 0x3262924c941c4a0c3cb1483122082),(156,p 0x3262924c941c420c3c910830e1882),(469,p 0xa528421018a50e1882)] ?_
  decide +kernel

theorem step48744 : Forces 13 101 9 [2,0,6,0,0,1,0,8,5,0,4,3] [] Required := by
  refine priced 10002 [(86,p 0x32629231482649cc4d11c831a3082),(948,p 0x32629231482649cc44d1883122082),(87,p 0x3262922d482649cc44d1883122082),(172,p 0x2241cc34910830e1882)] ?_
  decide +kernel

theorem step48745 : Forces 13 101 9 [2,0,6,0,0,1,0,0,5,8,4,3] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d11c831a3082),(128,p 0xcae59cc45118831a3082),(45,p 0xcaa51cc44f18831a3082),(21,p 0xca241cc44f1883122082),(12,p 0xca241cc44d1083122082),(145,p 0xca241cc3cd1083122082),(762,p 0xaa241cc3cd1083122082),(21,p 0xaa241cc3cd10830e1882),(157,p 0x2a890730f18840e1882),(20,p 0x26890730f18840e1882),(140,p 0x22890730f18840e1882),(66,p 0x22890730d10840e1882),(140,p 0x2278e730d10840e1882)] ?_
  decide +kernel

theorem step21377 : Forces 13 101 8 [2,0,6,0,0,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step48739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48740⟩, True.intro⟩, step48741⟩, step48742⟩, True.intro⟩, step48743⟩, step48744⟩, True.intro⟩, step48745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9972 : Forces 13 101 7 [2,0,6,0,0,1,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21377
  decide +kernel

theorem step9973 : Forces 13 101 7 [2,0,0,6,0,1,0,0,5,0,4,3] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step9974 : Forces 13 101 7 [2,0,0,0,6,1,0,0,5,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9975 : Forces 13 101 7 [2,0,0,0,0,1,6,0,5,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step9976 : Forces 13 101 7 [2,0,0,0,0,1,0,6,5,0,4,3] [] Required := by
  refine priced 9999 [(180,p 0x64c524629064c3989a279a3082),(90,p 0x64c52462904c93989a269a3082),(721,p 0x64c52462904c939889a6922082),(270,p 0x1238a1082),(541,p 0x38a1082)] ?_
  decide +kernel

theorem step9977 : Forces 13 101 7 [2,0,0,0,0,1,0,0,5,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step3955 : Forces 13 101 6 [2,0,0,0,0,1,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step9970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9971⟩, step9972⟩, step9973⟩, step9974⟩, True.intro⟩, step9975⟩, step9976⟩, True.intro⟩, step9977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3956 : Forces 13 101 6 [2,0,0,0,0,1,0,0,0,5,4,3] [] Required := by
  refine priced 10001 [(714,p 0x65544839879a4922082),(715,p 0x65344839879a48e1882),(714,p 0x55344839869a48e1882)] ?_
  decide +kernel

end Pure13L101
