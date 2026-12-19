import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62689 : Forces 13 101 10 [1,3,0,0,7,0,0,5,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62690 : Forces 13 101 10 [1,3,9,0,7,0,0,5,0,0,2,6] [] Required := by
  refine priced 9998 [(833,p 0x32c96941344831468c41852082902),(1667,p 0x2e99294113463142108)] ?_
  decide +kernel

theorem step115696 : Forces 13 101 11 [1,3,0,9,7,0,0,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step115697 : Forces 13 101 11 [1,3,10,9,7,0,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step183811 : Forces 13 101 12 [1,3,0,9,7,10,0,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step183812 : Forces 13 101 12 [1,3,11,9,7,10,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step183813 : Forces 13 101 12 [1,3,0,9,7,10,11,5,0,0,2,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step183814 : Forces 13 101 12 [1,3,0,9,7,10,0,5,11,0,2,6] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step271542 : Forces 13 101 13 [1,3,0,9,7,10,0,5,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step271543 : Forces 13 101 13 [1,3,12,9,7,10,0,5,0,11,2,6] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step271544 : Forces 13 101 13 [1,3,0,9,7,10,12,5,0,11,2,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step271545 : Forces 13 101 13 [1,3,0,9,7,10,0,5,12,11,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step183815 : Forces 13 101 12 [1,3,0,9,7,10,0,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step271542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271544⟩, True.intro⟩, step271545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115698 : Forces 13 101 11 [1,3,0,9,7,10,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183813⟩, True.intro⟩, step183814⟩, step183815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183816 : Forces 13 101 12 [1,3,0,9,7,0,10,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183817 : Forces 13 101 12 [1,3,11,9,7,0,10,5,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step271546 : Forces 13 101 13 [1,3,0,9,7,11,10,5,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271547 : Forces 13 101 13 [1,3,12,9,7,11,10,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271548 : Forces 13 101 13 [1,3,0,9,7,11,10,5,12,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step359483 : Forces 13 101 14 [1,3,0,9,7,11,10,5,0,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359484 : Forces 13 101 14 [1,3,13,9,7,11,10,5,0,12,2,6] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step359485 : Forces 13 101 14 [1,3,0,9,7,11,10,5,13,12,2,6] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step271549 : Forces 13 101 13 [1,3,0,9,7,11,10,5,0,12,2,6] [] Required := by
  refine splitGap ?_ step359483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183818 : Forces 13 101 12 [1,3,0,9,7,11,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step271546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271548⟩, step271549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183819 : Forces 13 101 12 [1,3,0,9,7,0,10,5,11,0,2,6] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step271550 : Forces 13 101 13 [1,3,0,9,7,0,10,5,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271551 : Forces 13 101 13 [1,3,12,9,7,0,10,5,0,11,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271552 : Forces 13 101 13 [1,3,0,9,7,12,10,5,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271553 : Forces 13 101 13 [1,3,0,9,7,0,10,5,12,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step183820 : Forces 13 101 12 [1,3,0,9,7,0,10,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step271550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271551⟩, True.intro⟩, True.intro⟩, step271552⟩, True.intro⟩, True.intro⟩, step271553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115699 : Forces 13 101 11 [1,3,0,9,7,0,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183817⟩, True.intro⟩, True.intro⟩, step183818⟩, True.intro⟩, True.intro⟩, step183819⟩, step183820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115700 : Forces 13 101 11 [1,3,0,9,7,0,0,5,10,0,2,6] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c9314398834518828c2),(172,p 0x19314918a4134c731431882c518828c2)] ?_
  decide +kernel

theorem step115701 : Forces 13 101 11 [1,3,0,9,7,0,0,5,0,10,2,6] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step62691 : Forces 13 101 10 [1,3,0,9,7,0,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115697⟩, True.intro⟩, True.intro⟩, step115698⟩, step115699⟩, True.intro⟩, step115700⟩, step115701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115702 : Forces 13 101 11 [1,3,0,0,7,9,0,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step183821 : Forces 13 101 12 [1,3,10,0,7,9,0,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step183822 : Forces 13 101 12 [1,3,10,11,7,9,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step183823 : Forces 13 101 12 [1,3,10,0,7,9,11,5,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183824 : Forces 13 101 12 [1,3,10,0,7,9,0,5,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183825 : Forces 13 101 12 [1,3,10,0,7,9,0,5,0,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115703 : Forces 13 101 11 [1,3,10,0,7,9,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183822⟩, True.intro⟩, True.intro⟩, step183823⟩, True.intro⟩, step183824⟩, step183825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183826 : Forces 13 101 12 [1,3,0,10,7,9,0,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step183827 : Forces 13 101 12 [1,3,11,10,7,9,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step183828 : Forces 13 101 12 [1,3,0,10,7,9,11,5,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183829 : Forces 13 101 12 [1,3,0,10,7,9,0,5,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step271554 : Forces 13 101 13 [1,3,0,10,7,9,0,5,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step271555 : Forces 13 101 13 [1,3,12,10,7,9,0,5,0,11,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step271556 : Forces 13 101 13 [1,3,0,10,7,9,12,5,0,11,2,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step271557 : Forces 13 101 13 [1,3,0,10,7,9,0,5,12,11,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step183830 : Forces 13 101 12 [1,3,0,10,7,9,0,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step271554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271556⟩, True.intro⟩, step271557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115704 : Forces 13 101 11 [1,3,0,10,7,9,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183828⟩, True.intro⟩, step183829⟩, step183830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183831 : Forces 13 101 12 [1,3,0,0,7,9,10,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183832 : Forces 13 101 12 [1,3,11,0,7,9,10,5,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step271558 : Forces 13 101 13 [1,3,0,11,7,9,10,5,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271559 : Forces 13 101 13 [1,3,12,11,7,9,10,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step271560 : Forces 13 101 13 [1,3,0,11,7,9,10,5,12,0,2,6] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step359486 : Forces 13 101 14 [1,3,0,11,7,9,10,5,0,12,2,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359487 : Forces 13 101 14 [1,3,13,11,7,9,10,5,0,12,2,6] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step359488 : Forces 13 101 14 [1,3,0,11,7,9,10,5,13,12,2,6] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step271561 : Forces 13 101 13 [1,3,0,11,7,9,10,5,0,12,2,6] [] Required := by
  refine splitGap ?_ step359486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183833 : Forces 13 101 12 [1,3,0,11,7,9,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step271558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271560⟩, step271561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183834 : Forces 13 101 12 [1,3,0,0,7,9,10,5,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step183835 : Forces 13 101 12 [1,3,0,0,7,9,10,5,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115705 : Forces 13 101 11 [1,3,0,0,7,9,10,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183832⟩, step183833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183834⟩, step183835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183836 : Forces 13 101 12 [1,3,0,0,7,9,0,5,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183837 : Forces 13 101 12 [1,3,11,0,7,9,0,5,10,0,2,6] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step183838 : Forces 13 101 12 [1,3,0,11,7,9,0,5,10,0,2,6] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step183839 : Forces 13 101 12 [1,3,0,0,7,9,11,5,10,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183840 : Forces 13 101 12 [1,3,0,0,7,9,0,5,10,11,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step115706 : Forces 13 101 11 [1,3,0,0,7,9,0,5,10,0,2,6] [] Required := by
  refine splitGap ?_ step183836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183837⟩, step183838⟩, True.intro⟩, True.intro⟩, step183839⟩, True.intro⟩, True.intro⟩, step183840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183841 : Forces 13 101 12 [1,3,0,0,7,9,0,5,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step183842 : Forces 13 101 12 [1,3,11,0,7,9,0,5,0,10,2,6] [] Required := by
  refine priced 9999 [(714,p 0x64c4a0990730839468c41852082902),(1429,p 0x264a504473982908),(357,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step183843 : Forces 13 101 12 [1,3,0,11,7,9,0,5,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step183844 : Forces 13 101 12 [1,3,0,0,7,9,11,5,0,10,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183845 : Forces 13 101 12 [1,3,0,0,7,9,0,5,11,10,2,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step115707 : Forces 13 101 11 [1,3,0,0,7,9,0,5,0,10,2,6] [] Required := by
  refine splitGap ?_ step183841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183842⟩, step183843⟩, True.intro⟩, True.intro⟩, step183844⟩, True.intro⟩, step183845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62692 : Forces 13 101 10 [1,3,0,0,7,9,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115703⟩, step115704⟩, True.intro⟩, True.intro⟩, step115705⟩, True.intro⟩, step115706⟩, step115707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115708 : Forces 13 101 11 [1,3,0,0,7,0,9,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115709 : Forces 13 101 11 [1,3,10,0,7,0,9,5,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step183846 : Forces 13 101 12 [1,3,0,10,7,0,9,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183847 : Forces 13 101 12 [1,3,11,10,7,0,9,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step271562 : Forces 13 101 13 [1,3,0,10,7,11,9,5,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271563 : Forces 13 101 13 [1,3,12,10,7,11,9,5,0,0,2,6] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step271564 : Forces 13 101 13 [1,3,0,10,7,11,9,5,12,0,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step271565 : Forces 13 101 13 [1,3,0,10,7,11,9,5,0,12,2,6] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step183848 : Forces 13 101 12 [1,3,0,10,7,11,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step271562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271564⟩, step271565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183849 : Forces 13 101 12 [1,3,0,10,7,0,9,5,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step271566 : Forces 13 101 13 [1,3,0,10,7,0,9,5,0,11,2,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271567 : Forces 13 101 13 [1,3,12,10,7,0,9,5,0,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step271568 : Forces 13 101 13 [1,3,0,10,7,12,9,5,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step271569 : Forces 13 101 13 [1,3,0,10,7,0,9,5,12,11,2,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step183850 : Forces 13 101 12 [1,3,0,10,7,0,9,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step271566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271567⟩, True.intro⟩, True.intro⟩, step271568⟩, True.intro⟩, True.intro⟩, step271569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115710 : Forces 13 101 11 [1,3,0,10,7,0,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183847⟩, True.intro⟩, True.intro⟩, step183848⟩, True.intro⟩, True.intro⟩, step183849⟩, step183850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183851 : Forces 13 101 12 [1,3,0,0,7,10,9,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183852 : Forces 13 101 12 [1,3,11,0,7,10,9,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step271570 : Forces 13 101 13 [1,3,0,11,7,10,9,5,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271571 : Forces 13 101 13 [1,3,12,11,7,10,9,5,0,0,2,6] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step271572 : Forces 13 101 13 [1,3,0,11,7,10,9,5,12,0,2,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step271573 : Forces 13 101 13 [1,3,0,11,7,10,9,5,0,12,2,6] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step183853 : Forces 13 101 12 [1,3,0,11,7,10,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step271570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271572⟩, step271573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183854 : Forces 13 101 12 [1,3,0,0,7,10,9,5,11,0,2,6] [] Required := by
  refine priced 10004 [(345,p 0x326292314816a39134618830c2),(460,p 0x326292314816a38f2c518828c2),(574,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step183855 : Forces 13 101 12 [1,3,0,0,7,10,9,5,0,11,2,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step115711 : Forces 13 101 11 [1,3,0,0,7,10,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183852⟩, step183853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183854⟩, step183855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115712 : Forces 13 101 11 [1,3,0,0,7,0,9,5,10,0,2,6] [] Required := by
  refine priced 9999 [(794,p 0x19314918a40b51c992628f2c518828c2),(158,p 0xc98a48b520990628f2c518828c2),(159,p 0xe63091c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step183856 : Forces 13 101 12 [1,3,0,0,7,0,9,5,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step183857 : Forces 13 101 12 [1,3,11,0,7,0,9,5,0,10,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step183858 : Forces 13 101 12 [1,3,0,11,7,0,9,5,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step183859 : Forces 13 101 12 [1,3,0,0,7,11,9,5,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step183860 : Forces 13 101 12 [1,3,0,0,7,0,9,5,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step115713 : Forces 13 101 11 [1,3,0,0,7,0,9,5,0,10,2,6] [] Required := by
  refine splitGap ?_ step183856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183857⟩, step183858⟩, True.intro⟩, step183859⟩, True.intro⟩, True.intro⟩, step183860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62693 : Forces 13 101 10 [1,3,0,0,7,0,9,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115709⟩, step115710⟩, True.intro⟩, step115711⟩, True.intro⟩, True.intro⟩, step115712⟩, step115713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62694 : Forces 13 101 10 [1,3,0,0,7,0,0,5,9,0,2,6] [] Required := by
  refine priced 9 [(1,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step115714 : Forces 13 101 11 [1,3,0,0,7,0,0,5,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step115715 : Forces 13 101 11 [1,3,10,0,7,0,0,5,0,9,2,6] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step115716 : Forces 13 101 11 [1,3,0,10,7,0,0,5,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step115717 : Forces 13 101 11 [1,3,0,0,7,10,0,5,0,9,2,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step271574 : Forces 13 101 13 [1,3,0,0,7,0,10,5,0,9,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step271575 : Forces 13 101 13 [1,3,12,0,7,0,10,5,0,9,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step359489 : Forces 13 101 14 [1,3,0,12,7,0,10,5,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359490 : Forces 13 101 14 [1,3,13,12,7,0,10,5,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409319 : Forces 13 101 15 [1,3,0,12,7,13,10,5,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409320 : Forces 13 101 15 [1,3,14,12,7,13,10,5,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409321 : Forces 13 101 15 [1,3,0,12,7,13,10,5,14,9,2,6] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step359491 : Forces 13 101 14 [1,3,0,12,7,13,10,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step409319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359492 : Forces 13 101 14 [1,3,0,12,7,0,10,5,13,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step271576 : Forces 13 101 13 [1,3,0,12,7,0,10,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step359489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359490⟩, True.intro⟩, True.intro⟩, step359491⟩, True.intro⟩, True.intro⟩, step359492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359493 : Forces 13 101 14 [1,3,0,0,7,12,10,5,0,9,2,6] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step359494 : Forces 13 101 14 [1,3,13,0,7,12,10,5,0,9,2,6] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409322 : Forces 13 101 15 [1,3,0,13,7,12,10,5,0,9,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409323 : Forces 13 101 15 [1,3,14,13,7,12,10,5,0,9,2,6] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409324 : Forces 13 101 15 [1,3,0,13,7,12,10,5,14,9,2,6] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step359495 : Forces 13 101 14 [1,3,0,13,7,12,10,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step409322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359496 : Forces 13 101 14 [1,3,0,0,7,12,10,5,13,9,2,6] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step271577 : Forces 13 101 13 [1,3,0,0,7,12,10,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step359493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359494⟩, step359495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271578 : Forces 13 101 13 [1,3,0,0,7,0,10,5,12,9,2,6] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step183861 : Forces 13 101 12 [1,3,0,0,7,0,10,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step271574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271575⟩, step271576⟩, True.intro⟩, step271577⟩, True.intro⟩, True.intro⟩, step271578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115718 : Forces 13 101 11 [1,3,0,0,7,0,10,5,0,9,2,6] [] Required := by
  refine advance 9 11 ?_ step183861
  decide +kernel

theorem step115719 : Forces 13 101 11 [1,3,0,0,7,0,0,5,10,9,2,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62695 : Forces 13 101 10 [1,3,0,0,7,0,0,5,0,9,2,6] [] Required := by
  refine splitGap ?_ step115714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115715⟩, step115716⟩, True.intro⟩, step115717⟩, step115718⟩, True.intro⟩, step115719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29465 : Forces 13 101 9 [1,3,0,0,7,0,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step62689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62690⟩, step62691⟩, True.intro⟩, step62692⟩, step62693⟩, True.intro⟩, step62694⟩, step62695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13567 : Forces 13 101 8 [1,3,0,0,7,0,0,5,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29465
  decide +kernel

end Pure13L101
