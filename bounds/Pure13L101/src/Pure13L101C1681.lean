import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89434 : Forces 13 101 10 [1,7,6,0,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step89435 : Forces 13 101 10 [1,7,6,9,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x65325282279a2948),(1,p 0x154c94a079a294a)] ?_
  decide +kernel

theorem step152212 : Forces 13 101 11 [1,7,6,0,9,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step152213 : Forces 13 101 11 [1,7,6,10,9,0,0,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step232812 : Forces 13 101 12 [1,7,6,0,9,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step327610 : Forces 13 101 13 [1,7,6,11,9,10,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327611 : Forces 13 101 13 [1,7,6,11,9,10,12,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step442845 : Forces 13 101 16 [1,7,6,11,9,10,0,4,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442846 : Forces 13 101 16 [1,7,6,11,9,10,15,4,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442847 : Forces 13 101 16 [1,7,6,11,9,10,0,4,12,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427895 : Forces 13 101 15 [1,7,6,11,9,10,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step442845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442846⟩, True.intro⟩, True.intro⟩, step442847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393647 : Forces 13 101 14 [1,7,6,11,9,10,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427895
  decide +kernel

theorem step327612 : Forces 13 101 13 [1,7,6,11,9,10,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393647
  decide +kernel

theorem step327613 : Forces 13 101 13 [1,7,6,11,9,10,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232813 : Forces 13 101 12 [1,7,6,11,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327611⟩, True.intro⟩, step327612⟩, step327613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327614 : Forces 13 101 13 [1,7,6,0,9,10,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step327615 : Forces 13 101 13 [1,7,6,12,9,10,11,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step450406 : Forces 13 101 18 [1,7,6,0,9,10,11,4,12,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450407 : Forces 13 101 18 [1,7,6,17,9,10,11,4,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step450408 : Forces 13 101 18 [1,7,6,0,9,10,11,4,12,17,3,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step448777 : Forces 13 101 17 [1,7,6,0,9,10,11,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step450406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442848 : Forces 13 101 16 [1,7,6,0,9,10,11,4,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448777
  decide +kernel

theorem step427896 : Forces 13 101 15 [1,7,6,0,9,10,11,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step442848
  decide +kernel

theorem step393648 : Forces 13 101 14 [1,7,6,0,9,10,11,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427896
  decide +kernel

theorem step327616 : Forces 13 101 13 [1,7,6,0,9,10,11,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393648
  decide +kernel

theorem step327617 : Forces 13 101 13 [1,7,6,0,9,10,11,4,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232814 : Forces 13 101 12 [1,7,6,0,9,10,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327616⟩, step327617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327618 : Forces 13 101 13 [1,7,6,0,9,10,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step448778 : Forces 13 101 17 [1,7,6,12,9,10,0,4,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448779 : Forces 13 101 17 [1,7,6,12,9,10,16,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step448780 : Forces 13 101 17 [1,7,6,12,9,10,0,4,11,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step442849 : Forces 13 101 16 [1,7,6,12,9,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step448778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448779⟩, True.intro⟩, True.intro⟩, step448780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427897 : Forces 13 101 15 [1,7,6,12,9,10,0,4,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step442849
  decide +kernel

theorem step393649 : Forces 13 101 14 [1,7,6,12,9,10,0,4,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427897
  decide +kernel

theorem step327619 : Forces 13 101 13 [1,7,6,12,9,10,0,4,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393649
  decide +kernel

theorem step450409 : Forces 13 101 18 [1,7,6,0,9,10,12,4,11,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450410 : Forces 13 101 18 [1,7,6,17,9,10,12,4,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step450411 : Forces 13 101 18 [1,7,6,0,9,10,12,4,11,17,3,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step448781 : Forces 13 101 17 [1,7,6,0,9,10,12,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step450409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442850 : Forces 13 101 16 [1,7,6,0,9,10,12,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step448781
  decide +kernel

theorem step427898 : Forces 13 101 15 [1,7,6,0,9,10,12,4,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step442850
  decide +kernel

theorem step393650 : Forces 13 101 14 [1,7,6,0,9,10,12,4,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427898
  decide +kernel

theorem step327620 : Forces 13 101 13 [1,7,6,0,9,10,12,4,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393650
  decide +kernel

theorem step327621 : Forces 13 101 13 [1,7,6,0,9,10,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232815 : Forces 13 101 12 [1,7,6,0,9,10,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327619⟩, True.intro⟩, True.intro⟩, step327620⟩, True.intro⟩, True.intro⟩, step327621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232816 : Forces 13 101 12 [1,7,6,0,9,10,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step152214 : Forces 13 101 11 [1,7,6,0,9,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232813⟩, True.intro⟩, True.intro⟩, step232814⟩, True.intro⟩, step232815⟩, step232816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152215 : Forces 13 101 11 [1,7,6,0,9,0,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step152216 : Forces 13 101 11 [1,7,6,0,9,0,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step152217 : Forces 13 101 11 [1,7,6,0,9,0,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step89436 : Forces 13 101 10 [1,7,6,0,9,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152213⟩, True.intro⟩, step152214⟩, step152215⟩, True.intro⟩, step152216⟩, step152217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152218 : Forces 13 101 11 [1,7,6,0,0,9,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step232817 : Forces 13 101 12 [1,7,6,10,0,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step327622 : Forces 13 101 13 [1,7,6,10,11,9,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327623 : Forces 13 101 13 [1,7,6,10,11,9,12,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step327624 : Forces 13 101 13 [1,7,6,10,11,9,0,4,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step327625 : Forces 13 101 13 [1,7,6,10,11,9,0,4,0,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x1725282241cc)] ?_
  decide +kernel

theorem step232818 : Forces 13 101 12 [1,7,6,10,11,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327623⟩, True.intro⟩, step327624⟩, step327625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232819 : Forces 13 101 12 [1,7,6,10,0,9,11,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step327626 : Forces 13 101 13 [1,7,6,10,0,9,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step450412 : Forces 13 101 18 [1,7,6,10,12,9,0,4,11,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450413 : Forces 13 101 18 [1,7,6,10,12,9,17,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step450414 : Forces 13 101 18 [1,7,6,10,12,9,0,4,11,17,3,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step448782 : Forces 13 101 17 [1,7,6,10,12,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step450412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450413⟩, True.intro⟩, True.intro⟩, step450414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442851 : Forces 13 101 16 [1,7,6,10,12,9,0,4,11,0,3,2] [] Required := by
  refine advance 2 4 ?_ step448782
  decide +kernel

theorem step427899 : Forces 13 101 15 [1,7,6,10,12,9,0,4,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step442851
  decide +kernel

theorem step393651 : Forces 13 101 14 [1,7,6,10,12,9,0,4,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427899
  decide +kernel

theorem step327627 : Forces 13 101 13 [1,7,6,10,12,9,0,4,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393651
  decide +kernel

theorem step327628 : Forces 13 101 13 [1,7,6,10,0,9,12,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step327629 : Forces 13 101 13 [1,7,6,10,0,9,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232820 : Forces 13 101 12 [1,7,6,10,0,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327627⟩, True.intro⟩, step327628⟩, True.intro⟩, True.intro⟩, step327629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232821 : Forces 13 101 12 [1,7,6,10,0,9,0,4,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step152219 : Forces 13 101 11 [1,7,6,10,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232818⟩, True.intro⟩, step232819⟩, True.intro⟩, step232820⟩, step232821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232822 : Forces 13 101 12 [1,7,6,0,10,9,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step327630 : Forces 13 101 13 [1,7,6,11,10,9,0,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step327631 : Forces 13 101 13 [1,7,6,11,10,9,12,4,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step442852 : Forces 13 101 16 [1,7,6,11,10,9,0,4,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step442853 : Forces 13 101 16 [1,7,6,11,10,9,15,4,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442854 : Forces 13 101 16 [1,7,6,11,10,9,0,4,12,15,3,2] [] Required := by
  refine collision 3 6 8 11 30 ?_
  decide +kernel

theorem step427900 : Forces 13 101 15 [1,7,6,11,10,9,0,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step442852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442853⟩, True.intro⟩, True.intro⟩, step442854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393652 : Forces 13 101 14 [1,7,6,11,10,9,0,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427900
  decide +kernel

theorem step327632 : Forces 13 101 13 [1,7,6,11,10,9,0,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393652
  decide +kernel

theorem step327633 : Forces 13 101 13 [1,7,6,11,10,9,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232823 : Forces 13 101 12 [1,7,6,11,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327631⟩, True.intro⟩, step327632⟩, step327633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327634 : Forces 13 101 13 [1,7,6,0,10,9,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step327635 : Forces 13 101 13 [1,7,6,12,10,9,11,4,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a50),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step450415 : Forces 13 101 18 [1,7,6,0,10,9,11,4,12,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450416 : Forces 13 101 18 [1,7,6,17,10,9,11,4,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step450417 : Forces 13 101 18 [1,7,6,0,10,9,11,4,12,17,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step448783 : Forces 13 101 17 [1,7,6,0,10,9,11,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step450415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442855 : Forces 13 101 16 [1,7,6,0,10,9,11,4,12,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448783
  decide +kernel

theorem step427901 : Forces 13 101 15 [1,7,6,0,10,9,11,4,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step442855
  decide +kernel

theorem step393653 : Forces 13 101 14 [1,7,6,0,10,9,11,4,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427901
  decide +kernel

theorem step327636 : Forces 13 101 13 [1,7,6,0,10,9,11,4,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393653
  decide +kernel

theorem step327637 : Forces 13 101 13 [1,7,6,0,10,9,11,4,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step232824 : Forces 13 101 12 [1,7,6,0,10,9,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327636⟩, step327637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327638 : Forces 13 101 13 [1,7,6,0,10,9,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step448784 : Forces 13 101 17 [1,7,6,12,10,9,0,4,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448785 : Forces 13 101 17 [1,7,6,12,10,9,16,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step448786 : Forces 13 101 17 [1,7,6,12,10,9,0,4,11,16,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step442856 : Forces 13 101 16 [1,7,6,12,10,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step448784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448785⟩, True.intro⟩, True.intro⟩, step448786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427902 : Forces 13 101 15 [1,7,6,12,10,9,0,4,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step442856
  decide +kernel

theorem step393654 : Forces 13 101 14 [1,7,6,12,10,9,0,4,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427902
  decide +kernel

theorem step327639 : Forces 13 101 13 [1,7,6,12,10,9,0,4,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393654
  decide +kernel

theorem step450418 : Forces 13 101 18 [1,7,6,0,10,9,12,4,11,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450419 : Forces 13 101 18 [1,7,6,17,10,9,12,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step450420 : Forces 13 101 18 [1,7,6,0,10,9,12,4,11,17,3,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step448787 : Forces 13 101 17 [1,7,6,0,10,9,12,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step450418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442857 : Forces 13 101 16 [1,7,6,0,10,9,12,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step448787
  decide +kernel

theorem step427903 : Forces 13 101 15 [1,7,6,0,10,9,12,4,11,0,3,2] [] Required := by
  refine advance 7 9 ?_ step442857
  decide +kernel

theorem step393655 : Forces 13 101 14 [1,7,6,0,10,9,12,4,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step427903
  decide +kernel

theorem step327640 : Forces 13 101 13 [1,7,6,0,10,9,12,4,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step393655
  decide +kernel

theorem step327641 : Forces 13 101 13 [1,7,6,0,10,9,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step232825 : Forces 13 101 12 [1,7,6,0,10,9,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step327638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327639⟩, True.intro⟩, True.intro⟩, step327640⟩, True.intro⟩, True.intro⟩, step327641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232826 : Forces 13 101 12 [1,7,6,0,10,9,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step152220 : Forces 13 101 11 [1,7,6,0,10,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232823⟩, True.intro⟩, True.intro⟩, step232824⟩, True.intro⟩, step232825⟩, step232826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152221 : Forces 13 101 11 [1,7,6,0,0,9,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step152222 : Forces 13 101 11 [1,7,6,0,0,9,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step152223 : Forces 13 101 11 [1,7,6,0,0,9,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step89437 : Forces 13 101 10 [1,7,6,0,0,9,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152219⟩, step152220⟩, True.intro⟩, step152221⟩, True.intro⟩, step152222⟩, step152223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89438 : Forces 13 101 10 [1,7,6,0,0,0,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step89439 : Forces 13 101 10 [1,7,6,0,0,0,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step89440 : Forces 13 101 10 [1,7,6,0,0,0,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step43045 : Forces 13 101 9 [1,7,6,0,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89435⟩, step89436⟩, step89437⟩, step89438⟩, True.intro⟩, step89439⟩, step89440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19303 : Forces 13 101 8 [1,7,6,0,0,0,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43045
  decide +kernel

theorem step43046 : Forces 13 101 9 [1,0,6,7,0,0,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step43047 : Forces 13 101 9 [1,8,6,7,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282279a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step43048 : Forces 13 101 9 [1,0,6,7,8,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(1000,p 0x32c989413448314398818c3162882),(333,p 0xca64a504cf18c5122082)] ?_
  decide +kernel

theorem step89441 : Forces 13 101 10 [1,0,6,7,0,8,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step232827 : Forces 13 101 12 [1,9,6,7,0,8,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step232828 : Forces 13 101 12 [1,9,6,7,11,8,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step232829 : Forces 13 101 12 [1,9,6,7,0,8,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232830 : Forces 13 101 12 [1,9,6,7,0,8,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232831 : Forces 13 101 12 [1,9,6,7,0,8,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152224 : Forces 13 101 11 [1,9,6,7,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232828⟩, True.intro⟩, step232829⟩, True.intro⟩, step232830⟩, step232831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89442 : Forces 13 101 10 [1,9,6,7,0,8,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152224
  decide +kernel

theorem step89443 : Forces 13 101 10 [1,0,6,7,9,8,0,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step89444 : Forces 13 101 10 [1,0,6,7,0,8,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step89445 : Forces 13 101 10 [1,0,6,7,0,8,0,4,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step152225 : Forces 13 101 11 [1,0,6,7,0,8,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step152226 : Forces 13 101 11 [1,10,6,7,0,8,0,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step152227 : Forces 13 101 11 [1,0,6,7,10,8,0,4,0,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step152228 : Forces 13 101 11 [1,0,6,7,0,8,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152229 : Forces 13 101 11 [1,0,6,7,0,8,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89446 : Forces 13 101 10 [1,0,6,7,0,8,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152226⟩, True.intro⟩, True.intro⟩, step152227⟩, True.intro⟩, step152228⟩, True.intro⟩, step152229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43049 : Forces 13 101 9 [1,0,6,7,0,8,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89442⟩, True.intro⟩, True.intro⟩, step89443⟩, True.intro⟩, step89444⟩, True.intro⟩, step89445⟩, step89446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89447 : Forces 13 101 10 [1,0,6,7,0,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89448 : Forces 13 101 10 [1,9,6,7,0,0,8,4,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a079a2948),(1,p 0x55325281a294a)] ?_
  decide +kernel

theorem step152230 : Forces 13 101 11 [1,0,6,7,9,0,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152231 : Forces 13 101 11 [1,10,6,7,9,0,8,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step152232 : Forces 13 101 11 [1,0,6,7,9,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step152233 : Forces 13 101 11 [1,0,6,7,9,0,8,4,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step152234 : Forces 13 101 11 [1,0,6,7,9,0,8,4,0,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step89449 : Forces 13 101 10 [1,0,6,7,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152232⟩, True.intro⟩, True.intro⟩, step152233⟩, step152234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152235 : Forces 13 101 11 [1,0,6,7,0,9,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152236 : Forces 13 101 11 [1,10,6,7,0,9,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step152237 : Forces 13 101 11 [1,0,6,7,10,9,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step232832 : Forces 13 101 12 [1,0,6,7,0,9,8,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step232833 : Forces 13 101 12 [1,11,6,7,0,9,8,4,10,0,3,2] [] Required := by
  refine collision 0 2 6 8 12 ?_
  decide +kernel

theorem step232834 : Forces 13 101 12 [1,0,6,7,11,9,8,4,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step232835 : Forces 13 101 12 [1,0,6,7,0,9,8,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152238 : Forces 13 101 11 [1,0,6,7,0,9,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232833⟩, True.intro⟩, True.intro⟩, step232834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152239 : Forces 13 101 11 [1,0,6,7,0,9,8,4,0,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step89450 : Forces 13 101 10 [1,0,6,7,0,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152236⟩, True.intro⟩, True.intro⟩, step152237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152238⟩, step152239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89451 : Forces 13 101 10 [1,0,6,7,0,0,8,4,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step89452 : Forces 13 101 10 [1,0,6,7,0,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43050 : Forces 13 101 9 [1,0,6,7,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89448⟩, True.intro⟩, True.intro⟩, step89449⟩, step89450⟩, True.intro⟩, True.intro⟩, step89451⟩, step89452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89453 : Forces 13 101 10 [1,0,6,7,0,0,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step89454 : Forces 13 101 10 [1,9,6,7,0,0,0,4,8,0,3,2] [] Required := by
  refine priced 10001 [(870,p 0x19314918a4134cf18a40c51852882942),(434,p 0x325a924d13452902946),(435,p 0x89a294a),(870,p 0x1e318c)] ?_
  decide +kernel

theorem step89455 : Forces 13 101 10 [1,0,6,7,9,0,0,4,8,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step152240 : Forces 13 101 11 [1,0,6,7,0,9,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step152241 : Forces 13 101 11 [1,10,6,7,0,9,0,4,8,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0xc98a48c520992731118a40c51852882942),(286,p 0x3262922d482649cc3462902946),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step152242 : Forces 13 101 11 [1,0,6,7,10,9,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step152243 : Forces 13 101 11 [1,0,6,7,0,9,10,4,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5246290294722394818a3162882),(527,p 0x326292314822314818a3122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step152244 : Forces 13 101 11 [1,0,6,7,0,9,0,4,8,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step89456 : Forces 13 101 10 [1,0,6,7,0,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152241⟩, True.intro⟩, True.intro⟩, step152242⟩, True.intro⟩, step152243⟩, True.intro⟩, True.intro⟩, step152244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89457 : Forces 13 101 10 [1,0,6,7,0,0,9,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step89458 : Forces 13 101 10 [1,0,6,7,0,0,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43051 : Forces 13 101 9 [1,0,6,7,0,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89454⟩, True.intro⟩, True.intro⟩, step89455⟩, step89456⟩, step89457⟩, True.intro⟩, True.intro⟩, step89458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43052 : Forces 13 101 9 [1,0,6,7,0,0,0,4,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19304 : Forces 13 101 8 [1,0,6,7,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43047⟩, True.intro⟩, True.intro⟩, step43048⟩, step43049⟩, step43050⟩, True.intro⟩, step43051⟩, step43052⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
