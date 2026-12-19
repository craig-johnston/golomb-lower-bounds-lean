import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152182 : Forces 13 101 11 [1,6,0,0,0,9,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step232776 : Forces 13 101 12 [1,6,10,0,0,9,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step393591 : Forces 13 101 14 [1,6,10,11,0,9,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427841 : Forces 13 101 15 [1,6,10,11,13,9,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427842 : Forces 13 101 15 [1,6,10,11,13,9,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step427843 : Forces 13 101 15 [1,6,10,11,13,9,0,4,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393592 : Forces 13 101 14 [1,6,10,11,13,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427842⟩, True.intro⟩, True.intro⟩, step427843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393593 : Forces 13 101 14 [1,6,10,11,0,9,13,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393594 : Forces 13 101 14 [1,6,10,11,0,9,0,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327567 : Forces 13 101 13 [1,6,10,11,0,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393592⟩, True.intro⟩, step393593⟩, True.intro⟩, True.intro⟩, step393594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232777 : Forces 13 101 12 [1,6,10,11,0,9,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327567
  decide +kernel

theorem step393595 : Forces 13 101 14 [1,6,10,0,11,9,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427844 : Forces 13 101 15 [1,6,10,13,11,9,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427845 : Forces 13 101 15 [1,6,10,13,11,9,14,4,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step427846 : Forces 13 101 15 [1,6,10,13,11,9,0,4,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393596 : Forces 13 101 14 [1,6,10,13,11,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427845⟩, True.intro⟩, True.intro⟩, step427846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393597 : Forces 13 101 14 [1,6,10,0,11,9,13,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393598 : Forces 13 101 14 [1,6,10,0,11,9,0,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327568 : Forces 13 101 13 [1,6,10,0,11,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393596⟩, True.intro⟩, True.intro⟩, step393597⟩, True.intro⟩, True.intro⟩, step393598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232778 : Forces 13 101 12 [1,6,10,0,11,9,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327568
  decide +kernel

theorem step393599 : Forces 13 101 14 [1,6,10,0,0,9,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step393600 : Forces 13 101 14 [1,6,10,13,0,9,11,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step427847 : Forces 13 101 15 [1,6,10,0,13,9,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427848 : Forces 13 101 15 [1,6,10,14,13,9,11,4,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427849 : Forces 13 101 15 [1,6,10,0,13,9,11,4,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393601 : Forces 13 101 14 [1,6,10,0,13,9,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393602 : Forces 13 101 14 [1,6,10,0,0,9,11,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327569 : Forces 13 101 13 [1,6,10,0,0,9,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393600⟩, step393601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232779 : Forces 13 101 12 [1,6,10,0,0,9,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327569
  decide +kernel

theorem step232780 : Forces 13 101 12 [1,6,10,0,0,9,0,4,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152183 : Forces 13 101 11 [1,6,10,0,0,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232777⟩, step232778⟩, True.intro⟩, step232779⟩, True.intro⟩, True.intro⟩, step232780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232781 : Forces 13 101 12 [1,6,0,10,0,9,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393603 : Forces 13 101 14 [1,6,11,10,0,9,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427850 : Forces 13 101 15 [1,6,11,10,13,9,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427851 : Forces 13 101 15 [1,6,11,10,13,9,14,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step427852 : Forces 13 101 15 [1,6,11,10,13,9,0,4,8,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step393604 : Forces 13 101 14 [1,6,11,10,13,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427851⟩, True.intro⟩, True.intro⟩, step427852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393605 : Forces 13 101 14 [1,6,11,10,0,9,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393606 : Forces 13 101 14 [1,6,11,10,0,9,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327570 : Forces 13 101 13 [1,6,11,10,0,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393604⟩, True.intro⟩, step393605⟩, True.intro⟩, True.intro⟩, step393606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232782 : Forces 13 101 12 [1,6,11,10,0,9,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327570
  decide +kernel

theorem step393607 : Forces 13 101 14 [1,6,0,10,11,9,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393608 : Forces 13 101 14 [1,6,13,10,11,9,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427853 : Forces 13 101 15 [1,6,0,10,11,9,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427854 : Forces 13 101 15 [1,6,14,10,11,9,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step427855 : Forces 13 101 15 [1,6,0,10,11,9,13,4,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393609 : Forces 13 101 14 [1,6,0,10,11,9,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393610 : Forces 13 101 14 [1,6,0,10,11,9,0,4,8,13,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step327571 : Forces 13 101 13 [1,6,0,10,11,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393609⟩, True.intro⟩, True.intro⟩, step393610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232783 : Forces 13 101 12 [1,6,0,10,11,9,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327571
  decide +kernel

theorem step393611 : Forces 13 101 14 [1,6,0,10,0,9,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393612 : Forces 13 101 14 [1,6,13,10,0,9,11,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step393613 : Forces 13 101 14 [1,6,0,10,13,9,11,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step393614 : Forces 13 101 14 [1,6,0,10,0,9,11,4,8,13,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step327572 : Forces 13 101 13 [1,6,0,10,0,9,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393612⟩, True.intro⟩, step393613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232784 : Forces 13 101 12 [1,6,0,10,0,9,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327572
  decide +kernel

theorem step232785 : Forces 13 101 12 [1,6,0,10,0,9,0,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step152184 : Forces 13 101 11 [1,6,0,10,0,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232782⟩, True.intro⟩, step232783⟩, True.intro⟩, step232784⟩, True.intro⟩, True.intro⟩, step232785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232786 : Forces 13 101 12 [1,6,0,0,10,9,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step393615 : Forces 13 101 14 [1,6,11,0,10,9,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427856 : Forces 13 101 15 [1,6,11,13,10,9,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427857 : Forces 13 101 15 [1,6,11,13,10,9,14,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step427858 : Forces 13 101 15 [1,6,11,13,10,9,0,4,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393616 : Forces 13 101 14 [1,6,11,13,10,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427857⟩, True.intro⟩, True.intro⟩, step427858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393617 : Forces 13 101 14 [1,6,11,0,10,9,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393618 : Forces 13 101 14 [1,6,11,0,10,9,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327573 : Forces 13 101 13 [1,6,11,0,10,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393616⟩, True.intro⟩, True.intro⟩, step393617⟩, True.intro⟩, True.intro⟩, step393618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232787 : Forces 13 101 12 [1,6,11,0,10,9,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327573
  decide +kernel

theorem step393619 : Forces 13 101 14 [1,6,0,11,10,9,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393620 : Forces 13 101 14 [1,6,13,11,10,9,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427859 : Forces 13 101 15 [1,6,0,11,10,9,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427860 : Forces 13 101 15 [1,6,14,11,10,9,13,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step427861 : Forces 13 101 15 [1,6,0,11,10,9,13,4,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393621 : Forces 13 101 14 [1,6,0,11,10,9,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393622 : Forces 13 101 14 [1,6,0,11,10,9,0,4,8,13,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step327574 : Forces 13 101 13 [1,6,0,11,10,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393621⟩, True.intro⟩, True.intro⟩, step393622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232788 : Forces 13 101 12 [1,6,0,11,10,9,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327574
  decide +kernel

theorem step393623 : Forces 13 101 14 [1,6,0,0,10,9,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393624 : Forces 13 101 14 [1,6,13,0,10,9,11,4,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step393625 : Forces 13 101 14 [1,6,0,13,10,9,11,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step393626 : Forces 13 101 14 [1,6,0,0,10,9,11,4,8,13,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step327575 : Forces 13 101 13 [1,6,0,0,10,9,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393624⟩, step393625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232789 : Forces 13 101 12 [1,6,0,0,10,9,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327575
  decide +kernel

theorem step232790 : Forces 13 101 12 [1,6,0,0,10,9,0,4,8,11,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step152185 : Forces 13 101 11 [1,6,0,0,10,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232787⟩, step232788⟩, True.intro⟩, True.intro⟩, step232789⟩, True.intro⟩, True.intro⟩, step232790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232791 : Forces 13 101 12 [1,6,0,0,0,9,10,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step393627 : Forces 13 101 14 [1,6,11,0,0,9,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step393628 : Forces 13 101 14 [1,6,11,13,0,9,10,4,8,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step393629 : Forces 13 101 14 [1,6,11,0,13,9,10,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step393630 : Forces 13 101 14 [1,6,11,0,0,9,10,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327576 : Forces 13 101 13 [1,6,11,0,0,9,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393628⟩, step393629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232792 : Forces 13 101 12 [1,6,11,0,0,9,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327576
  decide +kernel

theorem step393631 : Forces 13 101 14 [1,6,0,11,0,9,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393632 : Forces 13 101 14 [1,6,13,11,0,9,10,4,8,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step393633 : Forces 13 101 14 [1,6,0,11,13,9,10,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step393634 : Forces 13 101 14 [1,6,0,11,0,9,10,4,8,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step327577 : Forces 13 101 13 [1,6,0,11,0,9,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393632⟩, True.intro⟩, step393633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232793 : Forces 13 101 12 [1,6,0,11,0,9,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327577
  decide +kernel

theorem step393635 : Forces 13 101 14 [1,6,0,0,11,9,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393636 : Forces 13 101 14 [1,6,13,0,11,9,10,4,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step442812 : Forces 13 101 16 [1,6,0,13,11,9,10,4,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442813 : Forces 13 101 16 [1,6,15,13,11,9,10,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step442814 : Forces 13 101 16 [1,6,0,13,11,9,10,4,8,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step427862 : Forces 13 101 15 [1,6,0,13,11,9,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step442812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393637 : Forces 13 101 14 [1,6,0,13,11,9,10,4,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427862
  decide +kernel

theorem step393638 : Forces 13 101 14 [1,6,0,0,11,9,10,4,8,13,3,2] [] Required := by
  refine collision 4 7 7 12 30 ?_
  decide +kernel

theorem step327578 : Forces 13 101 13 [1,6,0,0,11,9,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393636⟩, step393637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232794 : Forces 13 101 12 [1,6,0,0,11,9,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327578
  decide +kernel

theorem step232795 : Forces 13 101 12 [1,6,0,0,0,9,10,4,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152186 : Forces 13 101 11 [1,6,0,0,0,9,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232792⟩, step232793⟩, step232794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152187 : Forces 13 101 11 [1,6,0,0,0,9,0,4,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step89424 : Forces 13 101 10 [1,6,0,0,0,9,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152183⟩, step152184⟩, step152185⟩, True.intro⟩, step152186⟩, True.intro⟩, True.intro⟩, step152187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152188 : Forces 13 101 11 [1,6,0,0,0,0,9,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step152189 : Forces 13 101 11 [1,6,10,0,0,0,9,4,8,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step232796 : Forces 13 101 12 [1,6,0,10,0,0,9,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step232797 : Forces 13 101 12 [1,6,11,10,0,0,9,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step232798 : Forces 13 101 12 [1,6,0,10,11,0,9,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step232799 : Forces 13 101 12 [1,6,0,10,0,11,9,4,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629029472231482c418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step232800 : Forces 13 101 12 [1,6,0,10,0,0,9,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step152190 : Forces 13 101 11 [1,6,0,10,0,0,9,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232797⟩, True.intro⟩, step232798⟩, step232799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232801 : Forces 13 101 12 [1,6,0,0,10,0,9,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step427863 : Forces 13 101 15 [1,6,11,0,10,0,9,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427864 : Forces 13 101 15 [1,6,11,14,10,0,9,4,8,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c83143188)] ?_
  decide +kernel

theorem step442815 : Forces 13 101 16 [1,6,11,0,10,14,9,4,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442816 : Forces 13 101 16 [1,6,11,15,10,14,9,4,8,0,3,2] [] Required := by
  refine collision 0 4 4 7 33 ?_
  decide +kernel

theorem step442817 : Forces 13 101 16 [1,6,11,0,10,14,9,4,8,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step427865 : Forces 13 101 15 [1,6,11,0,10,14,9,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step442815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427866 : Forces 13 101 15 [1,6,11,0,10,0,9,4,8,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step393639 : Forces 13 101 14 [1,6,11,0,10,0,9,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427864⟩, True.intro⟩, step427865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327579 : Forces 13 101 13 [1,6,11,0,10,0,9,4,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393639
  decide +kernel

theorem step232802 : Forces 13 101 12 [1,6,11,0,10,0,9,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327579
  decide +kernel

theorem step232803 : Forces 13 101 12 [1,6,0,11,10,0,9,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step232804 : Forces 13 101 12 [1,6,0,0,10,11,9,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step232805 : Forces 13 101 12 [1,6,0,0,10,0,9,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step152191 : Forces 13 101 11 [1,6,0,0,10,0,9,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232802⟩, step232803⟩, True.intro⟩, step232804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152192 : Forces 13 101 11 [1,6,0,0,0,10,9,4,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e44d2c418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step152193 : Forces 13 101 11 [1,6,0,0,0,0,9,4,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89425 : Forces 13 101 10 [1,6,0,0,0,0,9,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152189⟩, step152190⟩, step152191⟩, step152192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89426 : Forces 13 101 10 [1,6,0,0,0,0,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step89427 : Forces 13 101 10 [1,6,0,0,0,0,0,4,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step89428 : Forces 13 101 10 [1,6,9,0,0,0,0,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291e6962108)] ?_
  decide +kernel

theorem step152194 : Forces 13 101 11 [1,6,0,9,0,0,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step152195 : Forces 13 101 11 [1,6,10,9,0,0,0,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a479a294a)] ?_
  decide +kernel

theorem step327580 : Forces 13 101 13 [1,6,0,9,10,0,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step327581 : Forces 13 101 13 [1,6,12,9,10,0,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step427867 : Forces 13 101 15 [1,6,0,9,10,12,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442818 : Forces 13 101 16 [1,6,14,9,10,12,0,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442819 : Forces 13 101 16 [1,6,14,9,10,12,15,4,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step442820 : Forces 13 101 16 [1,6,14,9,10,12,0,4,15,8,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step427868 : Forces 13 101 15 [1,6,14,9,10,12,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442819⟩, True.intro⟩, step442820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442821 : Forces 13 101 16 [1,6,0,9,10,12,14,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442822 : Forces 13 101 16 [1,6,15,9,10,12,14,4,0,8,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step442823 : Forces 13 101 16 [1,6,0,9,10,12,14,4,15,8,3,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step427869 : Forces 13 101 15 [1,6,0,9,10,12,14,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427870 : Forces 13 101 15 [1,6,0,9,10,12,0,4,14,8,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step393640 : Forces 13 101 14 [1,6,0,9,10,12,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step427867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427869⟩, True.intro⟩, step427870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327582 : Forces 13 101 13 [1,6,0,9,10,12,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393640
  decide +kernel

theorem step327583 : Forces 13 101 13 [1,6,0,9,10,0,12,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step327584 : Forces 13 101 13 [1,6,0,9,10,0,0,4,12,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step232806 : Forces 13 101 12 [1,6,0,9,10,0,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327581⟩, True.intro⟩, True.intro⟩, step327582⟩, step327583⟩, True.intro⟩, step327584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152196 : Forces 13 101 11 [1,6,0,9,10,0,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232806
  decide +kernel

theorem step327585 : Forces 13 101 13 [1,6,0,9,0,10,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step327586 : Forces 13 101 13 [1,6,12,9,0,10,0,4,0,8,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc3462902946),(4445,p 0x739c294a)] ?_
  decide +kernel

theorem step427871 : Forces 13 101 15 [1,6,0,9,12,10,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step427872 : Forces 13 101 15 [1,6,14,9,12,10,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step442824 : Forces 13 101 16 [1,6,0,9,12,10,14,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442825 : Forces 13 101 16 [1,6,15,9,12,10,14,4,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step442826 : Forces 13 101 16 [1,6,0,9,12,10,14,4,15,8,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step427873 : Forces 13 101 15 [1,6,0,9,12,10,14,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427874 : Forces 13 101 15 [1,6,0,9,12,10,0,4,14,8,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step393641 : Forces 13 101 14 [1,6,0,9,12,10,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step427871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427873⟩, True.intro⟩, step427874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327587 : Forces 13 101 13 [1,6,0,9,12,10,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393641
  decide +kernel

theorem step327588 : Forces 13 101 13 [1,6,0,9,0,10,12,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step327589 : Forces 13 101 13 [1,6,0,9,0,10,0,4,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step232807 : Forces 13 101 12 [1,6,0,9,0,10,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327586⟩, True.intro⟩, step327587⟩, True.intro⟩, step327588⟩, True.intro⟩, step327589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152197 : Forces 13 101 11 [1,6,0,9,0,10,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232807
  decide +kernel

theorem step152198 : Forces 13 101 11 [1,6,0,9,0,0,10,4,0,8,3,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940949c89a294824418820c2),(1818,p 0x4a5234529418c6),(2728,p 0x34529418c6),(1818,p 0x1a294a)] ?_
  decide +kernel

theorem step152199 : Forces 13 101 11 [1,6,0,9,0,0,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step89429 : Forces 13 101 10 [1,6,0,9,0,0,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152195⟩, True.intro⟩, step152196⟩, step152197⟩, step152198⟩, True.intro⟩, step152199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152200 : Forces 13 101 11 [1,6,0,0,9,0,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step152201 : Forces 13 101 11 [1,6,10,0,9,0,0,4,0,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step327590 : Forces 13 101 13 [1,6,0,10,9,0,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step327591 : Forces 13 101 13 [1,6,12,10,9,0,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step427875 : Forces 13 101 15 [1,6,0,10,9,12,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step427876 : Forces 13 101 15 [1,6,14,10,9,12,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step442827 : Forces 13 101 16 [1,6,0,10,9,12,14,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442828 : Forces 13 101 16 [1,6,15,10,9,12,14,4,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step442829 : Forces 13 101 16 [1,6,0,10,9,12,14,4,15,8,3,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step427877 : Forces 13 101 15 [1,6,0,10,9,12,14,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427878 : Forces 13 101 15 [1,6,0,10,9,12,0,4,14,8,3,2] [] Required := by
  refine collision 3 6 7 12 31 ?_
  decide +kernel

theorem step393642 : Forces 13 101 14 [1,6,0,10,9,12,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step427875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427877⟩, True.intro⟩, step427878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327592 : Forces 13 101 13 [1,6,0,10,9,12,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393642
  decide +kernel

theorem step327593 : Forces 13 101 13 [1,6,0,10,9,0,12,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step327594 : Forces 13 101 13 [1,6,0,10,9,0,0,4,12,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step232808 : Forces 13 101 12 [1,6,0,10,9,0,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327591⟩, True.intro⟩, True.intro⟩, step327592⟩, step327593⟩, True.intro⟩, step327594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152202 : Forces 13 101 11 [1,6,0,10,9,0,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232808
  decide +kernel

theorem step327595 : Forces 13 101 13 [1,6,0,0,9,10,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step327596 : Forces 13 101 13 [1,6,12,0,9,10,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step427879 : Forces 13 101 15 [1,6,0,12,9,10,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step427880 : Forces 13 101 15 [1,6,14,12,9,10,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step442830 : Forces 13 101 16 [1,6,0,12,9,10,14,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442831 : Forces 13 101 16 [1,6,15,12,9,10,14,4,0,8,3,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step442832 : Forces 13 101 16 [1,6,0,12,9,10,14,4,15,8,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step427881 : Forces 13 101 15 [1,6,0,12,9,10,14,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427882 : Forces 13 101 15 [1,6,0,12,9,10,0,4,14,8,3,2] [] Required := by
  refine collision 3 6 7 12 31 ?_
  decide +kernel

theorem step393643 : Forces 13 101 14 [1,6,0,12,9,10,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step427879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427881⟩, True.intro⟩, step427882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327597 : Forces 13 101 13 [1,6,0,12,9,10,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393643
  decide +kernel

theorem step327598 : Forces 13 101 13 [1,6,0,0,9,10,12,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step327599 : Forces 13 101 13 [1,6,0,0,9,10,0,4,12,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step232809 : Forces 13 101 12 [1,6,0,0,9,10,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327596⟩, step327597⟩, True.intro⟩, True.intro⟩, step327598⟩, True.intro⟩, step327599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152203 : Forces 13 101 11 [1,6,0,0,9,10,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232809
  decide +kernel

theorem step152204 : Forces 13 101 11 [1,6,0,0,9,0,10,4,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x264a5018c61218c6),(1,p 0x18c61218c6)] ?_
  decide +kernel

theorem step152205 : Forces 13 101 11 [1,6,0,0,9,0,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step89430 : Forces 13 101 10 [1,6,0,0,9,0,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152201⟩, step152202⟩, True.intro⟩, step152203⟩, step152204⟩, True.intro⟩, step152205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152206 : Forces 13 101 11 [1,6,0,0,0,9,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step152207 : Forces 13 101 11 [1,6,10,0,0,9,0,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step327600 : Forces 13 101 13 [1,6,0,10,0,9,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step427883 : Forces 13 101 15 [1,6,12,10,0,9,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step442833 : Forces 13 101 16 [1,6,12,10,14,9,0,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442834 : Forces 13 101 16 [1,6,12,10,14,9,15,4,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step442835 : Forces 13 101 16 [1,6,12,10,14,9,0,4,15,8,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step427884 : Forces 13 101 15 [1,6,12,10,14,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442834⟩, True.intro⟩, step442835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427885 : Forces 13 101 15 [1,6,12,10,0,9,14,4,0,8,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step427886 : Forces 13 101 15 [1,6,12,10,0,9,0,4,14,8,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step393644 : Forces 13 101 14 [1,6,12,10,0,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step427883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427884⟩, True.intro⟩, step427885⟩, True.intro⟩, step427886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327601 : Forces 13 101 13 [1,6,12,10,0,9,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393644
  decide +kernel

theorem step427887 : Forces 13 101 15 [1,6,0,10,12,9,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step427888 : Forces 13 101 15 [1,6,14,10,12,9,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step442836 : Forces 13 101 16 [1,6,0,10,12,9,14,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442837 : Forces 13 101 16 [1,6,15,10,12,9,14,4,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step442838 : Forces 13 101 16 [1,6,0,10,12,9,14,4,15,8,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step427889 : Forces 13 101 15 [1,6,0,10,12,9,14,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427890 : Forces 13 101 15 [1,6,0,10,12,9,0,4,14,8,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step393645 : Forces 13 101 14 [1,6,0,10,12,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step427887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427889⟩, True.intro⟩, step427890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327602 : Forces 13 101 13 [1,6,0,10,12,9,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393645
  decide +kernel

theorem step327603 : Forces 13 101 13 [1,6,0,10,0,9,12,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step327604 : Forces 13 101 13 [1,6,0,10,0,9,0,4,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step232810 : Forces 13 101 12 [1,6,0,10,0,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327601⟩, True.intro⟩, step327602⟩, True.intro⟩, step327603⟩, True.intro⟩, step327604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152208 : Forces 13 101 11 [1,6,0,10,0,9,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232810
  decide +kernel

theorem step327605 : Forces 13 101 13 [1,6,0,0,10,9,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step327606 : Forces 13 101 13 [1,6,12,0,10,9,0,4,0,8,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step427891 : Forces 13 101 15 [1,6,0,12,10,9,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442839 : Forces 13 101 16 [1,6,14,12,10,9,0,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442840 : Forces 13 101 16 [1,6,14,12,10,9,15,4,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442841 : Forces 13 101 16 [1,6,14,12,10,9,0,4,15,8,3,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step427892 : Forces 13 101 15 [1,6,14,12,10,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442840⟩, True.intro⟩, step442841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442842 : Forces 13 101 16 [1,6,0,12,10,9,14,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442843 : Forces 13 101 16 [1,6,15,12,10,9,14,4,0,8,3,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step442844 : Forces 13 101 16 [1,6,0,12,10,9,14,4,15,8,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step427893 : Forces 13 101 15 [1,6,0,12,10,9,14,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427894 : Forces 13 101 15 [1,6,0,12,10,9,0,4,14,8,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step393646 : Forces 13 101 14 [1,6,0,12,10,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step427891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427893⟩, True.intro⟩, step427894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327607 : Forces 13 101 13 [1,6,0,12,10,9,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step393646
  decide +kernel

theorem step327608 : Forces 13 101 13 [1,6,0,0,10,9,12,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step327609 : Forces 13 101 13 [1,6,0,0,10,9,0,4,12,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step232811 : Forces 13 101 12 [1,6,0,0,10,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step327605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327606⟩, step327607⟩, True.intro⟩, True.intro⟩, step327608⟩, True.intro⟩, step327609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152209 : Forces 13 101 11 [1,6,0,0,10,9,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step232811
  decide +kernel

theorem step152210 : Forces 13 101 11 [1,6,0,0,0,9,10,4,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step152211 : Forces 13 101 11 [1,6,0,0,0,9,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step89431 : Forces 13 101 10 [1,6,0,0,0,9,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152207⟩, step152208⟩, step152209⟩, True.intro⟩, step152210⟩, True.intro⟩, step152211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89432 : Forces 13 101 10 [1,6,0,0,0,0,9,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89433 : Forces 13 101 10 [1,6,0,0,0,0,0,4,9,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step43044 : Forces 13 101 9 [1,6,0,0,0,0,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step89427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89428⟩, step89429⟩, step89430⟩, step89431⟩, step89432⟩, True.intro⟩, step89433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19302 : Forces 13 101 8 [1,0,6,0,0,0,0,4,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

end Pure13L101
