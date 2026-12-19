import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89420 : Forces 13 101 10 [1,6,0,0,0,0,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step152164 : Forces 13 101 11 [1,6,9,0,0,0,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step232721 : Forces 13 101 12 [1,6,9,10,0,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step393471 : Forces 13 101 14 [1,6,9,10,11,0,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427759 : Forces 13 101 15 [1,6,9,10,11,13,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427760 : Forces 13 101 15 [1,6,9,10,11,13,14,4,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step427761 : Forces 13 101 15 [1,6,9,10,11,13,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393472 : Forces 13 101 14 [1,6,9,10,11,13,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427760⟩, True.intro⟩, True.intro⟩, step427761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393473 : Forces 13 101 14 [1,6,9,10,11,0,13,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393474 : Forces 13 101 14 [1,6,9,10,11,0,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327537 : Forces 13 101 13 [1,6,9,10,11,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393472⟩, step393473⟩, True.intro⟩, True.intro⟩, step393474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232722 : Forces 13 101 12 [1,6,9,10,11,0,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327537
  decide +kernel

theorem step393475 : Forces 13 101 14 [1,6,9,10,0,11,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427762 : Forces 13 101 15 [1,6,9,10,13,11,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427763 : Forces 13 101 15 [1,6,9,10,13,11,14,4,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step427764 : Forces 13 101 15 [1,6,9,10,13,11,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393476 : Forces 13 101 14 [1,6,9,10,13,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427763⟩, True.intro⟩, True.intro⟩, step427764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393477 : Forces 13 101 14 [1,6,9,10,0,11,13,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393478 : Forces 13 101 14 [1,6,9,10,0,11,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327538 : Forces 13 101 13 [1,6,9,10,0,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393476⟩, True.intro⟩, step393477⟩, True.intro⟩, True.intro⟩, step393478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232723 : Forces 13 101 12 [1,6,9,10,0,11,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327538
  decide +kernel

theorem step232724 : Forces 13 101 12 [1,6,9,10,0,0,11,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232725 : Forces 13 101 12 [1,6,9,10,0,0,0,4,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152165 : Forces 13 101 11 [1,6,9,10,0,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232722⟩, step232723⟩, step232724⟩, True.intro⟩, True.intro⟩, step232725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232726 : Forces 13 101 12 [1,6,9,0,10,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step393479 : Forces 13 101 14 [1,6,9,11,10,0,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427765 : Forces 13 101 15 [1,6,9,11,10,13,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427766 : Forces 13 101 15 [1,6,9,11,10,13,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step427767 : Forces 13 101 15 [1,6,9,11,10,13,0,4,8,14,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step393480 : Forces 13 101 14 [1,6,9,11,10,13,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427766⟩, True.intro⟩, True.intro⟩, step427767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427768 : Forces 13 101 15 [1,6,9,11,10,0,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427769 : Forces 13 101 15 [1,6,9,11,10,14,13,4,8,0,3,2] [] Required := by
  refine collision 0 4 5 7 27 ?_
  decide +kernel

theorem step427770 : Forces 13 101 15 [1,6,9,11,10,0,13,4,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393481 : Forces 13 101 14 [1,6,9,11,10,0,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393482 : Forces 13 101 14 [1,6,9,11,10,0,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327539 : Forces 13 101 13 [1,6,9,11,10,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393480⟩, step393481⟩, True.intro⟩, True.intro⟩, step393482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232727 : Forces 13 101 12 [1,6,9,11,10,0,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327539
  decide +kernel

theorem step393483 : Forces 13 101 14 [1,6,9,0,10,11,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427771 : Forces 13 101 15 [1,6,9,13,10,11,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427772 : Forces 13 101 15 [1,6,9,13,10,11,14,4,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step427773 : Forces 13 101 15 [1,6,9,13,10,11,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step393484 : Forces 13 101 14 [1,6,9,13,10,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427772⟩, True.intro⟩, True.intro⟩, step427773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427774 : Forces 13 101 15 [1,6,9,0,10,11,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427775 : Forces 13 101 15 [1,6,9,14,10,11,13,4,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step427776 : Forces 13 101 15 [1,6,9,0,10,11,13,4,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393485 : Forces 13 101 14 [1,6,9,0,10,11,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393486 : Forces 13 101 14 [1,6,9,0,10,11,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327540 : Forces 13 101 13 [1,6,9,0,10,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393484⟩, True.intro⟩, True.intro⟩, step393485⟩, True.intro⟩, True.intro⟩, step393486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232728 : Forces 13 101 12 [1,6,9,0,10,11,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327540
  decide +kernel

theorem step232729 : Forces 13 101 12 [1,6,9,0,10,0,11,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232730 : Forces 13 101 12 [1,6,9,0,10,0,0,4,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152166 : Forces 13 101 11 [1,6,9,0,10,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232727⟩, True.intro⟩, step232728⟩, step232729⟩, True.intro⟩, True.intro⟩, step232730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232731 : Forces 13 101 12 [1,6,9,0,0,10,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step393487 : Forces 13 101 14 [1,6,9,11,0,10,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427777 : Forces 13 101 15 [1,6,9,11,13,10,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427778 : Forces 13 101 15 [1,6,9,11,13,10,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step427779 : Forces 13 101 15 [1,6,9,11,13,10,0,4,8,14,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step393488 : Forces 13 101 14 [1,6,9,11,13,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427778⟩, True.intro⟩, True.intro⟩, step427779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393489 : Forces 13 101 14 [1,6,9,11,0,10,13,4,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step393490 : Forces 13 101 14 [1,6,9,11,0,10,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327541 : Forces 13 101 13 [1,6,9,11,0,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393488⟩, True.intro⟩, step393489⟩, True.intro⟩, True.intro⟩, step393490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232732 : Forces 13 101 12 [1,6,9,11,0,10,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327541
  decide +kernel

theorem step393491 : Forces 13 101 14 [1,6,9,0,11,10,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427780 : Forces 13 101 15 [1,6,9,13,11,10,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427781 : Forces 13 101 15 [1,6,9,13,11,10,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step427782 : Forces 13 101 15 [1,6,9,13,11,10,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step393492 : Forces 13 101 14 [1,6,9,13,11,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427781⟩, True.intro⟩, True.intro⟩, step427782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427783 : Forces 13 101 15 [1,6,9,0,11,10,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427784 : Forces 13 101 15 [1,6,9,14,11,10,13,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step427785 : Forces 13 101 15 [1,6,9,0,11,10,13,4,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393493 : Forces 13 101 14 [1,6,9,0,11,10,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393494 : Forces 13 101 14 [1,6,9,0,11,10,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327542 : Forces 13 101 13 [1,6,9,0,11,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393492⟩, True.intro⟩, True.intro⟩, step393493⟩, True.intro⟩, True.intro⟩, step393494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232733 : Forces 13 101 12 [1,6,9,0,11,10,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327542
  decide +kernel

theorem step232734 : Forces 13 101 12 [1,6,9,0,0,10,11,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step232735 : Forces 13 101 12 [1,6,9,0,0,10,0,4,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152167 : Forces 13 101 11 [1,6,9,0,0,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232732⟩, step232733⟩, True.intro⟩, step232734⟩, True.intro⟩, True.intro⟩, step232735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152168 : Forces 13 101 11 [1,6,9,0,0,0,10,4,8,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step152169 : Forces 13 101 11 [1,6,9,0,0,0,0,4,8,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89421 : Forces 13 101 10 [1,6,9,0,0,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152165⟩, step152166⟩, step152167⟩, step152168⟩, True.intro⟩, True.intro⟩, step152169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152170 : Forces 13 101 11 [1,6,0,9,0,0,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step232736 : Forces 13 101 12 [1,6,10,9,0,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step393495 : Forces 13 101 14 [1,6,10,9,11,0,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427786 : Forces 13 101 15 [1,6,10,9,11,13,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427787 : Forces 13 101 15 [1,6,10,9,11,13,14,4,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step427788 : Forces 13 101 15 [1,6,10,9,11,13,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393496 : Forces 13 101 14 [1,6,10,9,11,13,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427787⟩, True.intro⟩, True.intro⟩, step427788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393497 : Forces 13 101 14 [1,6,10,9,11,0,13,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393498 : Forces 13 101 14 [1,6,10,9,11,0,0,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327543 : Forces 13 101 13 [1,6,10,9,11,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393496⟩, step393497⟩, True.intro⟩, True.intro⟩, step393498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232737 : Forces 13 101 12 [1,6,10,9,11,0,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327543
  decide +kernel

theorem step393499 : Forces 13 101 14 [1,6,10,9,0,11,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427789 : Forces 13 101 15 [1,6,10,9,13,11,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427790 : Forces 13 101 15 [1,6,10,9,13,11,14,4,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step427791 : Forces 13 101 15 [1,6,10,9,13,11,0,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393500 : Forces 13 101 14 [1,6,10,9,13,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427790⟩, True.intro⟩, True.intro⟩, step427791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393501 : Forces 13 101 14 [1,6,10,9,0,11,13,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393502 : Forces 13 101 14 [1,6,10,9,0,11,0,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327544 : Forces 13 101 13 [1,6,10,9,0,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393500⟩, True.intro⟩, step393501⟩, True.intro⟩, True.intro⟩, step393502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232738 : Forces 13 101 12 [1,6,10,9,0,11,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327544
  decide +kernel

theorem step393503 : Forces 13 101 14 [1,6,10,9,0,0,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step427792 : Forces 13 101 15 [1,6,10,9,13,0,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427793 : Forces 13 101 15 [1,6,10,9,13,14,11,4,8,0,3,2] [] Required := by
  refine collision 1 4 5 7 25 ?_
  decide +kernel

theorem step427794 : Forces 13 101 15 [1,6,10,9,13,0,11,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393504 : Forces 13 101 14 [1,6,10,9,13,0,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427795 : Forces 13 101 15 [1,6,10,9,0,13,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427796 : Forces 13 101 15 [1,6,10,9,14,13,11,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step427797 : Forces 13 101 15 [1,6,10,9,0,13,11,4,8,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393505 : Forces 13 101 14 [1,6,10,9,0,13,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393506 : Forces 13 101 14 [1,6,10,9,0,0,11,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327545 : Forces 13 101 13 [1,6,10,9,0,0,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393504⟩, step393505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232739 : Forces 13 101 12 [1,6,10,9,0,0,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327545
  decide +kernel

theorem step232740 : Forces 13 101 12 [1,6,10,9,0,0,0,4,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152171 : Forces 13 101 11 [1,6,10,9,0,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232737⟩, step232738⟩, step232739⟩, True.intro⟩, True.intro⟩, step232740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232741 : Forces 13 101 12 [1,6,0,9,10,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step393507 : Forces 13 101 14 [1,6,11,9,10,0,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427798 : Forces 13 101 15 [1,6,11,9,10,13,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427799 : Forces 13 101 15 [1,6,11,9,10,13,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step427800 : Forces 13 101 15 [1,6,11,9,10,13,0,4,8,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393508 : Forces 13 101 14 [1,6,11,9,10,13,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427799⟩, True.intro⟩, True.intro⟩, step427800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393509 : Forces 13 101 14 [1,6,11,9,10,0,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393510 : Forces 13 101 14 [1,6,11,9,10,0,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327546 : Forces 13 101 13 [1,6,11,9,10,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393508⟩, step393509⟩, True.intro⟩, True.intro⟩, step393510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232742 : Forces 13 101 12 [1,6,11,9,10,0,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327546
  decide +kernel

theorem step393511 : Forces 13 101 14 [1,6,0,9,10,11,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393512 : Forces 13 101 14 [1,6,13,9,10,11,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step427801 : Forces 13 101 15 [1,6,0,9,10,11,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427802 : Forces 13 101 15 [1,6,14,9,10,11,13,4,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step427803 : Forces 13 101 15 [1,6,0,9,10,11,13,4,8,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393513 : Forces 13 101 14 [1,6,0,9,10,11,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393514 : Forces 13 101 14 [1,6,0,9,10,11,0,4,8,13,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step327547 : Forces 13 101 13 [1,6,0,9,10,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393513⟩, True.intro⟩, True.intro⟩, step393514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232743 : Forces 13 101 12 [1,6,0,9,10,11,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327547
  decide +kernel

theorem step393515 : Forces 13 101 14 [1,6,0,9,10,0,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393516 : Forces 13 101 14 [1,6,13,9,10,0,11,4,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step393517 : Forces 13 101 14 [1,6,0,9,10,13,11,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step393518 : Forces 13 101 14 [1,6,0,9,10,0,11,4,8,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step327548 : Forces 13 101 13 [1,6,0,9,10,0,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393516⟩, True.intro⟩, True.intro⟩, step393517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232744 : Forces 13 101 12 [1,6,0,9,10,0,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327548
  decide +kernel

theorem step232745 : Forces 13 101 12 [1,6,0,9,10,0,0,4,8,11,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step152172 : Forces 13 101 11 [1,6,0,9,10,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232742⟩, True.intro⟩, True.intro⟩, step232743⟩, step232744⟩, True.intro⟩, True.intro⟩, step232745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232746 : Forces 13 101 12 [1,6,0,9,0,10,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step393519 : Forces 13 101 14 [1,6,11,9,0,10,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427804 : Forces 13 101 15 [1,6,11,9,13,10,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427805 : Forces 13 101 15 [1,6,11,9,13,10,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step427806 : Forces 13 101 15 [1,6,11,9,13,10,0,4,8,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step393520 : Forces 13 101 14 [1,6,11,9,13,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427805⟩, True.intro⟩, True.intro⟩, step427806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393521 : Forces 13 101 14 [1,6,11,9,0,10,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393522 : Forces 13 101 14 [1,6,11,9,0,10,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327549 : Forces 13 101 13 [1,6,11,9,0,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393520⟩, True.intro⟩, step393521⟩, True.intro⟩, True.intro⟩, step393522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232747 : Forces 13 101 12 [1,6,11,9,0,10,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327549
  decide +kernel

theorem step393523 : Forces 13 101 14 [1,6,0,9,11,10,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393524 : Forces 13 101 14 [1,6,13,9,11,10,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step427807 : Forces 13 101 15 [1,6,0,9,11,10,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427808 : Forces 13 101 15 [1,6,14,9,11,10,13,4,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step427809 : Forces 13 101 15 [1,6,0,9,11,10,13,4,8,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393525 : Forces 13 101 14 [1,6,0,9,11,10,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393526 : Forces 13 101 14 [1,6,0,9,11,10,0,4,8,13,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step327550 : Forces 13 101 13 [1,6,0,9,11,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393525⟩, True.intro⟩, True.intro⟩, step393526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232748 : Forces 13 101 12 [1,6,0,9,11,10,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327550
  decide +kernel

theorem step393527 : Forces 13 101 14 [1,6,0,9,0,10,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427810 : Forces 13 101 15 [1,6,13,9,0,10,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427811 : Forces 13 101 15 [1,6,13,9,14,10,11,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step427812 : Forces 13 101 15 [1,6,13,9,0,10,11,4,8,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393528 : Forces 13 101 14 [1,6,13,9,0,10,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393529 : Forces 13 101 14 [1,6,0,9,13,10,11,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step393530 : Forces 13 101 14 [1,6,0,9,0,10,11,4,8,13,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step327551 : Forces 13 101 13 [1,6,0,9,0,10,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393528⟩, True.intro⟩, step393529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232749 : Forces 13 101 12 [1,6,0,9,0,10,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327551
  decide +kernel

theorem step232750 : Forces 13 101 12 [1,6,0,9,0,10,0,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step152173 : Forces 13 101 11 [1,6,0,9,0,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232747⟩, True.intro⟩, step232748⟩, True.intro⟩, step232749⟩, True.intro⟩, True.intro⟩, step232750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232751 : Forces 13 101 12 [1,6,0,9,0,0,10,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step393531 : Forces 13 101 14 [1,6,11,9,0,0,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step393532 : Forces 13 101 14 [1,6,11,9,13,0,10,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step393533 : Forces 13 101 14 [1,6,11,9,0,13,10,4,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step393534 : Forces 13 101 14 [1,6,11,9,0,0,10,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327552 : Forces 13 101 13 [1,6,11,9,0,0,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393532⟩, step393533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232752 : Forces 13 101 12 [1,6,11,9,0,0,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327552
  decide +kernel

theorem step393535 : Forces 13 101 14 [1,6,0,9,11,0,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393536 : Forces 13 101 14 [1,6,13,9,11,0,10,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step442809 : Forces 13 101 16 [1,6,0,9,11,13,10,4,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442810 : Forces 13 101 16 [1,6,15,9,11,13,10,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step442811 : Forces 13 101 16 [1,6,0,9,11,13,10,4,8,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427813 : Forces 13 101 15 [1,6,0,9,11,13,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step442809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393537 : Forces 13 101 14 [1,6,0,9,11,13,10,4,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step427813
  decide +kernel

theorem step393538 : Forces 13 101 14 [1,6,0,9,11,0,10,4,8,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step327553 : Forces 13 101 13 [1,6,0,9,11,0,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393536⟩, True.intro⟩, True.intro⟩, step393537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232753 : Forces 13 101 12 [1,6,0,9,11,0,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327553
  decide +kernel

theorem step393539 : Forces 13 101 14 [1,6,0,9,0,11,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393540 : Forces 13 101 14 [1,6,13,9,0,11,10,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step393541 : Forces 13 101 14 [1,6,0,9,13,11,10,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step393542 : Forces 13 101 14 [1,6,0,9,0,11,10,4,8,13,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step327554 : Forces 13 101 13 [1,6,0,9,0,11,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393540⟩, True.intro⟩, step393541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232754 : Forces 13 101 12 [1,6,0,9,0,11,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327554
  decide +kernel

theorem step232755 : Forces 13 101 12 [1,6,0,9,0,0,10,4,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152174 : Forces 13 101 11 [1,6,0,9,0,0,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232752⟩, True.intro⟩, step232753⟩, step232754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152175 : Forces 13 101 11 [1,6,0,9,0,0,0,4,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step89422 : Forces 13 101 10 [1,6,0,9,0,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152171⟩, True.intro⟩, step152172⟩, step152173⟩, step152174⟩, True.intro⟩, True.intro⟩, step152175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152176 : Forces 13 101 11 [1,6,0,0,9,0,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step232756 : Forces 13 101 12 [1,6,10,0,9,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step393543 : Forces 13 101 14 [1,6,10,11,9,0,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427814 : Forces 13 101 15 [1,6,10,11,9,13,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427815 : Forces 13 101 15 [1,6,10,11,9,13,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 5 7 27 ?_
  decide +kernel

theorem step427816 : Forces 13 101 15 [1,6,10,11,9,13,0,4,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393544 : Forces 13 101 14 [1,6,10,11,9,13,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427815⟩, True.intro⟩, True.intro⟩, step427816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393545 : Forces 13 101 14 [1,6,10,11,9,0,13,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393546 : Forces 13 101 14 [1,6,10,11,9,0,0,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327555 : Forces 13 101 13 [1,6,10,11,9,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393544⟩, step393545⟩, True.intro⟩, True.intro⟩, step393546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232757 : Forces 13 101 12 [1,6,10,11,9,0,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327555
  decide +kernel

theorem step393547 : Forces 13 101 14 [1,6,10,0,9,11,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427817 : Forces 13 101 15 [1,6,10,13,9,11,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427818 : Forces 13 101 15 [1,6,10,13,9,11,14,4,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step427819 : Forces 13 101 15 [1,6,10,13,9,11,0,4,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393548 : Forces 13 101 14 [1,6,10,13,9,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427818⟩, True.intro⟩, True.intro⟩, step427819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393549 : Forces 13 101 14 [1,6,10,0,9,11,13,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step393550 : Forces 13 101 14 [1,6,10,0,9,11,0,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327556 : Forces 13 101 13 [1,6,10,0,9,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393548⟩, True.intro⟩, True.intro⟩, step393549⟩, True.intro⟩, True.intro⟩, step393550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232758 : Forces 13 101 12 [1,6,10,0,9,11,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327556
  decide +kernel

theorem step393551 : Forces 13 101 14 [1,6,10,0,9,0,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393552 : Forces 13 101 14 [1,6,10,13,9,0,11,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step427820 : Forces 13 101 15 [1,6,10,0,9,13,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427821 : Forces 13 101 15 [1,6,10,14,9,13,11,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step427822 : Forces 13 101 15 [1,6,10,0,9,13,11,4,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393553 : Forces 13 101 14 [1,6,10,0,9,13,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393554 : Forces 13 101 14 [1,6,10,0,9,0,11,4,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327557 : Forces 13 101 13 [1,6,10,0,9,0,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393552⟩, True.intro⟩, step393553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232759 : Forces 13 101 12 [1,6,10,0,9,0,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327557
  decide +kernel

theorem step232760 : Forces 13 101 12 [1,6,10,0,9,0,0,4,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152177 : Forces 13 101 11 [1,6,10,0,9,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232757⟩, True.intro⟩, step232758⟩, step232759⟩, True.intro⟩, True.intro⟩, step232760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232761 : Forces 13 101 12 [1,6,0,10,9,0,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step393555 : Forces 13 101 14 [1,6,11,10,9,0,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step427823 : Forces 13 101 15 [1,6,11,10,9,13,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427824 : Forces 13 101 15 [1,6,11,10,9,13,14,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step427825 : Forces 13 101 15 [1,6,11,10,9,13,0,4,8,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393556 : Forces 13 101 14 [1,6,11,10,9,13,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427824⟩, True.intro⟩, True.intro⟩, step427825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393557 : Forces 13 101 14 [1,6,11,10,9,0,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393558 : Forces 13 101 14 [1,6,11,10,9,0,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327558 : Forces 13 101 13 [1,6,11,10,9,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393556⟩, step393557⟩, True.intro⟩, True.intro⟩, step393558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232762 : Forces 13 101 12 [1,6,11,10,9,0,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327558
  decide +kernel

theorem step393559 : Forces 13 101 14 [1,6,0,10,9,11,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393560 : Forces 13 101 14 [1,6,13,10,9,11,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427826 : Forces 13 101 15 [1,6,0,10,9,11,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427827 : Forces 13 101 15 [1,6,14,10,9,11,13,4,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step427828 : Forces 13 101 15 [1,6,0,10,9,11,13,4,8,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393561 : Forces 13 101 14 [1,6,0,10,9,11,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393562 : Forces 13 101 14 [1,6,0,10,9,11,0,4,8,13,3,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step327559 : Forces 13 101 13 [1,6,0,10,9,11,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393561⟩, True.intro⟩, True.intro⟩, step393562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232763 : Forces 13 101 12 [1,6,0,10,9,11,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327559
  decide +kernel

theorem step393563 : Forces 13 101 14 [1,6,0,10,9,0,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393564 : Forces 13 101 14 [1,6,13,10,9,0,11,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step427829 : Forces 13 101 15 [1,6,0,10,9,13,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427830 : Forces 13 101 15 [1,6,14,10,9,13,11,4,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step427831 : Forces 13 101 15 [1,6,0,10,9,13,11,4,8,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393565 : Forces 13 101 14 [1,6,0,10,9,13,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393566 : Forces 13 101 14 [1,6,0,10,9,0,11,4,8,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step327560 : Forces 13 101 13 [1,6,0,10,9,0,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393564⟩, True.intro⟩, True.intro⟩, step393565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232764 : Forces 13 101 12 [1,6,0,10,9,0,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327560
  decide +kernel

theorem step232765 : Forces 13 101 12 [1,6,0,10,9,0,0,4,8,11,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step152178 : Forces 13 101 11 [1,6,0,10,9,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232762⟩, True.intro⟩, True.intro⟩, step232763⟩, step232764⟩, True.intro⟩, True.intro⟩, step232765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232766 : Forces 13 101 12 [1,6,0,0,9,10,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step393567 : Forces 13 101 14 [1,6,11,0,9,10,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427832 : Forces 13 101 15 [1,6,11,13,9,10,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427833 : Forces 13 101 15 [1,6,11,13,9,10,14,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step427834 : Forces 13 101 15 [1,6,11,13,9,10,0,4,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393568 : Forces 13 101 14 [1,6,11,13,9,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427833⟩, True.intro⟩, True.intro⟩, step427834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393569 : Forces 13 101 14 [1,6,11,0,9,10,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393570 : Forces 13 101 14 [1,6,11,0,9,10,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327561 : Forces 13 101 13 [1,6,11,0,9,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393568⟩, True.intro⟩, True.intro⟩, step393569⟩, True.intro⟩, True.intro⟩, step393570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232767 : Forces 13 101 12 [1,6,11,0,9,10,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327561
  decide +kernel

theorem step393571 : Forces 13 101 14 [1,6,0,11,9,10,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step393572 : Forces 13 101 14 [1,6,13,11,9,10,0,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427835 : Forces 13 101 15 [1,6,0,11,9,10,13,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427836 : Forces 13 101 15 [1,6,14,11,9,10,13,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step427837 : Forces 13 101 15 [1,6,0,11,9,10,13,4,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393573 : Forces 13 101 14 [1,6,0,11,9,10,13,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393574 : Forces 13 101 14 [1,6,0,11,9,10,0,4,8,13,3,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step327562 : Forces 13 101 13 [1,6,0,11,9,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393573⟩, True.intro⟩, True.intro⟩, step393574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232768 : Forces 13 101 12 [1,6,0,11,9,10,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327562
  decide +kernel

theorem step393575 : Forces 13 101 14 [1,6,0,0,9,10,11,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393576 : Forces 13 101 14 [1,6,13,0,9,10,11,4,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427838 : Forces 13 101 15 [1,6,0,13,9,10,11,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427839 : Forces 13 101 15 [1,6,14,13,9,10,11,4,8,0,3,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step427840 : Forces 13 101 15 [1,6,0,13,9,10,11,4,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393577 : Forces 13 101 14 [1,6,0,13,9,10,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step427838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393578 : Forces 13 101 14 [1,6,0,0,9,10,11,4,8,13,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step327563 : Forces 13 101 13 [1,6,0,0,9,10,11,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393576⟩, step393577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232769 : Forces 13 101 12 [1,6,0,0,9,10,11,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327563
  decide +kernel

theorem step232770 : Forces 13 101 12 [1,6,0,0,9,10,0,4,8,11,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step152179 : Forces 13 101 11 [1,6,0,0,9,10,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232767⟩, step232768⟩, True.intro⟩, True.intro⟩, step232769⟩, True.intro⟩, True.intro⟩, step232770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232771 : Forces 13 101 12 [1,6,0,0,9,0,10,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step393579 : Forces 13 101 14 [1,6,11,0,9,0,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393580 : Forces 13 101 14 [1,6,11,13,9,0,10,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step393581 : Forces 13 101 14 [1,6,11,0,9,13,10,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step393582 : Forces 13 101 14 [1,6,11,0,9,0,10,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327564 : Forces 13 101 13 [1,6,11,0,9,0,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393580⟩, True.intro⟩, step393581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232772 : Forces 13 101 12 [1,6,11,0,9,0,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327564
  decide +kernel

theorem step393583 : Forces 13 101 14 [1,6,0,11,9,0,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393584 : Forces 13 101 14 [1,6,13,11,9,0,10,4,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step393585 : Forces 13 101 14 [1,6,0,11,9,13,10,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step393586 : Forces 13 101 14 [1,6,0,11,9,0,10,4,8,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step327565 : Forces 13 101 13 [1,6,0,11,9,0,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393584⟩, True.intro⟩, True.intro⟩, step393585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232773 : Forces 13 101 12 [1,6,0,11,9,0,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327565
  decide +kernel

theorem step393587 : Forces 13 101 14 [1,6,0,0,9,11,10,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393588 : Forces 13 101 14 [1,6,13,0,9,11,10,4,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step393589 : Forces 13 101 14 [1,6,0,13,9,11,10,4,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step393590 : Forces 13 101 14 [1,6,0,0,9,11,10,4,8,13,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step327566 : Forces 13 101 13 [1,6,0,0,9,11,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step393587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393588⟩, step393589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232774 : Forces 13 101 12 [1,6,0,0,9,11,10,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step327566
  decide +kernel

theorem step232775 : Forces 13 101 12 [1,6,0,0,9,0,10,4,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152180 : Forces 13 101 11 [1,6,0,0,9,0,10,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step232771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232772⟩, step232773⟩, True.intro⟩, step232774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152181 : Forces 13 101 11 [1,6,0,0,9,0,0,4,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step89423 : Forces 13 101 10 [1,6,0,0,9,0,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152177⟩, step152178⟩, True.intro⟩, step152179⟩, step152180⟩, True.intro⟩, True.intro⟩, step152181⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
