import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37134 : Forces 13 101 9 [1,5,0,0,0,3,0,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138671 : Forces 13 101 11 [1,5,8,0,0,3,0,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step215774 : Forces 13 101 12 [1,5,8,10,0,3,0,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215775 : Forces 13 101 12 [1,5,8,10,11,3,0,4,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215776 : Forces 13 101 12 [1,5,8,10,0,3,11,4,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step308620 : Forces 13 101 13 [1,5,8,10,0,3,0,4,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308621 : Forces 13 101 13 [1,5,8,10,12,3,0,4,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308622 : Forces 13 101 13 [1,5,8,10,0,3,12,4,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step308623 : Forces 13 101 13 [1,5,8,10,0,3,0,4,11,12,7,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step215777 : Forces 13 101 12 [1,5,8,10,0,3,0,4,11,0,7,2] [] Required := by
  refine splitGap ?_ step308620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308621⟩, True.intro⟩, step308622⟩, True.intro⟩, True.intro⟩, step308623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215778 : Forces 13 101 12 [1,5,8,10,0,3,0,4,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step138672 : Forces 13 101 11 [1,5,8,10,0,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step215774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215775⟩, True.intro⟩, step215776⟩, True.intro⟩, step215777⟩, step215778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138673 : Forces 13 101 11 [1,5,8,0,10,3,0,4,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step138674 : Forces 13 101 11 [1,5,8,0,0,3,10,4,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step138675 : Forces 13 101 11 [1,5,8,0,0,3,0,4,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step215779 : Forces 13 101 12 [1,5,8,0,0,3,0,4,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step215780 : Forces 13 101 12 [1,5,8,11,0,3,0,4,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step215781 : Forces 13 101 12 [1,5,8,0,11,3,0,4,0,10,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215782 : Forces 13 101 12 [1,5,8,0,0,3,11,4,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step308624 : Forces 13 101 13 [1,5,8,0,0,3,0,4,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step308625 : Forces 13 101 13 [1,5,8,12,0,3,0,4,11,10,7,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step308626 : Forces 13 101 13 [1,5,8,0,12,3,0,4,11,10,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308627 : Forces 13 101 13 [1,5,8,0,0,3,12,4,11,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step215783 : Forces 13 101 12 [1,5,8,0,0,3,0,4,11,10,7,2] [] Required := by
  refine splitGap ?_ step308624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308625⟩, step308626⟩, True.intro⟩, step308627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138676 : Forces 13 101 11 [1,5,8,0,0,3,0,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step215779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215780⟩, step215781⟩, True.intro⟩, step215782⟩, True.intro⟩, step215783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78360 : Forces 13 101 10 [1,5,8,0,0,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step138671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138672⟩, step138673⟩, True.intro⟩, step138674⟩, True.intro⟩, step138675⟩, step138676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37135 : Forces 13 101 9 [1,5,8,0,0,3,0,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78360
  decide +kernel

theorem step138677 : Forces 13 101 11 [1,5,0,8,0,3,0,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215784 : Forces 13 101 12 [1,5,10,8,0,3,0,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215785 : Forces 13 101 12 [1,5,10,8,11,3,0,4,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step215786 : Forces 13 101 12 [1,5,10,8,0,3,11,4,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step215787 : Forces 13 101 12 [1,5,10,8,0,3,0,4,11,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step215788 : Forces 13 101 12 [1,5,10,8,0,3,0,4,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step138678 : Forces 13 101 11 [1,5,10,8,0,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step215784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215785⟩, True.intro⟩, step215786⟩, True.intro⟩, step215787⟩, step215788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215789 : Forces 13 101 12 [1,5,0,8,10,3,0,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step215790 : Forces 13 101 12 [1,5,11,8,10,3,0,4,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step215791 : Forces 13 101 12 [1,5,0,8,10,3,11,4,0,0,7,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step215792 : Forces 13 101 12 [1,5,0,8,10,3,0,4,11,0,7,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step215793 : Forces 13 101 12 [1,5,0,8,10,3,0,4,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step138679 : Forces 13 101 11 [1,5,0,8,10,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step215789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215791⟩, True.intro⟩, step215792⟩, step215793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215794 : Forces 13 101 12 [1,5,0,8,0,3,10,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215795 : Forces 13 101 12 [1,5,11,8,0,3,10,4,0,0,7,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step215796 : Forces 13 101 12 [1,5,0,8,11,3,10,4,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step308628 : Forces 13 101 13 [1,5,0,8,0,3,10,4,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308629 : Forces 13 101 13 [1,5,12,8,0,3,10,4,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step308630 : Forces 13 101 13 [1,5,0,8,12,3,10,4,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308631 : Forces 13 101 13 [1,5,0,8,0,3,10,4,11,12,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step215797 : Forces 13 101 12 [1,5,0,8,0,3,10,4,11,0,7,2] [] Required := by
  refine splitGap ?_ step308628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308629⟩, True.intro⟩, step308630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308632 : Forces 13 101 13 [1,5,0,8,0,3,10,4,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308633 : Forces 13 101 13 [1,5,12,8,0,3,10,4,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step308634 : Forces 13 101 13 [1,5,0,8,12,3,10,4,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step308635 : Forces 13 101 13 [1,5,0,8,0,3,10,4,12,11,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step215798 : Forces 13 101 12 [1,5,0,8,0,3,10,4,0,11,7,2] [] Required := by
  refine splitGap ?_ step308632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308633⟩, True.intro⟩, step308634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138680 : Forces 13 101 11 [1,5,0,8,0,3,10,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step215794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215795⟩, True.intro⟩, step215796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215797⟩, step215798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215799 : Forces 13 101 12 [1,5,0,8,0,3,0,4,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308636 : Forces 13 101 13 [1,5,11,8,0,3,0,4,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308637 : Forces 13 101 13 [1,5,11,8,12,3,0,4,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step308638 : Forces 13 101 13 [1,5,11,8,0,3,12,4,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step308639 : Forces 13 101 13 [1,5,11,8,0,3,0,4,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step215800 : Forces 13 101 12 [1,5,11,8,0,3,0,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step308636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308637⟩, True.intro⟩, step308638⟩, True.intro⟩, True.intro⟩, step308639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215801 : Forces 13 101 12 [1,5,0,8,11,3,0,4,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step215802 : Forces 13 101 12 [1,5,0,8,0,3,11,4,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step308640 : Forces 13 101 13 [1,5,0,8,0,3,0,4,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308641 : Forces 13 101 13 [1,5,12,8,0,3,0,4,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step308642 : Forces 13 101 13 [1,5,0,8,12,3,0,4,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step308643 : Forces 13 101 13 [1,5,0,8,0,3,12,4,10,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step215803 : Forces 13 101 12 [1,5,0,8,0,3,0,4,10,11,7,2] [] Required := by
  refine splitGap ?_ step308640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308641⟩, True.intro⟩, step308642⟩, True.intro⟩, step308643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138681 : Forces 13 101 11 [1,5,0,8,0,3,0,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step215799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215800⟩, True.intro⟩, step215801⟩, True.intro⟩, step215802⟩, True.intro⟩, True.intro⟩, step215803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215804 : Forces 13 101 12 [1,5,0,8,0,3,0,4,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215805 : Forces 13 101 12 [1,5,11,8,0,3,0,4,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step215806 : Forces 13 101 12 [1,5,0,8,11,3,0,4,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step308644 : Forces 13 101 13 [1,5,0,8,0,3,11,4,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308645 : Forces 13 101 13 [1,5,12,8,0,3,11,4,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308646 : Forces 13 101 13 [1,5,0,8,12,3,11,4,0,10,7,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step308647 : Forces 13 101 13 [1,5,0,8,0,3,11,4,12,10,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step215807 : Forces 13 101 12 [1,5,0,8,0,3,11,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step308644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308645⟩, True.intro⟩, step308646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308648 : Forces 13 101 13 [1,5,0,8,0,3,0,4,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308649 : Forces 13 101 13 [1,5,12,8,0,3,0,4,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308650 : Forces 13 101 13 [1,5,0,8,12,3,0,4,11,10,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step308651 : Forces 13 101 13 [1,5,0,8,0,3,12,4,11,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step215808 : Forces 13 101 12 [1,5,0,8,0,3,0,4,11,10,7,2] [] Required := by
  refine splitGap ?_ step308648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308649⟩, True.intro⟩, step308650⟩, True.intro⟩, step308651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138682 : Forces 13 101 11 [1,5,0,8,0,3,0,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step215804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215805⟩, True.intro⟩, step215806⟩, True.intro⟩, step215807⟩, True.intro⟩, step215808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78361 : Forces 13 101 10 [1,5,0,8,0,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step138677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138678⟩, True.intro⟩, step138679⟩, True.intro⟩, step138680⟩, True.intro⟩, step138681⟩, step138682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37136 : Forces 13 101 9 [1,5,0,8,0,3,0,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78361
  decide +kernel

theorem step138683 : Forces 13 101 11 [1,5,0,0,8,3,0,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step308652 : Forces 13 101 13 [1,5,10,0,8,3,0,4,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308653 : Forces 13 101 13 [1,5,10,12,8,3,0,4,0,0,7,2] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step308654 : Forces 13 101 13 [1,5,10,0,8,3,12,4,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step308655 : Forces 13 101 13 [1,5,10,0,8,3,0,4,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step380731 : Forces 13 101 14 [1,5,10,0,8,3,0,4,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380732 : Forces 13 101 14 [1,5,10,13,8,3,0,4,0,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step380733 : Forces 13 101 14 [1,5,10,0,8,3,13,4,0,12,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step420263 : Forces 13 101 15 [1,5,10,0,8,3,0,4,13,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420264 : Forces 13 101 15 [1,5,10,14,8,3,0,4,13,12,7,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step420265 : Forces 13 101 15 [1,5,10,0,8,3,14,4,13,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step380734 : Forces 13 101 14 [1,5,10,0,8,3,0,4,13,12,7,2] [] Required := by
  refine splitGap ?_ step420263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420264⟩, True.intro⟩, True.intro⟩, step420265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308656 : Forces 13 101 13 [1,5,10,0,8,3,0,4,0,12,7,2] [] Required := by
  refine splitGap ?_ step380731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380732⟩, True.intro⟩, True.intro⟩, step380733⟩, True.intro⟩, step380734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215809 : Forces 13 101 12 [1,5,10,0,8,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step308652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308653⟩, True.intro⟩, True.intro⟩, step308654⟩, True.intro⟩, step308655⟩, step308656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138684 : Forces 13 101 11 [1,5,10,0,8,3,0,4,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step215809
  decide +kernel

theorem step138685 : Forces 13 101 11 [1,5,0,10,8,3,0,4,0,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138686 : Forces 13 101 11 [1,5,0,0,8,3,10,4,0,0,7,2] [] Required := by
  refine priced 10005 [(98,p 0x1964c4a0624e312618929544818840c2),(164,p 0x1964c4a0624e312618929544718838c2),(99,p 0x1964c4a0524e252612929344718838c2),(1344,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step308657 : Forces 13 101 13 [1,5,0,0,8,3,0,4,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step380735 : Forces 13 101 14 [1,5,12,0,8,3,0,4,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380736 : Forces 13 101 14 [1,5,12,13,8,3,0,4,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380737 : Forces 13 101 14 [1,5,12,0,8,3,13,4,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step439369 : Forces 13 101 16 [1,5,12,0,8,3,0,4,10,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439370 : Forces 13 101 16 [1,5,12,15,8,3,0,4,10,13,7,2] [] Required := by
  refine collision 1 4 8 12 32 ?_
  decide +kernel

theorem step439371 : Forces 13 101 16 [1,5,12,0,8,3,15,4,10,13,7,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step420266 : Forces 13 101 15 [1,5,12,0,8,3,0,4,10,13,7,2] [] Required := by
  refine splitGap ?_ step439369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439370⟩, True.intro⟩, True.intro⟩, step439371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380738 : Forces 13 101 14 [1,5,12,0,8,3,0,4,10,13,7,2] [] Required := by
  refine advance 7 9 ?_ step420266
  decide +kernel

theorem step308658 : Forces 13 101 13 [1,5,12,0,8,3,0,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step380735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380736⟩, True.intro⟩, True.intro⟩, step380737⟩, True.intro⟩, True.intro⟩, step380738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308659 : Forces 13 101 13 [1,5,0,12,8,3,0,4,10,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step308660 : Forces 13 101 13 [1,5,0,0,8,3,12,4,10,0,7,2] [] Required := by
  refine priced 9997 [(370,p 0x64c5246290294714a31134618830c2),(1111,p 0x19294914a40d24318818c2),(371,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step380739 : Forces 13 101 14 [1,5,0,0,8,3,0,4,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380740 : Forces 13 101 14 [1,5,13,0,8,3,0,4,10,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step380741 : Forces 13 101 14 [1,5,0,13,8,3,0,4,10,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step380742 : Forces 13 101 14 [1,5,0,0,8,3,13,4,10,12,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step308661 : Forces 13 101 13 [1,5,0,0,8,3,0,4,10,12,7,2] [] Required := by
  refine splitGap ?_ step380739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380740⟩, step380741⟩, True.intro⟩, True.intro⟩, step380742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215810 : Forces 13 101 12 [1,5,0,0,8,3,0,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step308657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308658⟩, step308659⟩, True.intro⟩, True.intro⟩, step308660⟩, True.intro⟩, True.intro⟩, step308661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138687 : Forces 13 101 11 [1,5,0,0,8,3,0,4,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step215810
  decide +kernel

theorem step308662 : Forces 13 101 13 [1,5,0,0,8,3,0,4,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step308663 : Forces 13 101 13 [1,5,12,0,8,3,0,4,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380743 : Forces 13 101 14 [1,5,0,12,8,3,0,4,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step380744 : Forces 13 101 14 [1,5,13,12,8,3,0,4,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380745 : Forces 13 101 14 [1,5,0,12,8,3,13,4,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step380746 : Forces 13 101 14 [1,5,0,12,8,3,0,4,13,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step308664 : Forces 13 101 13 [1,5,0,12,8,3,0,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step380743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380745⟩, True.intro⟩, step380746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308665 : Forces 13 101 13 [1,5,0,0,8,3,12,4,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step380747 : Forces 13 101 14 [1,5,0,0,8,3,0,4,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380748 : Forces 13 101 14 [1,5,13,0,8,3,0,4,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420267 : Forces 13 101 15 [1,5,0,13,8,3,0,4,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step420268 : Forces 13 101 15 [1,5,14,13,8,3,0,4,12,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step420269 : Forces 13 101 15 [1,5,0,13,8,3,14,4,12,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step380749 : Forces 13 101 14 [1,5,0,13,8,3,0,4,12,10,7,2] [] Required := by
  refine splitGap ?_ step420267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380750 : Forces 13 101 14 [1,5,0,0,8,3,13,4,12,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step308666 : Forces 13 101 13 [1,5,0,0,8,3,0,4,12,10,7,2] [] Required := by
  refine splitGap ?_ step380747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380748⟩, step380749⟩, True.intro⟩, True.intro⟩, step380750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215811 : Forces 13 101 12 [1,5,0,0,8,3,0,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step308662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308663⟩, step308664⟩, True.intro⟩, True.intro⟩, step308665⟩, True.intro⟩, step308666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138688 : Forces 13 101 11 [1,5,0,0,8,3,0,4,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step215811
  decide +kernel

theorem step78362 : Forces 13 101 10 [1,5,0,0,8,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step138683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138684⟩, step138685⟩, True.intro⟩, True.intro⟩, step138686⟩, True.intro⟩, step138687⟩, step138688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37137 : Forces 13 101 9 [1,5,0,0,8,3,0,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78362
  decide +kernel

theorem step138689 : Forces 13 101 11 [1,5,0,0,0,3,8,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step138690 : Forces 13 101 11 [1,5,10,0,0,3,8,4,0,0,7,2] [] Required := by
  refine collision 1 3 5 8 15 ?_
  decide +kernel

theorem step380751 : Forces 13 101 14 [1,5,0,10,0,3,8,4,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step380752 : Forces 13 101 14 [1,5,13,10,0,3,8,4,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x154c94a0314a)] ?_
  decide +kernel

theorem step380753 : Forces 13 101 14 [1,5,0,10,13,3,8,4,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xca64a501c318818c2),(1,p 0x154c94a018c6)] ?_
  decide +kernel

theorem step380754 : Forces 13 101 14 [1,5,0,10,0,3,8,4,13,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step420270 : Forces 13 101 15 [1,5,0,10,0,3,8,4,0,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420271 : Forces 13 101 15 [1,5,14,10,0,3,8,4,0,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step420272 : Forces 13 101 15 [1,5,0,10,14,3,8,4,0,13,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step420273 : Forces 13 101 15 [1,5,0,10,0,3,8,4,14,13,7,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step380755 : Forces 13 101 14 [1,5,0,10,0,3,8,4,0,13,7,2] [] Required := by
  refine splitGap ?_ step420270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420271⟩, True.intro⟩, step420272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308667 : Forces 13 101 13 [1,5,0,10,0,3,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step380751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380752⟩, True.intro⟩, step380753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380754⟩, step380755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215812 : Forces 13 101 12 [1,5,0,10,0,3,8,4,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step308667
  decide +kernel

theorem step138691 : Forces 13 101 11 [1,5,0,10,0,3,8,4,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step215812
  decide +kernel

theorem step138692 : Forces 13 101 11 [1,5,0,0,10,3,8,4,0,0,7,2] [] Required := by
  refine priced 10005 [(98,p 0x1964c4a0624e312618929544818840c2),(164,p 0x1964c4a0624e312618929544718838c2),(99,p 0x1964c4a0524e252612929344718838c2),(1344,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step138693 : Forces 13 101 11 [1,5,0,0,0,3,8,4,10,0,7,2] [] Required := by
  refine priced 9997 [(217,p 0x19314918a40c51c628c4d13c618830c2),(870,p 0x64c524529044d24418820c2),(652,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step138694 : Forces 13 101 11 [1,5,0,0,0,3,8,4,0,10,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a5034b1c318818c2),(833,p 0x264a503491c318818c2),(1667,p 0x4c94a069218c6),(833,p 0x1325281218c6),(3333,p 0x2108)] ?_
  decide +kernel

theorem step78363 : Forces 13 101 10 [1,5,0,0,0,3,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step138689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138690⟩, step138691⟩, step138692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138693⟩, step138694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37138 : Forces 13 101 9 [1,5,0,0,0,3,8,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78363
  decide +kernel

theorem step138695 : Forces 13 101 11 [1,5,0,0,0,3,0,4,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step215813 : Forces 13 101 12 [1,5,10,0,0,3,0,4,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step380756 : Forces 13 101 14 [1,5,10,11,0,3,0,4,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380757 : Forces 13 101 14 [1,5,10,11,13,3,0,4,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380758 : Forces 13 101 14 [1,5,10,11,0,3,13,4,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step380759 : Forces 13 101 14 [1,5,10,11,0,3,0,4,8,13,7,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step308668 : Forces 13 101 13 [1,5,10,11,0,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step380756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380757⟩, True.intro⟩, step380758⟩, True.intro⟩, True.intro⟩, step380759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215814 : Forces 13 101 12 [1,5,10,11,0,3,0,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308668
  decide +kernel

theorem step380760 : Forces 13 101 14 [1,5,10,0,11,3,0,4,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380761 : Forces 13 101 14 [1,5,10,13,11,3,0,4,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380762 : Forces 13 101 14 [1,5,10,0,11,3,13,4,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step380763 : Forces 13 101 14 [1,5,10,0,11,3,0,4,8,13,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step308669 : Forces 13 101 13 [1,5,10,0,11,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step380760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380761⟩, True.intro⟩, True.intro⟩, step380762⟩, True.intro⟩, True.intro⟩, step380763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215815 : Forces 13 101 12 [1,5,10,0,11,3,0,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308669
  decide +kernel

theorem step215816 : Forces 13 101 12 [1,5,10,0,0,3,11,4,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step215817 : Forces 13 101 12 [1,5,10,0,0,3,0,4,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step138696 : Forces 13 101 11 [1,5,10,0,0,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step215813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215814⟩, step215815⟩, True.intro⟩, step215816⟩, True.intro⟩, True.intro⟩, step215817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215818 : Forces 13 101 12 [1,5,0,10,0,3,0,4,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step380764 : Forces 13 101 14 [1,5,11,10,0,3,0,4,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380765 : Forces 13 101 14 [1,5,11,10,13,3,0,4,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step380766 : Forces 13 101 14 [1,5,11,10,0,3,13,4,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step380767 : Forces 13 101 14 [1,5,11,10,0,3,0,4,8,13,7,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step308670 : Forces 13 101 13 [1,5,11,10,0,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step380764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380765⟩, True.intro⟩, step380766⟩, True.intro⟩, True.intro⟩, step380767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215819 : Forces 13 101 12 [1,5,11,10,0,3,0,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308670
  decide +kernel

theorem step380768 : Forces 13 101 14 [1,5,0,10,11,3,0,4,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380769 : Forces 13 101 14 [1,5,13,10,11,3,0,4,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380770 : Forces 13 101 14 [1,5,0,10,11,3,13,4,8,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step380771 : Forces 13 101 14 [1,5,0,10,11,3,0,4,8,13,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step308671 : Forces 13 101 13 [1,5,0,10,11,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step380768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380770⟩, True.intro⟩, True.intro⟩, step380771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215820 : Forces 13 101 12 [1,5,0,10,11,3,0,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308671
  decide +kernel

theorem step215821 : Forces 13 101 12 [1,5,0,10,0,3,11,4,8,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822314824418820c2),(834,p 0x325292294822314824418820c2)] ?_
  decide +kernel

theorem step215822 : Forces 13 101 12 [1,5,0,10,0,3,0,4,8,11,7,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138697 : Forces 13 101 11 [1,5,0,10,0,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step215818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215819⟩, True.intro⟩, step215820⟩, True.intro⟩, step215821⟩, True.intro⟩, True.intro⟩, step215822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215823 : Forces 13 101 12 [1,5,0,0,10,3,0,4,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step420274 : Forces 13 101 15 [1,5,11,0,10,3,0,4,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439372 : Forces 13 101 16 [1,5,11,14,10,3,0,4,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439373 : Forces 13 101 16 [1,5,11,14,10,3,15,4,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step439374 : Forces 13 101 16 [1,5,11,14,10,3,0,4,8,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step420275 : Forces 13 101 15 [1,5,11,14,10,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step439372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439373⟩, True.intro⟩, True.intro⟩, step439374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420276 : Forces 13 101 15 [1,5,11,0,10,3,14,4,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step439375 : Forces 13 101 16 [1,5,11,0,10,3,0,4,8,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439376 : Forces 13 101 16 [1,5,11,15,10,3,0,4,8,14,7,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step439377 : Forces 13 101 16 [1,5,11,0,10,3,15,4,8,14,7,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step420277 : Forces 13 101 15 [1,5,11,0,10,3,0,4,8,14,7,2] [] Required := by
  refine splitGap ?_ step439375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439376⟩, True.intro⟩, True.intro⟩, step439377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380772 : Forces 13 101 14 [1,5,11,0,10,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step420274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420275⟩, True.intro⟩, True.intro⟩, step420276⟩, True.intro⟩, True.intro⟩, step420277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308672 : Forces 13 101 13 [1,5,11,0,10,3,0,4,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step380772
  decide +kernel

theorem step215824 : Forces 13 101 12 [1,5,11,0,10,3,0,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308672
  decide +kernel

theorem step420278 : Forces 13 101 15 [1,5,0,11,10,3,0,4,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step420279 : Forces 13 101 15 [1,5,14,11,10,3,0,4,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step420280 : Forces 13 101 15 [1,5,0,11,10,3,14,4,8,0,7,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step420281 : Forces 13 101 15 [1,5,0,11,10,3,0,4,8,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step380773 : Forces 13 101 14 [1,5,0,11,10,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step420278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420280⟩, True.intro⟩, True.intro⟩, step420281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308673 : Forces 13 101 13 [1,5,0,11,10,3,0,4,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step380773
  decide +kernel

theorem step215825 : Forces 13 101 12 [1,5,0,11,10,3,0,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step308673
  decide +kernel

theorem step215826 : Forces 13 101 12 [1,5,0,0,10,3,11,4,8,0,7,2] [] Required := by
  refine priced 9999 [(465,p 0xc98a48c520628e314614a29334618830c2),(155,p 0x64c5246290294714a31134618830c2),(853,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step215827 : Forces 13 101 12 [1,5,0,0,10,3,0,4,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step138698 : Forces 13 101 11 [1,5,0,0,10,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step215823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215824⟩, step215825⟩, True.intro⟩, True.intro⟩, step215826⟩, True.intro⟩, True.intro⟩, step215827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138699 : Forces 13 101 11 [1,5,0,0,0,3,10,4,8,0,7,2] [] Required := by
  refine priced 9997 [(217,p 0x19314918a40c51c628c4d13c618830c2),(870,p 0x64c524529044d24418820c2),(652,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step138700 : Forces 13 101 11 [1,5,0,0,0,3,0,4,8,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x2241cc34d24318818c2)] ?_
  decide +kernel

theorem step78364 : Forces 13 101 10 [1,5,0,0,0,3,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step138695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138696⟩, step138697⟩, step138698⟩, True.intro⟩, step138699⟩, True.intro⟩, True.intro⟩, step138700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37139 : Forces 13 101 9 [1,5,0,0,0,3,0,4,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step78364
  decide +kernel

theorem step138701 : Forces 13 101 11 [1,5,0,0,0,3,0,4,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138702 : Forces 13 101 11 [1,5,10,0,0,3,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step215828 : Forces 13 101 12 [1,5,0,10,0,3,0,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215829 : Forces 13 101 12 [1,5,11,10,0,3,0,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step308674 : Forces 13 101 13 [1,5,0,10,11,3,0,4,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308675 : Forces 13 101 13 [1,5,12,10,11,3,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308676 : Forces 13 101 13 [1,5,0,10,11,3,12,4,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step308677 : Forces 13 101 13 [1,5,0,10,11,3,0,4,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step215830 : Forces 13 101 12 [1,5,0,10,11,3,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step308674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308676⟩, True.intro⟩, step308677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215831 : Forces 13 101 12 [1,5,0,10,0,3,11,4,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215832 : Forces 13 101 12 [1,5,0,10,0,3,0,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138703 : Forces 13 101 11 [1,5,0,10,0,3,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step215828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215829⟩, True.intro⟩, step215830⟩, True.intro⟩, step215831⟩, True.intro⟩, step215832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215833 : Forces 13 101 12 [1,5,0,0,10,3,0,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step215834 : Forces 13 101 12 [1,5,11,0,10,3,0,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step308678 : Forces 13 101 13 [1,5,0,11,10,3,0,4,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308679 : Forces 13 101 13 [1,5,12,11,10,3,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308680 : Forces 13 101 13 [1,5,0,11,10,3,12,4,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step308681 : Forces 13 101 13 [1,5,0,11,10,3,0,4,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step215835 : Forces 13 101 12 [1,5,0,11,10,3,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step308678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308680⟩, True.intro⟩, step308681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215836 : Forces 13 101 12 [1,5,0,0,10,3,11,4,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215837 : Forces 13 101 12 [1,5,0,0,10,3,0,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138704 : Forces 13 101 11 [1,5,0,0,10,3,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step215833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215834⟩, step215835⟩, True.intro⟩, True.intro⟩, step215836⟩, True.intro⟩, step215837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138705 : Forces 13 101 11 [1,5,0,0,0,3,10,4,0,8,7,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step138706 : Forces 13 101 11 [1,5,0,0,0,3,0,4,10,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x2241cc34d24318818c2)] ?_
  decide +kernel

theorem step78365 : Forces 13 101 10 [1,5,0,0,0,3,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step138701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138702⟩, step138703⟩, step138704⟩, True.intro⟩, step138705⟩, True.intro⟩, step138706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37140 : Forces 13 101 9 [1,5,0,0,0,3,0,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step78365
  decide +kernel

theorem step16637 : Forces 13 101 8 [1,5,0,0,0,3,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step37134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37135⟩, step37136⟩, step37137⟩, True.intro⟩, step37138⟩, True.intro⟩, step37139⟩, step37140⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
