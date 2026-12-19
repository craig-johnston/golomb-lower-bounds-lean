import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31458 : Forces 13 101 9 [1,0,0,7,0,6,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step122025 : Forces 13 101 11 [1,8,0,7,0,6,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step194817 : Forces 13 101 12 [1,8,10,7,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194818 : Forces 13 101 12 [1,8,10,7,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step194819 : Forces 13 101 12 [1,8,10,7,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step283610 : Forces 13 101 13 [1,8,10,7,0,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283611 : Forces 13 101 13 [1,8,10,7,12,6,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283612 : Forces 13 101 13 [1,8,10,7,0,6,12,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step283613 : Forces 13 101 13 [1,8,10,7,0,6,0,4,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step194820 : Forces 13 101 12 [1,8,10,7,0,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283611⟩, True.intro⟩, step283612⟩, True.intro⟩, True.intro⟩, step283613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283614 : Forces 13 101 13 [1,8,10,7,0,6,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step283615 : Forces 13 101 13 [1,8,10,7,12,6,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283616 : Forces 13 101 13 [1,8,10,7,0,6,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step283617 : Forces 13 101 13 [1,8,10,7,0,6,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194821 : Forces 13 101 12 [1,8,10,7,0,6,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283615⟩, True.intro⟩, step283616⟩, True.intro⟩, step283617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122026 : Forces 13 101 11 [1,8,10,7,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194818⟩, True.intro⟩, step194819⟩, True.intro⟩, step194820⟩, step194821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194822 : Forces 13 101 12 [1,8,0,7,10,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194823 : Forces 13 101 12 [1,8,11,7,10,6,0,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step194824 : Forces 13 101 12 [1,8,0,7,10,6,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step283618 : Forces 13 101 13 [1,8,0,7,10,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283619 : Forces 13 101 13 [1,8,12,7,10,6,0,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283620 : Forces 13 101 13 [1,8,0,7,10,6,12,4,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283621 : Forces 13 101 13 [1,8,0,7,10,6,0,4,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194825 : Forces 13 101 12 [1,8,0,7,10,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283620⟩, True.intro⟩, True.intro⟩, step283621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194826 : Forces 13 101 12 [1,8,0,7,10,6,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122027 : Forces 13 101 11 [1,8,0,7,10,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194824⟩, True.intro⟩, step194825⟩, step194826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194827 : Forces 13 101 12 [1,8,0,7,0,6,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194828 : Forces 13 101 12 [1,8,11,7,0,6,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step283622 : Forces 13 101 13 [1,8,0,7,11,6,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283623 : Forces 13 101 13 [1,8,12,7,11,6,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step283624 : Forces 13 101 13 [1,8,0,7,11,6,10,4,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step283625 : Forces 13 101 13 [1,8,0,7,11,6,10,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194829 : Forces 13 101 12 [1,8,0,7,11,6,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283624⟩, step283625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283626 : Forces 13 101 13 [1,8,0,7,0,6,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283627 : Forces 13 101 13 [1,8,12,7,0,6,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step283628 : Forces 13 101 13 [1,8,0,7,12,6,10,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step283629 : Forces 13 101 13 [1,8,0,7,0,6,10,4,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194830 : Forces 13 101 12 [1,8,0,7,0,6,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283627⟩, True.intro⟩, step283628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194831 : Forces 13 101 12 [1,8,0,7,0,6,10,4,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122028 : Forces 13 101 11 [1,8,0,7,0,6,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194828⟩, True.intro⟩, step194829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194830⟩, step194831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194832 : Forces 13 101 12 [1,8,0,7,0,6,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283630 : Forces 13 101 13 [1,8,11,7,0,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283631 : Forces 13 101 13 [1,8,11,7,12,6,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step283632 : Forces 13 101 13 [1,8,11,7,0,6,12,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step283633 : Forces 13 101 13 [1,8,11,7,0,6,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194833 : Forces 13 101 12 [1,8,11,7,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283631⟩, True.intro⟩, step283632⟩, True.intro⟩, True.intro⟩, step283633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283634 : Forces 13 101 13 [1,8,0,7,11,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283635 : Forces 13 101 13 [1,8,12,7,11,6,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283636 : Forces 13 101 13 [1,8,0,7,11,6,12,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step283637 : Forces 13 101 13 [1,8,0,7,11,6,0,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194834 : Forces 13 101 12 [1,8,0,7,11,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283636⟩, True.intro⟩, True.intro⟩, step283637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283638 : Forces 13 101 13 [1,8,0,7,0,6,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283639 : Forces 13 101 13 [1,8,12,7,0,6,11,4,10,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step283640 : Forces 13 101 13 [1,8,0,7,12,6,11,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step283641 : Forces 13 101 13 [1,8,0,7,0,6,11,4,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194835 : Forces 13 101 12 [1,8,0,7,0,6,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283639⟩, True.intro⟩, step283640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194836 : Forces 13 101 12 [1,8,0,7,0,6,0,4,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step122029 : Forces 13 101 11 [1,8,0,7,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194833⟩, True.intro⟩, step194834⟩, True.intro⟩, step194835⟩, True.intro⟩, True.intro⟩, step194836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194837 : Forces 13 101 12 [1,8,0,7,0,6,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365928 : Forces 13 101 14 [1,8,11,7,0,6,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step365929 : Forces 13 101 14 [1,8,11,7,13,6,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step365930 : Forces 13 101 14 [1,8,11,7,0,6,13,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step365931 : Forces 13 101 14 [1,8,11,7,0,6,0,4,13,10,2,3] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step283642 : Forces 13 101 13 [1,8,11,7,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365929⟩, True.intro⟩, step365930⟩, True.intro⟩, step365931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194838 : Forces 13 101 12 [1,8,11,7,0,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283642
  decide +kernel

theorem step365932 : Forces 13 101 14 [1,8,0,7,11,6,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step412668 : Forces 13 101 15 [1,8,13,7,11,6,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step412669 : Forces 13 101 15 [1,8,13,7,11,6,14,4,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step412670 : Forces 13 101 15 [1,8,13,7,11,6,0,4,14,10,2,3] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step365933 : Forces 13 101 14 [1,8,13,7,11,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412669⟩, True.intro⟩, step412670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365934 : Forces 13 101 14 [1,8,0,7,11,6,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step365935 : Forces 13 101 14 [1,8,0,7,11,6,0,4,13,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step283643 : Forces 13 101 13 [1,8,0,7,11,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365934⟩, True.intro⟩, step365935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194839 : Forces 13 101 12 [1,8,0,7,11,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283643
  decide +kernel

theorem step194840 : Forces 13 101 12 [1,8,0,7,0,6,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194841 : Forces 13 101 12 [1,8,0,7,0,6,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step122030 : Forces 13 101 11 [1,8,0,7,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194838⟩, True.intro⟩, step194839⟩, True.intro⟩, step194840⟩, True.intro⟩, step194841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66627 : Forces 13 101 10 [1,8,0,7,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step122025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122026⟩, True.intro⟩, step122027⟩, True.intro⟩, step122028⟩, True.intro⟩, step122029⟩, step122030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31459 : Forces 13 101 9 [1,8,0,7,0,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66627
  decide +kernel

theorem step66628 : Forces 13 101 10 [1,0,8,7,0,6,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194842 : Forces 13 101 12 [1,9,8,7,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194843 : Forces 13 101 12 [1,9,8,7,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step194844 : Forces 13 101 12 [1,9,8,7,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step194845 : Forces 13 101 12 [1,9,8,7,0,6,0,4,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step194846 : Forces 13 101 12 [1,9,8,7,0,6,0,4,0,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1725282241cc3462902946),(1,p 0xb92941120e61a2948)] ?_
  decide +kernel

theorem step122031 : Forces 13 101 11 [1,9,8,7,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194843⟩, True.intro⟩, step194844⟩, True.intro⟩, step194845⟩, step194846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66629 : Forces 13 101 10 [1,9,8,7,0,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122031
  decide +kernel

theorem step66630 : Forces 13 101 10 [1,0,8,7,9,6,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step66631 : Forces 13 101 10 [1,0,8,7,0,6,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step122032 : Forces 13 101 11 [1,0,8,7,0,6,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step283644 : Forces 13 101 13 [1,10,8,7,0,6,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283645 : Forces 13 101 13 [1,10,8,7,12,6,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283646 : Forces 13 101 13 [1,10,8,7,0,6,12,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step283647 : Forces 13 101 13 [1,10,8,7,0,6,0,4,9,12,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step194847 : Forces 13 101 12 [1,10,8,7,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283645⟩, True.intro⟩, step283646⟩, True.intro⟩, True.intro⟩, step283647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122033 : Forces 13 101 11 [1,10,8,7,0,6,0,4,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step194847
  decide +kernel

theorem step122034 : Forces 13 101 11 [1,0,8,7,10,6,0,4,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step122035 : Forces 13 101 11 [1,0,8,7,0,6,10,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x326292314822394818a3122082)] ?_
  decide +kernel

theorem step122036 : Forces 13 101 11 [1,0,8,7,0,6,0,4,9,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step66632 : Forces 13 101 10 [1,0,8,7,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step122032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122033⟩, True.intro⟩, True.intro⟩, step122034⟩, True.intro⟩, step122035⟩, True.intro⟩, True.intro⟩, step122036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122037 : Forces 13 101 11 [1,0,8,7,0,6,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step122038 : Forces 13 101 11 [1,10,8,7,0,6,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step122039 : Forces 13 101 11 [1,0,8,7,10,6,0,4,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step122040 : Forces 13 101 11 [1,0,8,7,0,6,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step122041 : Forces 13 101 11 [1,0,8,7,0,6,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66633 : Forces 13 101 10 [1,0,8,7,0,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step122037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122038⟩, True.intro⟩, True.intro⟩, step122039⟩, True.intro⟩, step122040⟩, True.intro⟩, step122041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31460 : Forces 13 101 9 [1,0,8,7,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66629⟩, True.intro⟩, True.intro⟩, step66630⟩, True.intro⟩, step66631⟩, True.intro⟩, step66632⟩, step66633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31461 : Forces 13 101 9 [1,0,0,7,8,6,0,4,0,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x32c98941524e61072883906962882),(2,p 0x32c98941320e61072883906962882),(1,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step66634 : Forces 13 101 10 [1,0,0,7,0,6,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step194848 : Forces 13 101 12 [1,9,0,7,0,6,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194849 : Forces 13 101 12 [1,9,11,7,0,6,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step194850 : Forces 13 101 12 [1,9,0,7,11,6,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step194851 : Forces 13 101 12 [1,9,0,7,0,6,8,4,11,0,2,3] [] Required := by
  refine priced 9997 [(238,p 0xc98a48c520628e314626494844618830c2),(714,p 0x32629231482239482c418820c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step194852 : Forces 13 101 12 [1,9,0,7,0,6,8,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step122042 : Forces 13 101 11 [1,9,0,7,0,6,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194849⟩, True.intro⟩, step194850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194851⟩, step194852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66635 : Forces 13 101 10 [1,9,0,7,0,6,8,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122042
  decide +kernel

theorem step122043 : Forces 13 101 11 [1,0,9,7,0,6,8,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step122044 : Forces 13 101 11 [1,10,9,7,0,6,8,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step122045 : Forces 13 101 11 [1,0,9,7,10,6,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step122046 : Forces 13 101 11 [1,0,9,7,0,6,8,4,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step122047 : Forces 13 101 11 [1,0,9,7,0,6,8,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step66636 : Forces 13 101 10 [1,0,9,7,0,6,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step122043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122044⟩, True.intro⟩, True.intro⟩, step122045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122046⟩, step122047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66637 : Forces 13 101 10 [1,0,0,7,9,6,8,4,0,0,2,3] [] Required := by
  refine priced 10000 [(625,p 0xcb26250312714930949489a3082),(312,p 0x194c94a038e1882),(313,p 0xc52838a1082)] ?_
  decide +kernel

theorem step66638 : Forces 13 101 10 [1,0,0,7,0,6,8,4,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66639 : Forces 13 101 10 [1,0,0,7,0,6,8,4,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step31462 : Forces 13 101 9 [1,0,0,7,0,6,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66635⟩, step66636⟩, True.intro⟩, step66637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66638⟩, step66639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66640 : Forces 13 101 10 [1,0,0,7,0,6,0,4,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step194853 : Forces 13 101 12 [1,9,0,7,0,6,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365936 : Forces 13 101 14 [1,9,11,7,0,6,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365937 : Forces 13 101 14 [1,9,11,7,13,6,0,4,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step412671 : Forces 13 101 15 [1,9,11,7,0,6,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412672 : Forces 13 101 15 [1,9,11,7,14,6,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step412673 : Forces 13 101 15 [1,9,11,7,0,6,13,4,8,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365938 : Forces 13 101 14 [1,9,11,7,0,6,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365939 : Forces 13 101 14 [1,9,11,7,0,6,0,4,8,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283648 : Forces 13 101 13 [1,9,11,7,0,6,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365937⟩, True.intro⟩, step365938⟩, True.intro⟩, True.intro⟩, step365939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194854 : Forces 13 101 12 [1,9,11,7,0,6,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step283648
  decide +kernel

theorem step194855 : Forces 13 101 12 [1,9,0,7,11,6,0,4,8,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c834518828c2),(638,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c839841ca2c418820c2)] ?_
  decide +kernel

theorem step194856 : Forces 13 101 12 [1,9,0,7,0,6,11,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x326292314822394834418820c2)] ?_
  decide +kernel

theorem step194857 : Forces 13 101 12 [1,9,0,7,0,6,0,4,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122048 : Forces 13 101 11 [1,9,0,7,0,6,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194854⟩, True.intro⟩, step194855⟩, True.intro⟩, step194856⟩, True.intro⟩, True.intro⟩, step194857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66641 : Forces 13 101 10 [1,9,0,7,0,6,0,4,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122048
  decide +kernel

theorem step66642 : Forces 13 101 10 [1,0,9,7,0,6,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314918a41324e622314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66643 : Forces 13 101 10 [1,0,0,7,9,6,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step66644 : Forces 13 101 10 [1,0,0,7,0,6,9,4,8,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66645 : Forces 13 101 10 [1,0,0,7,0,6,0,4,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step31463 : Forces 13 101 9 [1,0,0,7,0,6,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step66640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66641⟩, step66642⟩, True.intro⟩, step66643⟩, True.intro⟩, step66644⟩, True.intro⟩, True.intro⟩, step66645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66646 : Forces 13 101 10 [1,0,0,7,0,6,0,4,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step66647 : Forces 13 101 10 [1,9,0,7,0,6,0,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step194858 : Forces 13 101 12 [1,0,9,7,0,6,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step412674 : Forces 13 101 15 [1,11,9,7,0,6,0,4,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step412675 : Forces 13 101 15 [1,11,9,7,14,6,0,4,0,8,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step412676 : Forces 13 101 15 [1,11,9,7,0,6,14,4,0,8,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step412677 : Forces 13 101 15 [1,11,9,7,0,6,0,4,14,8,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step365940 : Forces 13 101 14 [1,11,9,7,0,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step412674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412675⟩, True.intro⟩, step412676⟩, True.intro⟩, step412677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283649 : Forces 13 101 13 [1,11,9,7,0,6,0,4,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step365940
  decide +kernel

theorem step194859 : Forces 13 101 12 [1,11,9,7,0,6,0,4,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step283649
  decide +kernel

theorem step194860 : Forces 13 101 12 [1,0,9,7,11,6,0,4,0,8,2,3] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x12949120e60e1882)] ?_
  decide +kernel

theorem step283650 : Forces 13 101 13 [1,0,9,7,0,6,11,4,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step283651 : Forces 13 101 13 [1,12,9,7,0,6,11,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step283652 : Forces 13 101 13 [1,0,9,7,12,6,11,4,0,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step283653 : Forces 13 101 13 [1,0,9,7,0,6,11,4,12,8,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step194861 : Forces 13 101 12 [1,0,9,7,0,6,11,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step283650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step283651⟩, True.intro⟩, True.intro⟩, step283652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194862 : Forces 13 101 12 [1,0,9,7,0,6,0,4,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step122049 : Forces 13 101 11 [1,0,9,7,0,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194859⟩, True.intro⟩, True.intro⟩, step194860⟩, True.intro⟩, step194861⟩, True.intro⟩, step194862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66648 : Forces 13 101 10 [1,0,9,7,0,6,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step122049
  decide +kernel

theorem step66649 : Forces 13 101 10 [1,0,0,7,9,6,0,4,0,8,2,3] [] Required := by
  refine priced 9998 [(588,p 0xc98941524e61072883906962882),(392,p 0xc98941320e61072873906962882),(196,p 0x839c38a1082),(883,p 0xa1082)] ?_
  decide +kernel

theorem step66650 : Forces 13 101 10 [1,0,0,7,0,6,9,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step66651 : Forces 13 101 10 [1,0,0,7,0,6,0,4,9,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step31464 : Forces 13 101 9 [1,0,0,7,0,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step66646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66647⟩, step66648⟩, True.intro⟩, step66649⟩, True.intro⟩, step66650⟩, True.intro⟩, step66651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14245 : Forces 13 101 8 [1,0,0,7,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31459⟩, step31460⟩, True.intro⟩, step31461⟩, True.intro⟩, step31462⟩, True.intro⟩, step31463⟩, step31464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31465 : Forces 13 101 9 [1,0,0,0,7,6,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step122050 : Forces 13 101 11 [1,8,0,0,7,6,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step194863 : Forces 13 101 12 [1,8,10,0,7,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194864 : Forces 13 101 12 [1,8,10,11,7,6,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283654 : Forces 13 101 13 [1,8,10,0,7,6,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step283655 : Forces 13 101 13 [1,8,10,12,7,6,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step412678 : Forces 13 101 15 [1,8,10,0,7,6,11,4,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412679 : Forces 13 101 15 [1,8,10,14,7,6,11,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412680 : Forces 13 101 15 [1,8,10,0,7,6,11,4,12,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step365941 : Forces 13 101 14 [1,8,10,0,7,6,11,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step412678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283656 : Forces 13 101 13 [1,8,10,0,7,6,11,4,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step365941
  decide +kernel

theorem step283657 : Forces 13 101 13 [1,8,10,0,7,6,11,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194865 : Forces 13 101 12 [1,8,10,0,7,6,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283656⟩, step283657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283658 : Forces 13 101 13 [1,8,10,0,7,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283659 : Forces 13 101 13 [1,8,10,12,7,6,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step283660 : Forces 13 101 13 [1,8,10,0,7,6,12,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step283661 : Forces 13 101 13 [1,8,10,0,7,6,0,4,11,12,2,3] [] Required := by
  refine priced 7 [(1,p 0x990730839468a41842082102)] ?_
  decide +kernel

theorem step194866 : Forces 13 101 12 [1,8,10,0,7,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283659⟩, True.intro⟩, True.intro⟩, step283660⟩, True.intro⟩, True.intro⟩, step283661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194867 : Forces 13 101 12 [1,8,10,0,7,6,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122051 : Forces 13 101 11 [1,8,10,0,7,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194864⟩, True.intro⟩, True.intro⟩, step194865⟩, True.intro⟩, step194866⟩, step194867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194868 : Forces 13 101 12 [1,8,0,10,7,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194869 : Forces 13 101 12 [1,8,11,10,7,6,0,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step194870 : Forces 13 101 12 [1,8,0,10,7,6,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step283662 : Forces 13 101 13 [1,8,0,10,7,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283663 : Forces 13 101 13 [1,8,12,10,7,6,0,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283664 : Forces 13 101 13 [1,8,0,10,7,6,12,4,11,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step283665 : Forces 13 101 13 [1,8,0,10,7,6,0,4,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194871 : Forces 13 101 12 [1,8,0,10,7,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283664⟩, True.intro⟩, True.intro⟩, step283665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194872 : Forces 13 101 12 [1,8,0,10,7,6,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122052 : Forces 13 101 11 [1,8,0,10,7,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194870⟩, True.intro⟩, step194871⟩, step194872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194873 : Forces 13 101 12 [1,8,0,0,7,6,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194874 : Forces 13 101 12 [1,8,11,0,7,6,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step194875 : Forces 13 101 12 [1,8,0,11,7,6,10,4,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x65931281493894984a4a34518828c2),(2,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step194876 : Forces 13 101 12 [1,8,0,0,7,6,10,4,11,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x326292314814a39134518828c2),(2,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step194877 : Forces 13 101 12 [1,8,0,0,7,6,10,4,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122053 : Forces 13 101 11 [1,8,0,0,7,6,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194874⟩, step194875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194876⟩, step194877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194878 : Forces 13 101 12 [1,8,0,0,7,6,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step283666 : Forces 13 101 13 [1,8,11,0,7,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283667 : Forces 13 101 13 [1,8,11,12,7,6,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step436060 : Forces 13 101 16 [1,8,11,0,7,6,12,4,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436061 : Forces 13 101 16 [1,8,11,15,7,6,12,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step436062 : Forces 13 101 16 [1,8,11,0,7,6,12,4,10,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step412681 : Forces 13 101 15 [1,8,11,0,7,6,12,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step436060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365942 : Forces 13 101 14 [1,8,11,0,7,6,12,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412681
  decide +kernel

theorem step283668 : Forces 13 101 13 [1,8,11,0,7,6,12,4,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step365942
  decide +kernel

theorem step283669 : Forces 13 101 13 [1,8,11,0,7,6,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194879 : Forces 13 101 12 [1,8,11,0,7,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283667⟩, True.intro⟩, True.intro⟩, step283668⟩, True.intro⟩, True.intro⟩, step283669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283670 : Forces 13 101 13 [1,8,0,11,7,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283671 : Forces 13 101 13 [1,8,12,11,7,6,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283672 : Forces 13 101 13 [1,8,0,11,7,6,12,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step283673 : Forces 13 101 13 [1,8,0,11,7,6,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194880 : Forces 13 101 12 [1,8,0,11,7,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283672⟩, True.intro⟩, True.intro⟩, step283673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194881 : Forces 13 101 12 [1,8,0,0,7,6,11,4,10,0,2,3] [] Required := by
  refine priced 10002 [(645,p 0x326292314816a39134518828c2),(323,p 0x19314918a40d2c418820c2)] ?_
  decide +kernel

theorem step194882 : Forces 13 101 12 [1,8,0,0,7,6,0,4,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122054 : Forces 13 101 11 [1,8,0,0,7,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194879⟩, step194880⟩, True.intro⟩, True.intro⟩, step194881⟩, True.intro⟩, True.intro⟩, step194882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194883 : Forces 13 101 12 [1,8,0,0,7,6,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step412682 : Forces 13 101 15 [1,8,11,0,7,6,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445799 : Forces 13 101 17 [1,8,11,14,7,6,0,4,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445800 : Forces 13 101 17 [1,8,11,14,7,6,16,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step445801 : Forces 13 101 17 [1,8,11,14,7,6,0,4,16,10,2,3] [] Required := by
  refine collision 2 5 7 11 32 ?_
  decide +kernel

theorem step436063 : Forces 13 101 16 [1,8,11,14,7,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step445799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445800⟩, True.intro⟩, step445801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412683 : Forces 13 101 15 [1,8,11,14,7,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436063
  decide +kernel

theorem step412684 : Forces 13 101 15 [1,8,11,0,7,6,14,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step445802 : Forces 13 101 17 [1,8,11,0,7,6,0,4,14,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445803 : Forces 13 101 17 [1,8,11,16,7,6,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step445804 : Forces 13 101 17 [1,8,11,0,7,6,16,4,14,10,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step436064 : Forces 13 101 16 [1,8,11,0,7,6,0,4,14,10,2,3] [] Required := by
  refine splitGap ?_ step445802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445803⟩, True.intro⟩, True.intro⟩, step445804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412685 : Forces 13 101 15 [1,8,11,0,7,6,0,4,14,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436064
  decide +kernel

theorem step365943 : Forces 13 101 14 [1,8,11,0,7,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412683⟩, True.intro⟩, True.intro⟩, step412684⟩, True.intro⟩, step412685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283674 : Forces 13 101 13 [1,8,11,0,7,6,0,4,0,10,2,3] [] Required := by
  refine advance 4 6 ?_ step365943
  decide +kernel

theorem step194884 : Forces 13 101 12 [1,8,11,0,7,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283674
  decide +kernel

theorem step412686 : Forces 13 101 15 [1,8,0,11,7,6,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step445805 : Forces 13 101 17 [1,8,14,11,7,6,0,4,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445806 : Forces 13 101 17 [1,8,14,11,7,6,16,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step445807 : Forces 13 101 17 [1,8,14,11,7,6,0,4,16,10,2,3] [] Required := by
  refine collision 2 5 7 11 32 ?_
  decide +kernel

theorem step436065 : Forces 13 101 16 [1,8,14,11,7,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step445805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445806⟩, True.intro⟩, step445807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412687 : Forces 13 101 15 [1,8,14,11,7,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436065
  decide +kernel

theorem step412688 : Forces 13 101 15 [1,8,0,11,7,6,14,4,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step412689 : Forces 13 101 15 [1,8,0,11,7,6,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step365944 : Forces 13 101 14 [1,8,0,11,7,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412688⟩, True.intro⟩, step412689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283675 : Forces 13 101 13 [1,8,0,11,7,6,0,4,0,10,2,3] [] Required := by
  refine advance 4 6 ?_ step365944
  decide +kernel

theorem step194885 : Forces 13 101 12 [1,8,0,11,7,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283675
  decide +kernel

theorem step194886 : Forces 13 101 12 [1,8,0,0,7,6,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194887 : Forces 13 101 12 [1,8,0,0,7,6,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step122055 : Forces 13 101 11 [1,8,0,0,7,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194884⟩, step194885⟩, True.intro⟩, True.intro⟩, step194886⟩, True.intro⟩, step194887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66652 : Forces 13 101 10 [1,8,0,0,7,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step122050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122051⟩, step122052⟩, True.intro⟩, True.intro⟩, step122053⟩, True.intro⟩, step122054⟩, step122055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31466 : Forces 13 101 9 [1,8,0,0,7,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66652
  decide +kernel

theorem step66653 : Forces 13 101 10 [1,0,8,0,7,6,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step194888 : Forces 13 101 12 [1,9,8,0,7,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194889 : Forces 13 101 12 [1,9,8,11,7,6,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step194890 : Forces 13 101 12 [1,9,8,0,7,6,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step283676 : Forces 13 101 13 [1,9,8,0,7,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283677 : Forces 13 101 13 [1,9,8,12,7,6,0,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283678 : Forces 13 101 13 [1,9,8,0,7,6,12,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step283679 : Forces 13 101 13 [1,9,8,0,7,6,0,4,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194891 : Forces 13 101 12 [1,9,8,0,7,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283677⟩, True.intro⟩, True.intro⟩, step283678⟩, True.intro⟩, True.intro⟩, step283679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194892 : Forces 13 101 12 [1,9,8,0,7,6,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122056 : Forces 13 101 11 [1,9,8,0,7,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194889⟩, True.intro⟩, True.intro⟩, step194890⟩, True.intro⟩, step194891⟩, step194892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66654 : Forces 13 101 10 [1,9,8,0,7,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122056
  decide +kernel

theorem step66655 : Forces 13 101 10 [1,0,8,9,7,6,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step66656 : Forces 13 101 10 [1,0,8,0,7,6,9,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step66657 : Forces 13 101 10 [1,0,8,0,7,6,0,4,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step122057 : Forces 13 101 11 [1,0,8,0,7,6,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step122058 : Forces 13 101 11 [1,10,8,0,7,6,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step122059 : Forces 13 101 11 [1,0,8,10,7,6,0,4,0,9,2,3] [] Required := by
  refine priced 10000 [(556,p 0x3262504c839841ca20e4162882),(555,p 0x3262504c839841ca1ce4122082),(556,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step122060 : Forces 13 101 11 [1,0,8,0,7,6,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step122061 : Forces 13 101 11 [1,0,8,0,7,6,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66658 : Forces 13 101 10 [1,0,8,0,7,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step122057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122058⟩, True.intro⟩, step122059⟩, True.intro⟩, True.intro⟩, step122060⟩, True.intro⟩, step122061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31467 : Forces 13 101 9 [1,0,8,0,7,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66654⟩, True.intro⟩, step66655⟩, True.intro⟩, True.intro⟩, step66656⟩, True.intro⟩, step66657⟩, step66658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31468 : Forces 13 101 9 [1,0,0,8,7,6,0,4,0,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x32c98941524e61072883906962882),(2,p 0x32c98941320e61072883906962882),(1,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step31469 : Forces 13 101 9 [1,0,0,0,7,6,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31470 : Forces 13 101 9 [1,0,0,0,7,6,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc24e51e6962882),(278,p 0x32629231482649cc24e51e6922082),(555,p 0x32629231482649cc20e51a6922082),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step31471 : Forces 13 101 9 [1,0,0,0,7,6,0,4,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step14246 : Forces 13 101 8 [1,0,0,0,7,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31466⟩, step31467⟩, step31468⟩, True.intro⟩, True.intro⟩, step31469⟩, True.intro⟩, step31470⟩, step31471⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
