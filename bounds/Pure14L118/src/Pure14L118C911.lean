import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21546 : Forces 14 118 10 [1,7,0,0,0,0,6,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step21547 : Forces 14 118 10 [1,7,9,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6a94940949c8a258a41842082102),(1428,p 0x5d54c94a06962108)] ?_
  decide +kernel

theorem step76918 : Forces 14 118 12 [1,7,0,9,0,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step76919 : Forces 14 118 12 [1,7,11,9,0,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4d11ca40a51852882942),(869,p 0x1b6d529281293913c52902946),(435,p 0xdaea92940949c89a2948)] ?_
  decide +kernel

theorem step124798 : Forces 14 118 13 [1,7,0,9,11,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124799 : Forces 14 118 13 [1,7,12,9,11,0,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step124800 : Forces 14 118 13 [1,7,0,9,11,12,6,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(435,p 0xdb6b94940a49c4a4c2c518828c2),(435,p 0xdb6b94940a49c4a4c2c418820c2),(434,p 0xdb6a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step156661 : Forces 14 118 14 [1,7,0,9,11,0,6,4,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156662 : Forces 14 118 14 [1,7,13,9,11,0,6,4,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step156663 : Forces 14 118 14 [1,7,0,9,11,13,6,4,12,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step156664 : Forces 14 118 14 [1,7,0,9,11,0,6,4,12,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156665 : Forces 14 118 14 [1,7,0,9,11,0,6,4,12,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124801 : Forces 14 118 13 [1,7,0,9,11,0,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step156661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156662⟩, True.intro⟩, True.intro⟩, step156663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156664⟩, step156665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156666 : Forces 14 118 14 [1,7,0,9,11,0,6,4,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156667 : Forces 14 118 14 [1,7,13,9,11,0,6,4,0,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step156668 : Forces 14 118 14 [1,7,0,9,11,13,6,4,0,12,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step171812 : Forces 14 118 15 [1,7,0,9,11,0,6,4,13,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171813 : Forces 14 118 15 [1,7,14,9,11,0,6,4,13,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step171814 : Forces 14 118 15 [1,7,0,9,11,14,6,4,13,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step171815 : Forces 14 118 15 [1,7,0,9,11,0,6,4,13,12,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step156669 : Forces 14 118 14 [1,7,0,9,11,0,6,4,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step171812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171813⟩, True.intro⟩, True.intro⟩, step171814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171816 : Forces 14 118 15 [1,7,0,9,11,0,6,4,0,12,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171817 : Forces 14 118 15 [1,7,14,9,11,0,6,4,0,12,13,3,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step171818 : Forces 14 118 15 [1,7,0,9,11,14,6,4,0,12,13,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step171819 : Forces 14 118 15 [1,7,0,9,11,0,6,4,14,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156670 : Forces 14 118 14 [1,7,0,9,11,0,6,4,0,12,13,3,2] [] Required := by
  refine splitGap ?_ step171816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171817⟩, True.intro⟩, True.intro⟩, step171818⟩, True.intro⟩, True.intro⟩, step171819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124802 : Forces 14 118 13 [1,7,0,9,11,0,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step156666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156667⟩, True.intro⟩, True.intro⟩, step156668⟩, True.intro⟩, True.intro⟩, step156669⟩, True.intro⟩, step156670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156671 : Forces 14 118 14 [1,7,0,9,11,0,6,4,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156672 : Forces 14 118 14 [1,7,13,9,11,0,6,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step156673 : Forces 14 118 14 [1,7,0,9,11,13,6,4,0,0,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x36a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step156674 : Forces 14 118 14 [1,7,0,9,11,0,6,4,13,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step171820 : Forces 14 118 15 [1,7,0,9,11,0,6,4,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171821 : Forces 14 118 15 [1,7,14,9,11,0,6,4,0,13,12,3,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step171822 : Forces 14 118 15 [1,7,0,9,11,14,6,4,0,13,12,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step171823 : Forces 14 118 15 [1,7,0,9,11,0,6,4,14,13,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step156675 : Forces 14 118 14 [1,7,0,9,11,0,6,4,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step171820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171821⟩, True.intro⟩, True.intro⟩, step171822⟩, True.intro⟩, True.intro⟩, step171823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124803 : Forces 14 118 13 [1,7,0,9,11,0,6,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step156671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156672⟩, True.intro⟩, True.intro⟩, step156673⟩, True.intro⟩, True.intro⟩, step156674⟩, step156675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76920 : Forces 14 118 12 [1,7,0,9,11,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124799⟩, True.intro⟩, True.intro⟩, step124800⟩, True.intro⟩, True.intro⟩, step124801⟩, step124802⟩, step124803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76921 : Forces 14 118 12 [1,7,0,9,0,11,6,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(423,p 0x6db5ca4a0524e25262239482c418820c2),(422,p 0x6db54a4a0524e252622394824418820c2),(563,p 0x36daa525025271e314824418820c2),(282,p 0x36aa64a5025271a294824318818c2)] ?_
  decide +kernel

theorem step124804 : Forces 14 118 13 [1,7,0,9,0,0,6,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step124805 : Forces 14 118 13 [1,7,12,9,0,0,6,4,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step124806 : Forces 14 118 13 [1,7,0,9,12,0,6,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step124807 : Forces 14 118 13 [1,7,0,9,0,12,6,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(230,p 0x36d9aa48d5206a8e294626494834518828c2),(115,p 0x1b6ca524529029472239482c418820c2),(460,p 0x1b6ca5245290294722314824418820c2),(1034,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step124808 : Forces 14 118 13 [1,7,0,9,0,0,6,4,11,12,0,3,2] [] Required := by
  refine priced 10000 [(172,p 0x366ad435691ab40d59caa641483c518828c2),(518,p 0xd9ab50d5a49a239482c518828c2),(344,p 0x6cd5a899e31482c418820c2),(173,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step124809 : Forces 14 118 13 [1,7,0,9,0,0,6,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76922 : Forces 14 118 12 [1,7,0,9,0,0,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124805⟩, True.intro⟩, step124806⟩, step124807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124808⟩, step124809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124810 : Forces 14 118 13 [1,7,0,9,0,0,6,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step124811 : Forces 14 118 13 [1,7,12,9,0,0,6,4,0,11,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x366ad45ca4a0524e4d11ca40a51852882942),(1034,p 0xd9ab51529281293913c52902946),(345,p 0x6cb5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step156676 : Forces 14 118 14 [1,7,0,9,12,0,6,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156677 : Forces 14 118 14 [1,7,13,9,12,0,6,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step156678 : Forces 14 118 14 [1,7,0,9,12,13,6,4,0,11,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step156679 : Forces 14 118 14 [1,7,0,9,12,0,6,4,13,11,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step171824 : Forces 14 118 15 [1,7,0,9,12,0,6,4,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171825 : Forces 14 118 15 [1,7,14,9,12,0,6,4,0,11,13,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step171826 : Forces 14 118 15 [1,7,0,9,12,14,6,4,0,11,13,3,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step171827 : Forces 14 118 15 [1,7,0,9,12,0,6,4,14,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156680 : Forces 14 118 14 [1,7,0,9,12,0,6,4,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171825⟩, True.intro⟩, True.intro⟩, step171826⟩, True.intro⟩, True.intro⟩, step171827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124812 : Forces 14 118 13 [1,7,0,9,12,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156677⟩, True.intro⟩, True.intro⟩, step156678⟩, True.intro⟩, True.intro⟩, step156679⟩, True.intro⟩, step156680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124813 : Forces 14 118 13 [1,7,0,9,0,12,6,4,0,11,0,3,2] [] Required := by
  refine priced 9997 [(192,p 0x366ad46cb4a0524e25262239482c418820c2),(577,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step124814 : Forces 14 118 13 [1,7,0,9,0,0,6,4,12,11,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad435691ab40d59caa6414834518828c2),(2,p 0x6cd5a89a231482c418820c2),(1,p 0x6cd5a889a29482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step124815 : Forces 14 118 13 [1,7,0,9,0,0,6,4,0,11,12,3,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a940b49c9a241482c518828c2),(1111,p 0xa94940949c89e314824418820c2),(139,p 0xa92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step76923 : Forces 14 118 12 [1,7,0,9,0,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124811⟩, True.intro⟩, step124812⟩, step124813⟩, True.intro⟩, True.intro⟩, step124814⟩, True.intro⟩, step124815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76924 : Forces 14 118 12 [1,7,0,9,0,0,6,4,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step40171 : Forces 14 118 11 [1,7,0,9,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76919⟩, True.intro⟩, step76920⟩, step76921⟩, True.intro⟩, True.intro⟩, step76922⟩, step76923⟩, step76924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21548 : Forces 14 118 10 [1,7,0,9,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step40171
  decide +kernel

theorem step76925 : Forces 14 118 12 [1,7,0,0,9,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124816 : Forces 14 118 13 [1,7,11,0,9,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step124817 : Forces 14 118 13 [1,7,11,12,9,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x6db54a4a0524e4483143188),(477,p 0x36daa5250252722398a),(476,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step124818 : Forces 14 118 13 [1,7,11,0,9,12,6,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step156681 : Forces 14 118 14 [1,7,11,0,9,0,6,4,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step156682 : Forces 14 118 14 [1,7,11,13,9,0,6,4,12,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step156683 : Forces 14 118 14 [1,7,11,0,9,13,6,4,12,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step156684 : Forces 14 118 14 [1,7,11,0,9,0,6,4,12,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444831458a41842082102)] ?_
  decide +kernel

theorem step156685 : Forces 14 118 14 [1,7,11,0,9,0,6,4,12,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step124819 : Forces 14 118 13 [1,7,11,0,9,0,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step156681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156682⟩, True.intro⟩, step156683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156684⟩, step156685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124820 : Forces 14 118 13 [1,7,11,0,9,0,6,4,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step124821 : Forces 14 118 13 [1,7,11,0,9,0,6,4,0,0,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e44731458a41842082102),(1428,p 0x2a99294073182108)] ?_
  decide +kernel

theorem step76926 : Forces 14 118 12 [1,7,11,0,9,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124817⟩, True.intro⟩, step124818⟩, True.intro⟩, True.intro⟩, step124819⟩, step124820⟩, step124821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124822 : Forces 14 118 13 [1,7,0,11,9,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124823 : Forces 14 118 13 [1,7,12,11,9,0,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step124824 : Forces 14 118 13 [1,7,0,11,9,12,6,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(435,p 0xdb6b94940a49c4a4c2c518828c2),(435,p 0xdb6b94940a49c4a4c2c418820c2),(434,p 0xdb6a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step156686 : Forces 14 118 14 [1,7,0,11,9,0,6,4,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156687 : Forces 14 118 14 [1,7,13,11,9,0,6,4,12,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step156688 : Forces 14 118 14 [1,7,0,11,9,13,6,4,12,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step156689 : Forces 14 118 14 [1,7,0,11,9,0,6,4,12,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156690 : Forces 14 118 14 [1,7,0,11,9,0,6,4,12,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124825 : Forces 14 118 13 [1,7,0,11,9,0,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step156686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156687⟩, True.intro⟩, True.intro⟩, step156688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156689⟩, step156690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156691 : Forces 14 118 14 [1,7,0,11,9,0,6,4,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156692 : Forces 14 118 14 [1,7,13,11,9,0,6,4,0,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step156693 : Forces 14 118 14 [1,7,0,11,9,13,6,4,0,12,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step156694 : Forces 14 118 14 [1,7,0,11,9,0,6,4,13,12,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step171828 : Forces 14 118 15 [1,7,0,11,9,0,6,4,0,12,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171829 : Forces 14 118 15 [1,7,14,11,9,0,6,4,0,12,13,3,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step171830 : Forces 14 118 15 [1,7,0,11,9,14,6,4,0,12,13,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171831 : Forces 14 118 15 [1,7,0,11,9,0,6,4,14,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156695 : Forces 14 118 14 [1,7,0,11,9,0,6,4,0,12,13,3,2] [] Required := by
  refine splitGap ?_ step171828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171829⟩, True.intro⟩, True.intro⟩, step171830⟩, True.intro⟩, True.intro⟩, step171831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124826 : Forces 14 118 13 [1,7,0,11,9,0,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step156691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156692⟩, True.intro⟩, True.intro⟩, step156693⟩, True.intro⟩, True.intro⟩, step156694⟩, True.intro⟩, step156695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156696 : Forces 14 118 14 [1,7,0,11,9,0,6,4,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156697 : Forces 14 118 14 [1,7,13,11,9,0,6,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step156698 : Forces 14 118 14 [1,7,0,11,9,13,6,4,0,0,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x36a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step156699 : Forces 14 118 14 [1,7,0,11,9,0,6,4,13,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step171832 : Forces 14 118 15 [1,7,0,11,9,0,6,4,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171833 : Forces 14 118 15 [1,7,14,11,9,0,6,4,0,13,12,3,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step171834 : Forces 14 118 15 [1,7,0,11,9,14,6,4,0,13,12,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step171835 : Forces 14 118 15 [1,7,0,11,9,0,6,4,14,13,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step156700 : Forces 14 118 14 [1,7,0,11,9,0,6,4,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step171832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171833⟩, True.intro⟩, True.intro⟩, step171834⟩, True.intro⟩, True.intro⟩, step171835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124827 : Forces 14 118 13 [1,7,0,11,9,0,6,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step156696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156697⟩, True.intro⟩, True.intro⟩, step156698⟩, True.intro⟩, True.intro⟩, step156699⟩, step156700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76927 : Forces 14 118 12 [1,7,0,11,9,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124823⟩, True.intro⟩, True.intro⟩, step124824⟩, True.intro⟩, True.intro⟩, step124825⟩, step124826⟩, step124827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76928 : Forces 14 118 12 [1,7,0,0,9,11,6,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(149,p 0x6db6cd4a06a4e292614929344718838c2),(1045,p 0x1b6d5292812938d24418820c2),(448,p 0x1b555252812938b1c318818c2)] ?_
  decide +kernel

theorem step124828 : Forces 14 118 13 [1,7,0,0,9,0,6,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step156701 : Forces 14 118 14 [1,7,12,0,9,0,6,4,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step171836 : Forces 14 118 15 [1,7,12,13,9,0,6,4,11,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step171837 : Forces 14 118 15 [1,7,12,13,9,14,6,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step171838 : Forces 14 118 15 [1,7,12,13,9,0,6,4,11,14,0,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step171839 : Forces 14 118 15 [1,7,12,13,9,0,6,4,11,0,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step156702 : Forces 14 118 14 [1,7,12,13,9,0,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step171836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171838⟩, step171839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156703 : Forces 14 118 14 [1,7,12,0,9,13,6,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step156704 : Forces 14 118 14 [1,7,12,0,9,0,6,4,11,13,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1b356a1ab48d5a05ace54931488c41852082902),(1,p 0x1b356a1ab48d5a05ace4c931488c41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step156705 : Forces 14 118 14 [1,7,12,0,9,0,6,4,11,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step124829 : Forces 14 118 13 [1,7,12,0,9,0,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step156701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156702⟩, True.intro⟩, step156703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156704⟩, step156705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124830 : Forces 14 118 13 [1,7,0,12,9,0,6,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step124831 : Forces 14 118 13 [1,7,0,0,9,12,6,4,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step124832 : Forces 14 118 13 [1,7,0,0,9,0,6,4,11,12,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x366ad435691ab40d59ca9462913c518828c2)] ?_
  decide +kernel

theorem step124833 : Forces 14 118 13 [1,7,0,0,9,0,6,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step76929 : Forces 14 118 12 [1,7,0,0,9,0,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124829⟩, step124830⟩, True.intro⟩, step124831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124832⟩, step124833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124834 : Forces 14 118 13 [1,7,0,0,9,0,6,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124835 : Forces 14 118 13 [1,7,12,0,9,0,6,4,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step156706 : Forces 14 118 14 [1,7,0,12,9,0,6,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156707 : Forces 14 118 14 [1,7,13,12,9,0,6,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step156708 : Forces 14 118 14 [1,7,0,12,9,13,6,4,0,11,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step156709 : Forces 14 118 14 [1,7,0,12,9,0,6,4,13,11,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step171840 : Forces 14 118 15 [1,7,0,12,9,0,6,4,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171841 : Forces 14 118 15 [1,7,14,12,9,0,6,4,0,11,13,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step171842 : Forces 14 118 15 [1,7,0,12,9,14,6,4,0,11,13,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step171843 : Forces 14 118 15 [1,7,0,12,9,0,6,4,14,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156710 : Forces 14 118 14 [1,7,0,12,9,0,6,4,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171841⟩, True.intro⟩, True.intro⟩, step171842⟩, True.intro⟩, True.intro⟩, step171843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124836 : Forces 14 118 13 [1,7,0,12,9,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156707⟩, True.intro⟩, True.intro⟩, step156708⟩, True.intro⟩, True.intro⟩, step156709⟩, True.intro⟩, step156710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124837 : Forces 14 118 13 [1,7,0,0,9,12,6,4,0,11,0,3,2] [] Required := by
  refine priced 9998 [(196,p 0x366ad46cd4a06a4e312614929344718838c2),(131,p 0xd9ab515292814938d24418820c2),(849,p 0xd9ab515292812938d24418820c2),(131,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step124838 : Forces 14 118 13 [1,7,0,0,9,0,6,4,12,11,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x366ad435691ab40d59ca9462913c518828c2)] ?_
  decide +kernel

theorem step156711 : Forces 14 118 14 [1,7,0,0,9,0,6,4,0,11,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step156712 : Forces 14 118 14 [1,7,13,0,9,0,6,4,0,11,12,3,2] [] Required := by
  refine priced 5 [(1,p 0x1529281293911cc5162106)] ?_
  decide +kernel

theorem step171844 : Forces 14 118 15 [1,7,0,13,9,0,6,4,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171845 : Forces 14 118 15 [1,7,14,13,9,0,6,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step171846 : Forces 14 118 15 [1,7,0,13,9,14,6,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step171847 : Forces 14 118 15 [1,7,0,13,9,0,6,4,14,11,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step156713 : Forces 14 118 14 [1,7,0,13,9,0,6,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step171844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171845⟩, True.intro⟩, True.intro⟩, step171846⟩, True.intro⟩, True.intro⟩, step171847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156714 : Forces 14 118 14 [1,7,0,0,9,13,6,4,0,11,12,3,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step156715 : Forces 14 118 14 [1,7,0,0,9,0,6,4,13,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step124839 : Forces 14 118 13 [1,7,0,0,9,0,6,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step156711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156712⟩, step156713⟩, True.intro⟩, step156714⟩, True.intro⟩, True.intro⟩, step156715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76930 : Forces 14 118 12 [1,7,0,0,9,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124835⟩, step124836⟩, True.intro⟩, step124837⟩, True.intro⟩, True.intro⟩, step124838⟩, True.intro⟩, step124839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76931 : Forces 14 118 12 [1,7,0,0,9,0,6,4,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step40172 : Forces 14 118 11 [1,7,0,0,9,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76926⟩, step76927⟩, True.intro⟩, step76928⟩, True.intro⟩, True.intro⟩, step76929⟩, step76930⟩, step76931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21549 : Forces 14 118 10 [1,7,0,0,9,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step40172
  decide +kernel

theorem step21550 : Forces 14 118 10 [1,7,0,0,0,9,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(91,p 0xdb6d9a940a49c524c4d12c418820c2),(457,p 0xdb6a94940a49c4a4c44f2c418820c2),(457,p 0xdb6a94940949c4a4c44d24418820c2),(411,p 0x6db54a4a04a4e3cd24418820c2),(319,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step21551 : Forces 14 118 10 [1,7,0,0,0,0,6,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step21552 : Forces 14 118 10 [1,7,0,0,0,0,6,4,0,9,0,3,2] [] Required := by
  refine priced 10004 [(78,p 0xd9ab51b35281a93954d134518828c2),(387,p 0xd9ab515292814939144d2c418820c2),(465,p 0xd9ab515292814939144b2c418820c2),(388,p 0xd9ab515292814939144b24418820c2),(232,p 0xd9ab51529281293913cb24318818c2),(621,p 0x162108)] ?_
  decide +kernel

theorem step21553 : Forces 14 118 10 [1,7,0,0,0,0,6,4,0,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x55325281e59218c6),(1,p 0x55325281a59218c6),(1,p 0x294a1a59218c6),(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step11552 : Forces 14 118 9 [1,7,0,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21547⟩, step21548⟩, step21549⟩, step21550⟩, True.intro⟩, True.intro⟩, step21551⟩, step21552⟩, step21553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4866 : Forces 14 118 8 [1,7,0,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11552
  decide +kernel

theorem step4867 : Forces 14 118 8 [1,0,7,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(102,p 0x1b6db31281493934cf1883162882),(102,p 0x1b6d7292814939344d1483162882),(204,p 0x1b6d7292814939344b1483122082),(816,p 0x1b6d5292812939144b1483122082),(103,p 0x1b6d529281293913cb1483122082),(408,p 0x1b555252812938f34b10830e1882)] ?_
  decide +kernel

end Pure14L118
