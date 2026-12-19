import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32645 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step61692 : Forces 14 118 12 [1,3,10,0,0,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step61693 : Forces 14 118 12 [1,3,10,11,0,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x366ad454a4a0990730f18a40a51852882942),(833,p 0x6cb5a8a94941120e61a2948),(278,p 0x94a4294a)] ?_
  decide +kernel

theorem step106745 : Forces 14 118 13 [1,3,10,0,11,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106746 : Forces 14 118 13 [1,3,10,12,11,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step176779 : Forces 14 118 16 [1,3,10,0,11,8,12,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176780 : Forces 14 118 16 [1,3,10,15,11,8,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step182650 : Forces 14 118 17 [1,3,10,0,11,8,12,6,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182651 : Forces 14 118 17 [1,3,10,16,11,8,12,6,15,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step182652 : Forces 14 118 17 [1,3,10,0,11,8,12,6,15,9,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176781 : Forces 14 118 16 [1,3,10,0,11,8,12,6,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step182650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176782 : Forces 14 118 16 [1,3,10,0,11,8,12,6,0,9,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166651 : Forces 14 118 15 [1,3,10,0,11,8,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176781⟩, True.intro⟩, step176782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146224 : Forces 14 118 14 [1,3,10,0,11,8,12,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166651
  decide +kernel

theorem step106747 : Forces 14 118 13 [1,3,10,0,11,8,12,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step146224
  decide +kernel

theorem step176783 : Forces 14 118 16 [1,3,10,0,11,8,0,6,12,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step182653 : Forces 14 118 17 [1,3,10,15,11,8,0,6,12,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182654 : Forces 14 118 17 [1,3,10,15,11,8,16,6,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step182655 : Forces 14 118 17 [1,3,10,15,11,8,0,6,12,9,16,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step176784 : Forces 14 118 16 [1,3,10,15,11,8,0,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step182653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176785 : Forces 14 118 16 [1,3,10,0,11,8,15,6,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step182656 : Forces 14 118 17 [1,3,10,0,11,8,0,6,12,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step182657 : Forces 14 118 17 [1,3,10,16,11,8,0,6,12,9,15,5,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step182658 : Forces 14 118 17 [1,3,10,0,11,8,16,6,12,9,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176786 : Forces 14 118 16 [1,3,10,0,11,8,0,6,12,9,15,5,2] [] Required := by
  refine splitGap ?_ step182656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182657⟩, True.intro⟩, True.intro⟩, step182658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166652 : Forces 14 118 15 [1,3,10,0,11,8,0,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step176783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176784⟩, True.intro⟩, True.intro⟩, step176785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146225 : Forces 14 118 14 [1,3,10,0,11,8,0,6,12,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166652
  decide +kernel

theorem step106748 : Forces 14 118 13 [1,3,10,0,11,8,0,6,12,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step146225
  decide +kernel

theorem step106749 : Forces 14 118 13 [1,3,10,0,11,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61694 : Forces 14 118 12 [1,3,10,0,11,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106746⟩, True.intro⟩, True.intro⟩, step106747⟩, True.intro⟩, step106748⟩, True.intro⟩, step106749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106750 : Forces 14 118 13 [1,3,10,0,0,8,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step106751 : Forces 14 118 13 [1,3,10,12,0,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step176787 : Forces 14 118 16 [1,3,10,0,12,8,11,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176788 : Forces 14 118 16 [1,3,10,15,12,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step182659 : Forces 14 118 17 [1,3,10,0,12,8,11,6,15,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182660 : Forces 14 118 17 [1,3,10,16,12,8,11,6,15,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step182661 : Forces 14 118 17 [1,3,10,0,12,8,11,6,15,9,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176789 : Forces 14 118 16 [1,3,10,0,12,8,11,6,15,9,0,5,2] [] Required := by
  refine splitGap ?_ step182659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176790 : Forces 14 118 16 [1,3,10,0,12,8,11,6,0,9,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166653 : Forces 14 118 15 [1,3,10,0,12,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step176787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176789⟩, True.intro⟩, step176790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146226 : Forces 14 118 14 [1,3,10,0,12,8,11,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166653
  decide +kernel

theorem step106752 : Forces 14 118 13 [1,3,10,0,12,8,11,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step146226
  decide +kernel

theorem step106753 : Forces 14 118 13 [1,3,10,0,0,8,11,6,12,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step106754 : Forces 14 118 13 [1,3,10,0,0,8,11,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61695 : Forces 14 118 12 [1,3,10,0,0,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106751⟩, step106752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106753⟩, True.intro⟩, step106754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106755 : Forces 14 118 13 [1,3,10,0,0,8,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step106756 : Forces 14 118 13 [1,3,10,12,0,8,0,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step106757 : Forces 14 118 13 [1,3,10,0,12,8,0,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106758 : Forces 14 118 13 [1,3,10,0,0,8,12,6,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step106759 : Forces 14 118 13 [1,3,10,0,0,8,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61696 : Forces 14 118 12 [1,3,10,0,0,8,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106756⟩, step106757⟩, True.intro⟩, step106758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61697 : Forces 14 118 12 [1,3,10,0,0,8,0,6,0,9,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32646 : Forces 14 118 11 [1,3,10,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61693⟩, step61694⟩, True.intro⟩, step61695⟩, True.intro⟩, step61696⟩, True.intro⟩, step61697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61698 : Forces 14 118 12 [1,3,0,10,0,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106760 : Forces 14 118 13 [1,3,11,10,0,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step106761 : Forces 14 118 13 [1,3,11,10,12,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x366ad46cb4a0a94730839439c8),(550,p 0x366ad46cb4a0a92730839439c8),(31,p 0x1b356a36525054939841ca),(168,p 0x1b356a3252504c839839ca),(321,p 0x1b356a2a52504c839839ca),(107,p 0x1b356a2a525044839839ca),(31,p 0x29291e39cc),(351,p 0x39ce)] ?_
  decide +kernel

theorem step106762 : Forces 14 118 13 [1,3,11,10,0,8,12,6,0,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad454a4a04a4e3c62902946),(1,p 0xd96b51529281a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step106763 : Forces 14 118 13 [1,3,11,10,0,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step106764 : Forces 14 118 13 [1,3,11,10,0,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step61699 : Forces 14 118 12 [1,3,11,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106761⟩, True.intro⟩, step106762⟩, True.intro⟩, step106763⟩, True.intro⟩, step106764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106765 : Forces 14 118 13 [1,3,0,10,11,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106766 : Forces 14 118 13 [1,3,12,10,11,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x366ad46cb4a0a94730839439c8),(550,p 0x366ad46cb4a0a92730839439c8),(31,p 0x1b356a36525054939841ca),(168,p 0x1b356a3252504c839839ca),(321,p 0x1b356a2a52504c839839ca),(107,p 0x1b356a2a525044839839ca),(31,p 0x29291e39cc),(351,p 0x39ce)] ?_
  decide +kernel

theorem step146227 : Forces 14 118 14 [1,3,0,10,11,8,12,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146228 : Forces 14 118 14 [1,3,13,10,11,8,12,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step146229 : Forces 14 118 14 [1,3,0,10,11,8,12,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146230 : Forces 14 118 14 [1,3,0,10,11,8,12,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106767 : Forces 14 118 13 [1,3,0,10,11,8,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146229⟩, True.intro⟩, step146230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106768 : Forces 14 118 13 [1,3,0,10,11,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step106769 : Forces 14 118 13 [1,3,0,10,11,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61700 : Forces 14 118 12 [1,3,0,10,11,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106767⟩, True.intro⟩, step106768⟩, True.intro⟩, step106769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106770 : Forces 14 118 13 [1,3,0,10,0,8,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106771 : Forces 14 118 13 [1,3,12,10,0,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step146231 : Forces 14 118 14 [1,3,0,10,12,8,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146232 : Forces 14 118 14 [1,3,13,10,12,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146233 : Forces 14 118 14 [1,3,0,10,12,8,11,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146234 : Forces 14 118 14 [1,3,0,10,12,8,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106772 : Forces 14 118 13 [1,3,0,10,12,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146233⟩, True.intro⟩, step146234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146235 : Forces 14 118 14 [1,3,0,10,0,8,11,6,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146236 : Forces 14 118 14 [1,3,13,10,0,8,11,6,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step146237 : Forces 14 118 14 [1,3,0,10,13,8,11,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146238 : Forces 14 118 14 [1,3,0,10,0,8,11,6,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106773 : Forces 14 118 13 [1,3,0,10,0,8,11,6,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step146235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146236⟩, True.intro⟩, step146237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106774 : Forces 14 118 13 [1,3,0,10,0,8,11,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61701 : Forces 14 118 12 [1,3,0,10,0,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106771⟩, True.intro⟩, step106772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106773⟩, True.intro⟩, step106774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106775 : Forces 14 118 13 [1,3,0,10,0,8,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106776 : Forces 14 118 13 [1,3,12,10,0,8,0,6,11,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step106777 : Forces 14 118 13 [1,3,0,10,12,8,0,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106778 : Forces 14 118 13 [1,3,0,10,0,8,12,6,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step106779 : Forces 14 118 13 [1,3,0,10,0,8,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61702 : Forces 14 118 12 [1,3,0,10,0,8,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106776⟩, True.intro⟩, step106777⟩, True.intro⟩, step106778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106780 : Forces 14 118 13 [1,3,0,10,0,8,0,6,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106781 : Forces 14 118 13 [1,3,12,10,0,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step106782 : Forces 14 118 13 [1,3,0,10,12,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step106783 : Forces 14 118 13 [1,3,0,10,0,8,12,6,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106784 : Forces 14 118 13 [1,3,0,10,0,8,0,6,12,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61703 : Forces 14 118 12 [1,3,0,10,0,8,0,6,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step106780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106781⟩, True.intro⟩, step106782⟩, True.intro⟩, step106783⟩, True.intro⟩, step106784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32647 : Forces 14 118 11 [1,3,0,10,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61699⟩, True.intro⟩, step61700⟩, True.intro⟩, step61701⟩, True.intro⟩, step61702⟩, True.intro⟩, step61703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61704 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step106785 : Forces 14 118 13 [1,3,11,0,10,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step106786 : Forces 14 118 13 [1,3,11,12,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step106787 : Forces 14 118 13 [1,3,11,0,10,8,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106788 : Forces 14 118 13 [1,3,11,0,10,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step146239 : Forces 14 118 14 [1,3,11,0,10,8,0,6,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step146240 : Forces 14 118 14 [1,3,11,13,10,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 0 4 9 13 28 ?_
  decide +kernel

theorem step146241 : Forces 14 118 14 [1,3,11,0,10,8,13,6,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step146242 : Forces 14 118 14 [1,3,11,0,10,8,0,6,13,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106789 : Forces 14 118 13 [1,3,11,0,10,8,0,6,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step146239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146240⟩, True.intro⟩, True.intro⟩, step146241⟩, True.intro⟩, step146242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61705 : Forces 14 118 12 [1,3,11,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106786⟩, True.intro⟩, True.intro⟩, step106787⟩, True.intro⟩, step106788⟩, True.intro⟩, step106789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106790 : Forces 14 118 13 [1,3,0,11,10,8,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106791 : Forces 14 118 13 [1,3,12,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step106792 : Forces 14 118 13 [1,3,0,11,10,8,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106793 : Forces 14 118 13 [1,3,0,11,10,8,0,6,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step106794 : Forces 14 118 13 [1,3,0,11,10,8,0,6,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step61706 : Forces 14 118 12 [1,3,0,11,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106792⟩, True.intro⟩, step106793⟩, True.intro⟩, step106794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106795 : Forces 14 118 13 [1,3,0,0,10,8,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step146243 : Forces 14 118 14 [1,3,12,0,10,8,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146244 : Forces 14 118 14 [1,3,12,13,10,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step146245 : Forces 14 118 14 [1,3,12,0,10,8,11,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146246 : Forces 14 118 14 [1,3,12,0,10,8,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step106796 : Forces 14 118 13 [1,3,12,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146245⟩, True.intro⟩, step146246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146247 : Forces 14 118 14 [1,3,0,12,10,8,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146248 : Forces 14 118 14 [1,3,13,12,10,8,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146249 : Forces 14 118 14 [1,3,0,12,10,8,11,6,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146250 : Forces 14 118 14 [1,3,0,12,10,8,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step106797 : Forces 14 118 13 [1,3,0,12,10,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146249⟩, True.intro⟩, step146250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106798 : Forces 14 118 13 [1,3,0,0,10,8,11,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106799 : Forces 14 118 13 [1,3,0,0,10,8,11,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61707 : Forces 14 118 12 [1,3,0,0,10,8,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106796⟩, step106797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106798⟩, True.intro⟩, step106799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106800 : Forces 14 118 13 [1,3,0,0,10,8,0,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step146251 : Forces 14 118 14 [1,3,12,0,10,8,0,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step146252 : Forces 14 118 14 [1,3,12,13,10,8,0,6,11,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730939439c8)] ?_
  decide +kernel

theorem step166654 : Forces 14 118 15 [1,3,12,0,10,8,13,6,11,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step166655 : Forces 14 118 15 [1,3,12,14,10,8,13,6,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step166656 : Forces 14 118 15 [1,3,12,0,10,8,13,6,11,9,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step146253 : Forces 14 118 14 [1,3,12,0,10,8,13,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step166654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146254 : Forces 14 118 14 [1,3,12,0,10,8,0,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106801 : Forces 14 118 13 [1,3,12,0,10,8,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step146251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146252⟩, True.intro⟩, True.intro⟩, step146253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106802 : Forces 14 118 13 [1,3,0,12,10,8,0,6,11,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106803 : Forces 14 118 13 [1,3,0,0,10,8,12,6,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step106804 : Forces 14 118 13 [1,3,0,0,10,8,0,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61708 : Forces 14 118 12 [1,3,0,0,10,8,0,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106801⟩, step106802⟩, True.intro⟩, True.intro⟩, step106803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61709 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32648 : Forces 14 118 11 [1,3,0,0,10,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61705⟩, step61706⟩, True.intro⟩, True.intro⟩, step61707⟩, True.intro⟩, step61708⟩, True.intro⟩, step61709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61710 : Forces 14 118 12 [1,3,0,0,0,8,10,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step106805 : Forces 14 118 13 [1,3,11,0,0,8,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step146255 : Forces 14 118 14 [1,3,11,12,0,8,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step146256 : Forces 14 118 14 [1,3,11,12,13,8,10,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step146257 : Forces 14 118 14 [1,3,11,12,0,8,10,6,13,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad43c62902946),(1,p 0x1b2d6a1a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step146258 : Forces 14 118 14 [1,3,11,12,0,8,10,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106806 : Forces 14 118 13 [1,3,11,12,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146257⟩, True.intro⟩, step146258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146259 : Forces 14 118 14 [1,3,11,0,12,8,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146260 : Forces 14 118 14 [1,3,11,13,12,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step146261 : Forces 14 118 14 [1,3,11,0,12,8,10,6,13,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step146262 : Forces 14 118 14 [1,3,11,0,12,8,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106807 : Forces 14 118 13 [1,3,11,0,12,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146261⟩, True.intro⟩, step146262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106808 : Forces 14 118 13 [1,3,11,0,0,8,10,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step106809 : Forces 14 118 13 [1,3,11,0,0,8,10,6,0,9,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a525025271e68841842082102),(1428,p 0x1325281a2108)] ?_
  decide +kernel

theorem step61711 : Forces 14 118 12 [1,3,11,0,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106806⟩, step106807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106808⟩, True.intro⟩, step106809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106810 : Forces 14 118 13 [1,3,0,11,0,8,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106811 : Forces 14 118 13 [1,3,12,11,0,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146263 : Forces 14 118 14 [1,3,0,11,12,8,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146264 : Forces 14 118 14 [1,3,13,11,12,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146265 : Forces 14 118 14 [1,3,0,11,12,8,10,6,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146266 : Forces 14 118 14 [1,3,0,11,12,8,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106812 : Forces 14 118 13 [1,3,0,11,12,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146265⟩, True.intro⟩, step146266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106813 : Forces 14 118 13 [1,3,0,11,0,8,10,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146267 : Forces 14 118 14 [1,3,0,11,0,8,10,6,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step146268 : Forces 14 118 14 [1,3,13,11,0,8,10,6,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146269 : Forces 14 118 14 [1,3,0,11,13,8,10,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step146270 : Forces 14 118 14 [1,3,0,11,0,8,10,6,13,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106814 : Forces 14 118 13 [1,3,0,11,0,8,10,6,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step146267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146268⟩, True.intro⟩, step146269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61712 : Forces 14 118 12 [1,3,0,11,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106811⟩, True.intro⟩, step106812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106813⟩, True.intro⟩, step106814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106815 : Forces 14 118 13 [1,3,0,0,11,8,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step106816 : Forces 14 118 13 [1,3,12,0,11,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146271 : Forces 14 118 14 [1,3,0,12,11,8,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146272 : Forces 14 118 14 [1,3,13,12,11,8,10,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146273 : Forces 14 118 14 [1,3,0,12,11,8,10,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146274 : Forces 14 118 14 [1,3,0,12,11,8,10,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106817 : Forces 14 118 13 [1,3,0,12,11,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step146271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146273⟩, True.intro⟩, step146274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106818 : Forces 14 118 13 [1,3,0,0,11,8,10,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step106819 : Forces 14 118 13 [1,3,0,0,11,8,10,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61713 : Forces 14 118 12 [1,3,0,0,11,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step106815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106816⟩, step106817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106818⟩, True.intro⟩, step106819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106820 : Forces 14 118 13 [1,3,0,0,0,8,10,6,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step106821 : Forces 14 118 13 [1,3,12,0,0,8,10,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146275 : Forces 14 118 14 [1,3,0,12,0,8,10,6,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146276 : Forces 14 118 14 [1,3,13,12,0,8,10,6,11,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146277 : Forces 14 118 14 [1,3,0,12,13,8,10,6,11,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146278 : Forces 14 118 14 [1,3,0,12,0,8,10,6,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step106822 : Forces 14 118 13 [1,3,0,12,0,8,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step146275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146276⟩, True.intro⟩, step146277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106823 : Forces 14 118 13 [1,3,0,0,12,8,10,6,11,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step106824 : Forces 14 118 13 [1,3,0,0,0,8,10,6,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61714 : Forces 14 118 12 [1,3,0,0,0,8,10,6,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step106820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106821⟩, step106822⟩, step106823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61715 : Forces 14 118 12 [1,3,0,0,0,8,10,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32649 : Forces 14 118 11 [1,3,0,0,0,8,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step61710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61711⟩, step61712⟩, step61713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61714⟩, True.intro⟩, step61715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61716 : Forces 14 118 12 [1,3,0,0,0,8,0,6,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step106825 : Forces 14 118 13 [1,3,11,0,0,8,0,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step146279 : Forces 14 118 14 [1,3,11,12,0,8,0,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step146280 : Forces 14 118 14 [1,3,11,12,13,8,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step146281 : Forces 14 118 14 [1,3,11,12,0,8,13,6,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step146282 : Forces 14 118 14 [1,3,11,12,0,8,0,6,10,9,13,5,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step106826 : Forces 14 118 13 [1,3,11,12,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146280⟩, True.intro⟩, step146281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146283 : Forces 14 118 14 [1,3,11,0,12,8,0,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step146284 : Forces 14 118 14 [1,3,11,13,12,8,0,6,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step146285 : Forces 14 118 14 [1,3,11,0,12,8,13,6,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step146286 : Forces 14 118 14 [1,3,11,0,12,8,0,6,10,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106827 : Forces 14 118 13 [1,3,11,0,12,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146284⟩, True.intro⟩, True.intro⟩, step146285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106828 : Forces 14 118 13 [1,3,11,0,0,8,12,6,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step106829 : Forces 14 118 13 [1,3,11,0,0,8,0,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61717 : Forces 14 118 12 [1,3,11,0,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step106825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step106826⟩, step106827⟩, True.intro⟩, step106828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106830 : Forces 14 118 13 [1,3,0,11,0,8,0,6,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106831 : Forces 14 118 13 [1,3,12,11,0,8,0,6,10,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106832 : Forces 14 118 13 [1,3,0,11,12,8,0,6,10,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step146287 : Forces 14 118 14 [1,3,0,11,0,8,12,6,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146288 : Forces 14 118 14 [1,3,13,11,0,8,12,6,10,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146289 : Forces 14 118 14 [1,3,0,11,13,8,12,6,10,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146290 : Forces 14 118 14 [1,3,0,11,0,8,12,6,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106833 : Forces 14 118 13 [1,3,0,11,0,8,12,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step146287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146288⟩, True.intro⟩, step146289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106834 : Forces 14 118 13 [1,3,0,11,0,8,0,6,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61718 : Forces 14 118 12 [1,3,0,11,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step106830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106831⟩, True.intro⟩, step106832⟩, True.intro⟩, step106833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61719 : Forces 14 118 12 [1,3,0,0,11,8,0,6,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61720 : Forces 14 118 12 [1,3,0,0,0,8,11,6,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step61721 : Forces 14 118 12 [1,3,0,0,0,8,0,6,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32650 : Forces 14 118 11 [1,3,0,0,0,8,0,6,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step61716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61717⟩, step61718⟩, step61719⟩, True.intro⟩, step61720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61722 : Forces 14 118 12 [1,3,0,0,0,8,0,6,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step61723 : Forces 14 118 12 [1,3,11,0,0,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step106835 : Forces 14 118 13 [1,3,0,11,0,8,0,6,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106836 : Forces 14 118 13 [1,3,12,11,0,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146291 : Forces 14 118 14 [1,3,0,11,12,8,0,6,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146292 : Forces 14 118 14 [1,3,13,11,12,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146293 : Forces 14 118 14 [1,3,0,11,12,8,13,6,0,9,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step146294 : Forces 14 118 14 [1,3,0,11,12,8,0,6,13,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step106837 : Forces 14 118 13 [1,3,0,11,12,8,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step146291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146293⟩, True.intro⟩, step146294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106838 : Forces 14 118 13 [1,3,0,11,0,8,12,6,0,9,10,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step106839 : Forces 14 118 13 [1,3,0,11,0,8,0,6,12,9,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61724 : Forces 14 118 12 [1,3,0,11,0,8,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step106835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106836⟩, True.intro⟩, step106837⟩, True.intro⟩, step106838⟩, True.intro⟩, step106839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61725 : Forces 14 118 12 [1,3,0,0,11,8,0,6,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step61726 : Forces 14 118 12 [1,3,0,0,0,8,11,6,0,9,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61727 : Forces 14 118 12 [1,3,0,0,0,8,0,6,11,9,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step32651 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step61722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61723⟩, step61724⟩, step61725⟩, True.intro⟩, step61726⟩, True.intro⟩, step61727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17502 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32646⟩, step32647⟩, step32648⟩, True.intro⟩, step32649⟩, True.intro⟩, step32650⟩, True.intro⟩, step32651⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
