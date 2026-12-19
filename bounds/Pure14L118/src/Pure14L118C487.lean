import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32610 : Forces 14 118 11 [1,3,9,0,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step32611 : Forces 14 118 11 [1,3,9,10,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step61572 : Forces 14 118 12 [1,3,9,0,10,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step61573 : Forces 14 118 12 [1,3,9,11,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61574 : Forces 14 118 12 [1,3,9,0,10,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step61575 : Forces 14 118 12 [1,3,9,0,10,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step166629 : Forces 14 118 15 [1,3,9,0,10,8,0,6,0,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step166630 : Forces 14 118 15 [1,3,9,14,10,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step176750 : Forces 14 118 16 [1,3,9,0,10,8,14,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176751 : Forces 14 118 16 [1,3,9,15,10,8,14,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step176752 : Forces 14 118 16 [1,3,9,0,10,8,14,6,15,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step176753 : Forces 14 118 16 [1,3,9,0,10,8,14,6,0,11,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step166631 : Forces 14 118 15 [1,3,9,0,10,8,14,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step176750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176752⟩, True.intro⟩, step176753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176754 : Forces 14 118 16 [1,3,9,0,10,8,0,6,14,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176755 : Forces 14 118 16 [1,3,9,15,10,8,0,6,14,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step182635 : Forces 14 118 17 [1,3,9,0,10,8,15,6,14,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182636 : Forces 14 118 17 [1,3,9,16,10,8,15,6,14,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step182637 : Forces 14 118 17 [1,3,9,0,10,8,15,6,14,11,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step176756 : Forces 14 118 16 [1,3,9,0,10,8,15,6,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step182635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176757 : Forces 14 118 16 [1,3,9,0,10,8,0,6,14,11,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166632 : Forces 14 118 15 [1,3,9,0,10,8,0,6,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step176754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176755⟩, True.intro⟩, True.intro⟩, step176756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176758 : Forces 14 118 16 [1,3,9,0,10,8,0,6,0,11,14,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step176759 : Forces 14 118 16 [1,3,9,15,10,8,0,6,0,11,14,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step176760 : Forces 14 118 16 [1,3,9,0,10,8,15,6,0,11,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step176761 : Forces 14 118 16 [1,3,9,0,10,8,0,6,15,11,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step166633 : Forces 14 118 15 [1,3,9,0,10,8,0,6,0,11,14,5,2] [] Required := by
  refine splitGap ?_ step176758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176759⟩, True.intro⟩, True.intro⟩, step176760⟩, True.intro⟩, step176761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146064 : Forces 14 118 14 [1,3,9,0,10,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step166629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166630⟩, True.intro⟩, True.intro⟩, step166631⟩, True.intro⟩, step166632⟩, True.intro⟩, step166633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106518 : Forces 14 118 13 [1,3,9,0,10,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step146064
  decide +kernel

theorem step61576 : Forces 14 118 12 [1,3,9,0,10,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step106518
  decide +kernel

theorem step61577 : Forces 14 118 12 [1,3,9,0,10,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32612 : Forces 14 118 11 [1,3,9,0,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61573⟩, True.intro⟩, True.intro⟩, step61574⟩, True.intro⟩, step61575⟩, step61576⟩, step61577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32613 : Forces 14 118 11 [1,3,9,0,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x36baa525025271e58841842082102),(1,p 0x6d54c94a06922106),(1,p 0x5d525291a2108)] ?_
  decide +kernel

theorem step32614 : Forces 14 118 11 [1,3,9,0,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step61578 : Forces 14 118 12 [1,3,9,0,0,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step61579 : Forces 14 118 12 [1,3,9,11,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad454a4a0990730d18a40a51852882942),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step166634 : Forces 14 118 15 [1,3,9,0,11,8,0,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step166635 : Forces 14 118 15 [1,3,9,14,11,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step176762 : Forces 14 118 16 [1,3,9,0,11,8,14,6,0,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176763 : Forces 14 118 16 [1,3,9,15,11,8,14,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step182638 : Forces 14 118 17 [1,3,9,0,11,8,14,6,15,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182639 : Forces 14 118 17 [1,3,9,16,11,8,14,6,15,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step182640 : Forces 14 118 17 [1,3,9,0,11,8,14,6,15,10,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176764 : Forces 14 118 16 [1,3,9,0,11,8,14,6,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step182638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176765 : Forces 14 118 16 [1,3,9,0,11,8,14,6,0,10,15,5,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step166636 : Forces 14 118 15 [1,3,9,0,11,8,14,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step176762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176764⟩, True.intro⟩, step176765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176766 : Forces 14 118 16 [1,3,9,0,11,8,0,6,14,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176767 : Forces 14 118 16 [1,3,9,15,11,8,0,6,14,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step182641 : Forces 14 118 17 [1,3,9,0,11,8,15,6,14,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182642 : Forces 14 118 17 [1,3,9,16,11,8,15,6,14,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 35 ?_
  decide +kernel

theorem step182643 : Forces 14 118 17 [1,3,9,0,11,8,15,6,14,10,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step176768 : Forces 14 118 16 [1,3,9,0,11,8,15,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step182641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176769 : Forces 14 118 16 [1,3,9,0,11,8,0,6,14,10,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166637 : Forces 14 118 15 [1,3,9,0,11,8,0,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step176766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176767⟩, True.intro⟩, True.intro⟩, step176768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166638 : Forces 14 118 15 [1,3,9,0,11,8,0,6,0,10,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step146065 : Forces 14 118 14 [1,3,9,0,11,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step166634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166635⟩, True.intro⟩, True.intro⟩, step166636⟩, True.intro⟩, step166637⟩, True.intro⟩, step166638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106519 : Forces 14 118 13 [1,3,9,0,11,8,0,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step146065
  decide +kernel

theorem step61580 : Forces 14 118 12 [1,3,9,0,11,8,0,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step106519
  decide +kernel

theorem step61581 : Forces 14 118 12 [1,3,9,0,0,8,11,6,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step61582 : Forces 14 118 12 [1,3,9,0,0,8,0,6,11,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step61583 : Forces 14 118 12 [1,3,9,0,0,8,0,6,0,10,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32615 : Forces 14 118 11 [1,3,9,0,0,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61579⟩, step61580⟩, True.intro⟩, step61581⟩, True.intro⟩, step61582⟩, True.intro⟩, step61583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32616 : Forces 14 118 11 [1,3,9,0,0,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 20 [(2,p 0x36a92941120e61a58841842082102),(1,p 0xbaa4a504473986922106),(1,p 0xaa64a504473986922106),(3,p 0xaa64a501ce71a2108),(1,p 0x2a4a521ce71a2108),(2,p 0x2a4a521ce7162108)] ?_
  decide +kernel

theorem step17497 : Forces 14 118 10 [1,3,9,0,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32611⟩, step32612⟩, True.intro⟩, step32613⟩, True.intro⟩, step32614⟩, step32615⟩, step32616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32617 : Forces 14 118 11 [1,3,0,9,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step32618 : Forces 14 118 11 [1,3,10,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step61584 : Forces 14 118 12 [1,3,0,9,10,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step61585 : Forces 14 118 12 [1,3,11,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step61586 : Forces 14 118 12 [1,3,0,9,10,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step106520 : Forces 14 118 13 [1,3,0,9,10,8,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106521 : Forces 14 118 13 [1,3,12,9,10,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step106522 : Forces 14 118 13 [1,3,0,9,10,8,12,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106523 : Forces 14 118 13 [1,3,0,9,10,8,0,6,11,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step106524 : Forces 14 118 13 [1,3,0,9,10,8,0,6,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61587 : Forces 14 118 12 [1,3,0,9,10,8,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106522⟩, True.intro⟩, True.intro⟩, step106523⟩, step106524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106525 : Forces 14 118 13 [1,3,0,9,10,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106526 : Forces 14 118 13 [1,3,12,9,10,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106527 : Forces 14 118 13 [1,3,0,9,10,8,12,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step106528 : Forces 14 118 13 [1,3,0,9,10,8,0,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step106529 : Forces 14 118 13 [1,3,0,9,10,8,0,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61588 : Forces 14 118 12 [1,3,0,9,10,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106527⟩, True.intro⟩, step106528⟩, True.intro⟩, step106529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61589 : Forces 14 118 12 [1,3,0,9,10,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32619 : Forces 14 118 11 [1,3,0,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61586⟩, True.intro⟩, step61587⟩, step61588⟩, step61589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61590 : Forces 14 118 12 [1,3,0,9,0,8,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step61591 : Forces 14 118 12 [1,3,11,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step106530 : Forces 14 118 13 [1,3,0,9,11,8,10,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106531 : Forces 14 118 13 [1,3,12,9,11,8,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step106532 : Forces 14 118 13 [1,3,0,9,11,8,10,6,12,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146066 : Forces 14 118 14 [1,3,0,9,11,8,10,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146067 : Forces 14 118 14 [1,3,13,9,11,8,10,6,0,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146068 : Forces 14 118 14 [1,3,0,9,11,8,10,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146069 : Forces 14 118 14 [1,3,0,9,11,8,10,6,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106533 : Forces 14 118 13 [1,3,0,9,11,8,10,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146068⟩, True.intro⟩, step146069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106534 : Forces 14 118 13 [1,3,0,9,11,8,10,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61592 : Forces 14 118 12 [1,3,0,9,11,8,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106532⟩, step106533⟩, step106534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106535 : Forces 14 118 13 [1,3,0,9,0,8,10,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106536 : Forces 14 118 13 [1,3,12,9,0,8,10,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146070 : Forces 14 118 14 [1,3,0,9,12,8,10,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146071 : Forces 14 118 14 [1,3,13,9,12,8,10,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146072 : Forces 14 118 14 [1,3,0,9,12,8,10,6,11,13,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146073 : Forces 14 118 14 [1,3,0,9,12,8,10,6,11,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106537 : Forces 14 118 13 [1,3,0,9,12,8,10,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step146070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146072⟩, step146073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146074 : Forces 14 118 14 [1,3,0,9,0,8,10,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146075 : Forces 14 118 14 [1,3,13,9,0,8,10,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146076 : Forces 14 118 14 [1,3,0,9,13,8,10,6,11,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146077 : Forces 14 118 14 [1,3,0,9,0,8,10,6,11,12,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106538 : Forces 14 118 13 [1,3,0,9,0,8,10,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step146074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146075⟩, True.intro⟩, step146076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106539 : Forces 14 118 13 [1,3,0,9,0,8,10,6,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61593 : Forces 14 118 12 [1,3,0,9,0,8,10,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106536⟩, True.intro⟩, step106537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106538⟩, step106539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106540 : Forces 14 118 13 [1,3,0,9,0,8,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106541 : Forces 14 118 13 [1,3,12,9,0,8,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146078 : Forces 14 118 14 [1,3,0,9,12,8,10,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146079 : Forces 14 118 14 [1,3,13,9,12,8,10,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146080 : Forces 14 118 14 [1,3,0,9,12,8,10,6,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146081 : Forces 14 118 14 [1,3,0,9,12,8,10,6,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106542 : Forces 14 118 13 [1,3,0,9,12,8,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146080⟩, True.intro⟩, step146081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106543 : Forces 14 118 13 [1,3,0,9,0,8,10,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146082 : Forces 14 118 14 [1,3,0,9,0,8,10,6,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step146083 : Forces 14 118 14 [1,3,13,9,0,8,10,6,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146084 : Forces 14 118 14 [1,3,0,9,13,8,10,6,0,11,12,5,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step146085 : Forces 14 118 14 [1,3,0,9,0,8,10,6,13,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step106544 : Forces 14 118 13 [1,3,0,9,0,8,10,6,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step146082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146083⟩, True.intro⟩, step146084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61594 : Forces 14 118 12 [1,3,0,9,0,8,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106541⟩, True.intro⟩, step106542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106543⟩, True.intro⟩, step106544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61595 : Forces 14 118 12 [1,3,0,9,0,8,10,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32620 : Forces 14 118 11 [1,3,0,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61591⟩, True.intro⟩, step61592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61593⟩, step61594⟩, step61595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61596 : Forces 14 118 12 [1,3,0,9,0,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step61597 : Forces 14 118 12 [1,3,11,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step106545 : Forces 14 118 13 [1,3,0,9,11,8,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step106546 : Forces 14 118 13 [1,3,12,9,11,8,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106547 : Forces 14 118 13 [1,3,0,9,11,8,12,6,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step106548 : Forces 14 118 13 [1,3,0,9,11,8,0,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106549 : Forces 14 118 13 [1,3,0,9,11,8,0,6,10,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61598 : Forces 14 118 12 [1,3,0,9,11,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106547⟩, True.intro⟩, True.intro⟩, step106548⟩, step106549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106550 : Forces 14 118 13 [1,3,0,9,0,8,11,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step106551 : Forces 14 118 13 [1,3,12,9,0,8,11,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step146086 : Forces 14 118 14 [1,3,0,9,12,8,11,6,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146087 : Forces 14 118 14 [1,3,13,9,12,8,11,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146088 : Forces 14 118 14 [1,3,0,9,12,8,11,6,10,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step146089 : Forces 14 118 14 [1,3,0,9,12,8,11,6,10,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106552 : Forces 14 118 13 [1,3,0,9,12,8,11,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step146086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146088⟩, step146089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146090 : Forces 14 118 14 [1,3,0,9,0,8,11,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146091 : Forces 14 118 14 [1,3,13,9,0,8,11,6,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step146092 : Forces 14 118 14 [1,3,0,9,13,8,11,6,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146093 : Forces 14 118 14 [1,3,0,9,0,8,11,6,10,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step106553 : Forces 14 118 13 [1,3,0,9,0,8,11,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step146090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146091⟩, True.intro⟩, step146092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106554 : Forces 14 118 13 [1,3,0,9,0,8,11,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61599 : Forces 14 118 12 [1,3,0,9,0,8,11,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106551⟩, True.intro⟩, step106552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106553⟩, step106554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106555 : Forces 14 118 13 [1,3,0,9,0,8,0,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106556 : Forces 14 118 13 [1,3,12,9,0,8,0,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step106557 : Forces 14 118 13 [1,3,0,9,12,8,0,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146094 : Forces 14 118 14 [1,3,0,9,0,8,12,6,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146095 : Forces 14 118 14 [1,3,13,9,0,8,12,6,10,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146096 : Forces 14 118 14 [1,3,0,9,13,8,12,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146097 : Forces 14 118 14 [1,3,0,9,0,8,12,6,10,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106558 : Forces 14 118 13 [1,3,0,9,0,8,12,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step146094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146095⟩, True.intro⟩, step146096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106559 : Forces 14 118 13 [1,3,0,9,0,8,0,6,10,11,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61600 : Forces 14 118 12 [1,3,0,9,0,8,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step106555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106556⟩, True.intro⟩, step106557⟩, True.intro⟩, step106558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61601 : Forces 14 118 12 [1,3,0,9,0,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32621 : Forces 14 118 11 [1,3,0,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61597⟩, True.intro⟩, step61598⟩, True.intro⟩, step61599⟩, True.intro⟩, True.intro⟩, step61600⟩, step61601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61602 : Forces 14 118 12 [1,3,0,9,0,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step61603 : Forces 14 118 12 [1,3,11,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step106560 : Forces 14 118 13 [1,3,0,9,11,8,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106561 : Forces 14 118 13 [1,3,12,9,11,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step106562 : Forces 14 118 13 [1,3,0,9,11,8,12,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step106563 : Forces 14 118 13 [1,3,0,9,11,8,0,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step106564 : Forces 14 118 13 [1,3,0,9,11,8,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61604 : Forces 14 118 12 [1,3,0,9,11,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106562⟩, True.intro⟩, step106563⟩, True.intro⟩, step106564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106565 : Forces 14 118 13 [1,3,0,9,0,8,11,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step106566 : Forces 14 118 13 [1,3,12,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step146098 : Forces 14 118 14 [1,3,0,9,12,8,11,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146099 : Forces 14 118 14 [1,3,13,9,12,8,11,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146100 : Forces 14 118 14 [1,3,0,9,12,8,11,6,13,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step146101 : Forces 14 118 14 [1,3,0,9,12,8,11,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step106567 : Forces 14 118 13 [1,3,0,9,12,8,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step146098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146100⟩, True.intro⟩, step146101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146102 : Forces 14 118 14 [1,3,0,9,0,8,11,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146103 : Forces 14 118 14 [1,3,13,9,0,8,11,6,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step146104 : Forces 14 118 14 [1,3,0,9,13,8,11,6,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step146105 : Forces 14 118 14 [1,3,0,9,0,8,11,6,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106568 : Forces 14 118 13 [1,3,0,9,0,8,11,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step146102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146103⟩, True.intro⟩, step146104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106569 : Forces 14 118 13 [1,3,0,9,0,8,11,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61605 : Forces 14 118 12 [1,3,0,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step106565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106566⟩, True.intro⟩, step106567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106568⟩, True.intro⟩, step106569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106570 : Forces 14 118 13 [1,3,0,9,0,8,0,6,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step106571 : Forces 14 118 13 [1,3,12,9,0,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step106572 : Forces 14 118 13 [1,3,0,9,12,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146106 : Forces 14 118 14 [1,3,0,9,0,8,12,6,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146107 : Forces 14 118 14 [1,3,13,9,0,8,12,6,11,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146108 : Forces 14 118 14 [1,3,0,9,13,8,12,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146109 : Forces 14 118 14 [1,3,0,9,0,8,12,6,11,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106573 : Forces 14 118 13 [1,3,0,9,0,8,12,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step146106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146107⟩, True.intro⟩, step146108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106574 : Forces 14 118 13 [1,3,0,9,0,8,0,6,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61606 : Forces 14 118 12 [1,3,0,9,0,8,0,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step106570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106571⟩, True.intro⟩, step106572⟩, True.intro⟩, step106573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106575 : Forces 14 118 13 [1,3,0,9,0,8,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106576 : Forces 14 118 13 [1,3,12,9,0,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step106577 : Forces 14 118 13 [1,3,0,9,12,8,0,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step106578 : Forces 14 118 13 [1,3,0,9,0,8,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step106579 : Forces 14 118 13 [1,3,0,9,0,8,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61607 : Forces 14 118 12 [1,3,0,9,0,8,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step106575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106576⟩, True.intro⟩, step106577⟩, True.intro⟩, step106578⟩, True.intro⟩, step106579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32622 : Forces 14 118 11 [1,3,0,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61603⟩, True.intro⟩, step61604⟩, True.intro⟩, step61605⟩, True.intro⟩, step61606⟩, True.intro⟩, step61607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61608 : Forces 14 118 12 [1,3,0,9,0,8,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step61609 : Forces 14 118 12 [1,3,11,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step106580 : Forces 14 118 13 [1,3,0,9,11,8,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step106581 : Forces 14 118 13 [1,3,12,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step106582 : Forces 14 118 13 [1,3,0,9,11,8,12,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step146110 : Forces 14 118 14 [1,3,0,9,11,8,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146111 : Forces 14 118 14 [1,3,13,9,11,8,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146112 : Forces 14 118 14 [1,3,0,9,11,8,13,6,12,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step146113 : Forces 14 118 14 [1,3,0,9,11,8,0,6,12,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step106583 : Forces 14 118 13 [1,3,0,9,11,8,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step146110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146112⟩, True.intro⟩, True.intro⟩, step146113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146114 : Forces 14 118 14 [1,3,0,9,11,8,0,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146115 : Forces 14 118 14 [1,3,13,9,11,8,0,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146116 : Forces 14 118 14 [1,3,0,9,11,8,13,6,0,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step146117 : Forces 14 118 14 [1,3,0,9,11,8,0,6,13,12,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step106584 : Forces 14 118 13 [1,3,0,9,11,8,0,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step146114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146116⟩, True.intro⟩, step146117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61610 : Forces 14 118 12 [1,3,0,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step106580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106582⟩, True.intro⟩, step106583⟩, step106584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61611 : Forces 14 118 12 [1,3,0,9,0,8,11,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61612 : Forces 14 118 12 [1,3,0,9,0,8,0,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step106585 : Forces 14 118 13 [1,3,0,9,0,8,0,6,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step106586 : Forces 14 118 13 [1,3,12,9,0,8,0,6,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step106587 : Forces 14 118 13 [1,3,0,9,12,8,0,6,0,11,10,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step106588 : Forces 14 118 13 [1,3,0,9,0,8,12,6,0,11,10,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step106589 : Forces 14 118 13 [1,3,0,9,0,8,0,6,12,11,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61613 : Forces 14 118 12 [1,3,0,9,0,8,0,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step106585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106586⟩, True.intro⟩, step106587⟩, True.intro⟩, step106588⟩, True.intro⟩, step106589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32623 : Forces 14 118 11 [1,3,0,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step61608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61609⟩, True.intro⟩, step61610⟩, True.intro⟩, step61611⟩, True.intro⟩, step61612⟩, step61613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17498 : Forces 14 118 10 [1,3,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32618⟩, True.intro⟩, step32619⟩, True.intro⟩, step32620⟩, True.intro⟩, step32621⟩, step32622⟩, step32623⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
