import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5741 : Forces 14 118 9 [1,2,0,0,0,0,0,6,0,0,7,5,4] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step5742 : Forces 14 118 9 [1,2,8,0,0,0,0,6,0,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step23164 : Forces 14 118 11 [1,2,0,8,0,0,0,6,0,0,7,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step23165 : Forces 14 118 11 [1,2,10,8,0,0,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step43686 : Forces 14 118 12 [1,2,0,8,10,0,0,6,0,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step43687 : Forces 14 118 12 [1,2,11,8,10,0,0,6,0,0,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db2d282a99062873103186),(2,p 0x36a9494134473143188),(2,p 0x154c94a089e318a)] ?_
  decide +kernel

theorem step130831 : Forces 14 118 14 [1,2,0,8,10,11,0,6,0,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130832 : Forces 14 118 14 [1,2,13,8,10,11,0,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159649 : Forces 14 118 15 [1,2,0,8,10,11,13,6,0,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step159650 : Forces 14 118 15 [1,2,14,8,10,11,13,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173269 : Forces 14 118 16 [1,2,0,8,10,11,13,6,14,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173270 : Forces 14 118 16 [1,2,15,8,10,11,13,6,14,0,7,5,4] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step173271 : Forces 14 118 16 [1,2,0,8,10,11,13,6,14,15,7,5,4] [] Required := by
  refine collision 3 6 8 10 29 ?_
  decide +kernel

theorem step159651 : Forces 14 118 15 [1,2,0,8,10,11,13,6,14,0,7,5,4] [] Required := by
  refine splitGap ?_ step173269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159652 : Forces 14 118 15 [1,2,0,8,10,11,13,6,0,14,7,5,4] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step130833 : Forces 14 118 14 [1,2,0,8,10,11,13,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step159649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159651⟩, step159652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130834 : Forces 14 118 14 [1,2,0,8,10,11,0,6,13,0,7,5,4] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step130835 : Forces 14 118 14 [1,2,0,8,10,11,0,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step82733 : Forces 14 118 13 [1,2,0,8,10,11,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step130831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130833⟩, True.intro⟩, step130834⟩, step130835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43688 : Forces 14 118 12 [1,2,0,8,10,11,0,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82733
  decide +kernel

theorem step130836 : Forces 14 118 14 [1,2,0,8,10,0,11,6,0,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130837 : Forces 14 118 14 [1,2,13,8,10,0,11,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159653 : Forces 14 118 15 [1,2,0,8,10,13,11,6,0,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step159654 : Forces 14 118 15 [1,2,14,8,10,13,11,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159655 : Forces 14 118 15 [1,2,0,8,10,13,11,6,14,0,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step159656 : Forces 14 118 15 [1,2,0,8,10,13,11,6,0,14,7,5,4] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step130838 : Forces 14 118 14 [1,2,0,8,10,13,11,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step159653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159655⟩, step159656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159657 : Forces 14 118 15 [1,2,0,8,10,0,11,6,13,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159658 : Forces 14 118 15 [1,2,14,8,10,0,11,6,13,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173272 : Forces 14 118 16 [1,2,0,8,10,14,11,6,13,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173273 : Forces 14 118 16 [1,2,15,8,10,14,11,6,13,0,7,5,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step173274 : Forces 14 118 16 [1,2,0,8,10,14,11,6,13,15,7,5,4] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159659 : Forces 14 118 15 [1,2,0,8,10,14,11,6,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step173272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159660 : Forces 14 118 15 [1,2,0,8,10,0,11,6,13,14,7,5,4] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step130839 : Forces 14 118 14 [1,2,0,8,10,0,11,6,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step159657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159658⟩, True.intro⟩, True.intro⟩, step159659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130840 : Forces 14 118 14 [1,2,0,8,10,0,11,6,0,13,7,5,4] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step82734 : Forces 14 118 13 [1,2,0,8,10,0,11,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step130836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130837⟩, True.intro⟩, True.intro⟩, step130838⟩, True.intro⟩, True.intro⟩, step130839⟩, step130840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43689 : Forces 14 118 12 [1,2,0,8,10,0,11,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82734
  decide +kernel

theorem step43690 : Forces 14 118 12 [1,2,0,8,10,0,0,6,11,0,7,5,4] [] Required := by
  refine priced 10003 [(463,p 0x1b35491aa4154c9314418834618830c2),(278,p 0x1b354918a4154c831439882c518828c2),(648,p 0x294a22318c1c318818c2),(370,p 0x1e318c)] ?_
  decide +kernel

theorem step43691 : Forces 14 118 12 [1,2,0,8,10,0,0,6,0,11,7,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step23166 : Forces 14 118 11 [1,2,0,8,10,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step43686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43687⟩, True.intro⟩, True.intro⟩, step43688⟩, step43689⟩, True.intro⟩, step43690⟩, step43691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43692 : Forces 14 118 12 [1,2,0,8,0,10,0,6,0,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step43693 : Forces 14 118 12 [1,2,11,8,0,10,0,6,0,0,7,5,4] [] Required := by
  refine priced 40 [(1,p 0x1b6cd4a0992731118a40c51862883142),(4,p 0x36a9294111ce61a2948),(4,p 0xaa64a50447398314a),(4,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step130841 : Forces 14 118 14 [1,2,0,8,11,10,0,6,0,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130842 : Forces 14 118 14 [1,2,13,8,11,10,0,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130843 : Forces 14 118 14 [1,2,0,8,11,10,13,6,0,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step130844 : Forces 14 118 14 [1,2,0,8,11,10,0,6,13,0,7,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step130845 : Forces 14 118 14 [1,2,0,8,11,10,0,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step82735 : Forces 14 118 13 [1,2,0,8,11,10,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step130841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130843⟩, True.intro⟩, step130844⟩, step130845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43694 : Forces 14 118 12 [1,2,0,8,11,10,0,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82735
  decide +kernel

theorem step43695 : Forces 14 118 12 [1,2,0,8,0,10,11,6,0,0,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0xdaa525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step130846 : Forces 14 118 14 [1,2,0,8,0,10,0,6,11,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130847 : Forces 14 118 14 [1,2,13,8,0,10,0,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159661 : Forces 14 118 15 [1,2,0,8,13,10,0,6,11,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159662 : Forces 14 118 15 [1,2,14,8,13,10,0,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159663 : Forces 14 118 15 [1,2,0,8,13,10,14,6,11,0,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step159664 : Forces 14 118 15 [1,2,0,8,13,10,0,6,11,14,7,5,4] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step130848 : Forces 14 118 14 [1,2,0,8,13,10,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step159661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159663⟩, True.intro⟩, True.intro⟩, step159664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159665 : Forces 14 118 15 [1,2,0,8,0,10,13,6,11,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159666 : Forces 14 118 15 [1,2,14,8,0,10,13,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173275 : Forces 14 118 16 [1,2,0,8,14,10,13,6,11,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173276 : Forces 14 118 16 [1,2,15,8,14,10,13,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step173277 : Forces 14 118 16 [1,2,0,8,14,10,13,6,11,15,7,5,4] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159667 : Forces 14 118 15 [1,2,0,8,14,10,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step173275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159668 : Forces 14 118 15 [1,2,0,8,0,10,13,6,11,14,7,5,4] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step130849 : Forces 14 118 14 [1,2,0,8,0,10,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step159665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159666⟩, True.intro⟩, step159667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130850 : Forces 14 118 14 [1,2,0,8,0,10,0,6,11,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82736 : Forces 14 118 13 [1,2,0,8,0,10,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step130846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130847⟩, True.intro⟩, step130848⟩, True.intro⟩, step130849⟩, True.intro⟩, True.intro⟩, step130850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43696 : Forces 14 118 12 [1,2,0,8,0,10,0,6,11,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82736
  decide +kernel

theorem step43697 : Forces 14 118 12 [1,2,0,8,0,10,0,6,0,11,7,5,4] [] Required := by
  refine priced 10002 [(213,p 0xd9a941524e62239482c518828c2),(213,p 0xb94941320e61e314824418820c2),(851,p 0xa94941320e61e314824418820c2),(212,p 0xa94941120e61a314824418818c2),(213,p 0xa9494111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23167 : Forces 14 118 11 [1,2,0,8,0,10,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step43692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43693⟩, True.intro⟩, step43694⟩, True.intro⟩, step43695⟩, True.intro⟩, step43696⟩, step43697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23168 : Forces 14 118 11 [1,2,0,8,0,0,10,6,0,0,7,5,4] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step23169 : Forces 14 118 11 [1,2,0,8,0,0,0,6,10,0,7,5,4] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step23170 : Forces 14 118 11 [1,2,0,8,0,0,0,6,0,10,7,5,4] [] Required := by
  refine priced 10003 [(179,p 0x1b35282aaa2414834618830c2),(357,p 0x1b2d282a9a239482c518828c2),(178,p 0x1529282689e31482c518820c2),(536,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step12459 : Forces 14 118 10 [1,2,0,8,0,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step23164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23165⟩, True.intro⟩, step23166⟩, step23167⟩, step23168⟩, True.intro⟩, step23169⟩, step23170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5743 : Forces 14 118 9 [1,2,0,8,0,0,0,6,0,0,7,5,4] [] Required := by
  refine advance 11 13 ?_ step12459
  decide +kernel

theorem step23171 : Forces 14 118 11 [1,2,0,0,8,0,0,6,0,0,7,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23172 : Forces 14 118 11 [1,2,10,0,8,0,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step43698 : Forces 14 118 12 [1,2,0,10,8,0,0,6,0,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step43699 : Forces 14 118 12 [1,2,11,10,8,0,0,6,0,0,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db2d282a99062873103186),(2,p 0x36a9494134473143188),(2,p 0x154c94a089e318a)] ?_
  decide +kernel

theorem step43700 : Forces 14 118 12 [1,2,0,10,8,11,0,6,0,0,7,5,4] [] Required := by
  refine priced 9999 [(370,p 0x1b6cd4a0b92730939441c834618830c2),(371,p 0x1b64b4a0990730839439c82c518828c2),(740,p 0x5d325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130851 : Forces 14 118 14 [1,2,0,10,8,0,11,6,0,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130852 : Forces 14 118 14 [1,2,13,10,8,0,11,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130853 : Forces 14 118 14 [1,2,0,10,8,13,11,6,0,0,7,5,4] [] Required := by
  refine priced 5002 [(278,p 0x36d98940a49c4a4c2c518828c2),(833,p 0xba64a501c318818c2)] ?_
  decide +kernel

theorem step159669 : Forces 14 118 15 [1,2,0,10,8,0,11,6,13,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159670 : Forces 14 118 15 [1,2,14,10,8,0,11,6,13,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173278 : Forces 14 118 16 [1,2,0,10,8,14,11,6,13,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173279 : Forces 14 118 16 [1,2,15,10,8,14,11,6,13,0,7,5,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step173280 : Forces 14 118 16 [1,2,0,10,8,14,11,6,13,15,7,5,4] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159671 : Forces 14 118 15 [1,2,0,10,8,14,11,6,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step173278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159672 : Forces 14 118 15 [1,2,0,10,8,0,11,6,13,14,7,5,4] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step130854 : Forces 14 118 14 [1,2,0,10,8,0,11,6,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step159669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159670⟩, True.intro⟩, True.intro⟩, step159671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130855 : Forces 14 118 14 [1,2,0,10,8,0,11,6,0,13,7,5,4] [] Required := by
  refine priced 10001 [(667,p 0x6cb4a0524e4c831439882c518828c2),(444,p 0x5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step82737 : Forces 14 118 13 [1,2,0,10,8,0,11,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step130851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130852⟩, True.intro⟩, True.intro⟩, step130853⟩, True.intro⟩, True.intro⟩, step130854⟩, step130855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43701 : Forces 14 118 12 [1,2,0,10,8,0,11,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82737
  decide +kernel

theorem step43702 : Forces 14 118 12 [1,2,0,10,8,0,0,6,11,0,7,5,4] [] Required := by
  refine priced 10003 [(463,p 0x1b35491aa4154c9314418834618830c2),(278,p 0x1b354918a4154c831439882c518828c2),(648,p 0x294a22318c1c318818c2),(370,p 0x1e318c)] ?_
  decide +kernel

theorem step43703 : Forces 14 118 12 [1,2,0,10,8,0,0,6,0,11,7,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step23173 : Forces 14 118 11 [1,2,0,10,8,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step43698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43699⟩, True.intro⟩, True.intro⟩, step43700⟩, step43701⟩, True.intro⟩, step43702⟩, step43703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23174 : Forces 14 118 11 [1,2,0,0,8,10,0,6,0,0,7,5,4] [] Required := by
  refine priced 10002 [(515,p 0x36d9a941524e612729134618830c2),(73,p 0x36a94941120e60e728d24418820c2),(74,p 0x36a92941120e60e728d24318818c2),(220,p 0x195494a088e730b1c318818c2),(809,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23175 : Forces 14 118 11 [1,2,0,0,8,0,10,6,0,0,7,5,4] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step23176 : Forces 14 118 11 [1,2,0,0,8,0,0,6,10,0,7,5,4] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step23177 : Forces 14 118 11 [1,2,0,0,8,0,0,6,0,10,7,5,4] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12460 : Forces 14 118 10 [1,2,0,0,8,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step23171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23172⟩, step23173⟩, True.intro⟩, step23174⟩, step23175⟩, True.intro⟩, step23176⟩, step23177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5744 : Forces 14 118 9 [1,2,0,0,8,0,0,6,0,0,7,5,4] [] Required := by
  refine advance 11 13 ?_ step12460
  decide +kernel

theorem step23178 : Forces 14 118 11 [1,2,0,0,0,8,0,6,0,0,7,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23179 : Forces 14 118 11 [1,2,10,0,0,8,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step43704 : Forces 14 118 12 [1,2,0,10,0,8,0,6,0,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step43705 : Forces 14 118 12 [1,2,11,10,0,8,0,6,0,0,7,5,4] [] Required := by
  refine priced 40 [(1,p 0x1b6cd4a0992731118a40c51862883142),(4,p 0x36a9294111ce61a2948),(4,p 0xaa64a50447398314a),(4,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step130856 : Forces 14 118 14 [1,2,0,10,11,8,0,6,0,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130857 : Forces 14 118 14 [1,2,13,10,11,8,0,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130858 : Forces 14 118 14 [1,2,0,10,11,8,13,6,0,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step130859 : Forces 14 118 14 [1,2,0,10,11,8,0,6,13,0,7,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step130860 : Forces 14 118 14 [1,2,0,10,11,8,0,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step82738 : Forces 14 118 13 [1,2,0,10,11,8,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step130856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130858⟩, True.intro⟩, step130859⟩, step130860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43706 : Forces 14 118 12 [1,2,0,10,11,8,0,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82738
  decide +kernel

theorem step43707 : Forces 14 118 12 [1,2,0,10,0,8,11,6,0,0,7,5,4] [] Required := by
  refine priced 10002 [(1667,p 0xdaa525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step130861 : Forces 14 118 14 [1,2,0,10,0,8,0,6,11,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130862 : Forces 14 118 14 [1,2,13,10,0,8,0,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159673 : Forces 14 118 15 [1,2,0,10,13,8,0,6,11,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159674 : Forces 14 118 15 [1,2,14,10,13,8,0,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159675 : Forces 14 118 15 [1,2,0,10,13,8,14,6,11,0,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step159676 : Forces 14 118 15 [1,2,0,10,13,8,0,6,11,14,7,5,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step130863 : Forces 14 118 14 [1,2,0,10,13,8,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step159673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159675⟩, True.intro⟩, True.intro⟩, step159676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159677 : Forces 14 118 15 [1,2,0,10,0,8,13,6,11,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159678 : Forces 14 118 15 [1,2,14,10,0,8,13,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173281 : Forces 14 118 16 [1,2,0,10,14,8,13,6,11,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173282 : Forces 14 118 16 [1,2,15,10,14,8,13,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step173283 : Forces 14 118 16 [1,2,0,10,14,8,13,6,11,15,7,5,4] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step159679 : Forces 14 118 15 [1,2,0,10,14,8,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step173281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159680 : Forces 14 118 15 [1,2,0,10,0,8,13,6,11,14,7,5,4] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step130864 : Forces 14 118 14 [1,2,0,10,0,8,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step159677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159678⟩, True.intro⟩, step159679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130865 : Forces 14 118 14 [1,2,0,10,0,8,0,6,11,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82739 : Forces 14 118 13 [1,2,0,10,0,8,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step130861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130862⟩, True.intro⟩, step130863⟩, True.intro⟩, step130864⟩, True.intro⟩, True.intro⟩, step130865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43708 : Forces 14 118 12 [1,2,0,10,0,8,0,6,11,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82739
  decide +kernel

theorem step43709 : Forces 14 118 12 [1,2,0,10,0,8,0,6,0,11,7,5,4] [] Required := by
  refine priced 10002 [(213,p 0xd9a941524e62239482c518828c2),(213,p 0xb94941320e61e314824418820c2),(851,p 0xa94941320e61e314824418820c2),(212,p 0xa94941120e61a314824418818c2),(213,p 0xa9494111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23180 : Forces 14 118 11 [1,2,0,10,0,8,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step43704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43705⟩, True.intro⟩, step43706⟩, True.intro⟩, step43707⟩, True.intro⟩, step43708⟩, step43709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23181 : Forces 14 118 11 [1,2,0,0,10,8,0,6,0,0,7,5,4] [] Required := by
  refine priced 10006 [(556,p 0x36d9a941524e612729134618830c2),(555,p 0x194c94a088e730b1c318818c2),(556,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23182 : Forces 14 118 11 [1,2,0,0,0,8,10,6,0,0,7,5,4] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step23183 : Forces 14 118 11 [1,2,0,0,0,8,0,6,10,0,7,5,4] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step23184 : Forces 14 118 11 [1,2,0,0,0,8,0,6,0,10,7,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12461 : Forces 14 118 10 [1,2,0,0,0,8,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step23178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23179⟩, step23180⟩, step23181⟩, True.intro⟩, step23182⟩, True.intro⟩, step23183⟩, step23184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5745 : Forces 14 118 9 [1,2,0,0,0,8,0,6,0,0,7,5,4] [] Required := by
  refine advance 11 13 ?_ step12461
  decide +kernel

theorem step5746 : Forces 14 118 9 [1,2,0,0,0,0,8,6,0,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940f2cb1c318818c2),(3334,p 0x5494a46962108)] ?_
  decide +kernel

theorem step5747 : Forces 14 118 9 [1,2,0,0,0,0,0,6,8,0,7,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd52462904d344d2c518828c2),(834,p 0x529444d2c91c318818c2),(1666,p 0x1e6962108)] ?_
  decide +kernel

theorem step5748 : Forces 14 118 9 [1,2,0,0,0,0,0,6,0,8,7,5,4] [] Required := by
  refine priced 10002 [(517,p 0x365a5055344f34518828c2),(62,p 0x2e52504d144f2c518828c2),(27,p 0x2e52504d13cd2c518828c2),(418,p 0x2e52504d13cd24418820c2),(27,p 0x2e4a504cf3cd24418820c2),(10,p 0x264a5044f34d1c318818c2),(99,p 0x264a5044f34b1c318818c2),(275,p 0x264a5044f3491c318818c2),(10,p 0x264a5044d3491c318818c2),(79,p 0x1325282269a48e18c4),(10,p 0x25292269648e18c4),(179,p 0x25291e6962108)] ?_
  decide +kernel

theorem step2430 : Forces 14 118 8 [1,2,0,0,0,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step5741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5742⟩, step5743⟩, step5744⟩, step5745⟩, step5746⟩, True.intro⟩, step5747⟩, step5748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2431 : Forces 14 118 8 [1,2,0,0,0,0,0,0,6,0,0,5,4] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

theorem step2432 : Forces 14 118 8 [1,2,7,0,0,0,0,0,6,0,0,5,4] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

end Pure14L118
