import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6338 : Forces 15 137 11 [1,3,0,0,0,0,0,8,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step6339 : Forces 15 137 11 [1,3,10,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step14789 : Forces 15 137 12 [1,3,0,10,0,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step14790 : Forces 15 137 12 [1,3,11,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step26214 : Forces 15 137 13 [1,3,0,10,11,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step26215 : Forces 15 137 13 [1,3,12,10,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33694 : Forces 15 137 14 [1,3,0,10,11,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step33695 : Forces 15 137 14 [1,3,13,10,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33696 : Forces 15 137 14 [1,3,0,10,11,12,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33697 : Forces 15 137 14 [1,3,0,10,11,12,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step33698 : Forces 15 137 14 [1,3,0,10,11,12,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step26216 : Forces 15 137 13 [1,3,0,10,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33696⟩, True.intro⟩, step33697⟩, True.intro⟩, step33698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26217 : Forces 15 137 13 [1,3,0,10,11,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33699 : Forces 15 137 14 [1,3,0,10,11,0,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step33700 : Forces 15 137 14 [1,3,13,10,11,0,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step40036 : Forces 15 137 16 [1,3,0,10,11,13,0,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40037 : Forces 15 137 16 [1,3,15,10,11,13,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step42396 : Forces 15 137 18 [1,3,0,10,11,13,15,8,12,6,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42397 : Forces 15 137 18 [1,3,17,10,11,13,15,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42398 : Forces 15 137 18 [1,3,0,10,11,13,15,8,12,6,17,9,5,2] [] Required := by
  refine collision 7 10 10 12 26 ?_
  decide +kernel

theorem step41643 : Forces 15 137 17 [1,3,0,10,11,13,15,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40038 : Forces 15 137 16 [1,3,0,10,11,13,15,8,12,6,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41643
  decide +kernel

theorem step40039 : Forces 15 137 16 [1,3,0,10,11,13,0,8,12,6,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step37692 : Forces 15 137 15 [1,3,0,10,11,13,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33701 : Forces 15 137 14 [1,3,0,10,11,13,0,8,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37692
  decide +kernel

theorem step33702 : Forces 15 137 14 [1,3,0,10,11,0,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33703 : Forces 15 137 14 [1,3,0,10,11,0,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step26218 : Forces 15 137 13 [1,3,0,10,11,0,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33700⟩, True.intro⟩, True.intro⟩, step33701⟩, step33702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26219 : Forces 15 137 13 [1,3,0,10,11,0,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step14791 : Forces 15 137 12 [1,3,0,10,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26215⟩, True.intro⟩, True.intro⟩, step26216⟩, step26217⟩, True.intro⟩, step26218⟩, True.intro⟩, step26219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26220 : Forces 15 137 13 [1,3,0,10,0,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26221 : Forces 15 137 13 [1,3,12,10,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33704 : Forces 15 137 14 [1,3,0,10,12,11,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step33705 : Forces 15 137 14 [1,3,13,10,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33706 : Forces 15 137 14 [1,3,0,10,12,11,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step40040 : Forces 15 137 16 [1,3,0,10,12,11,0,8,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40041 : Forces 15 137 16 [1,3,15,10,12,11,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step40042 : Forces 15 137 16 [1,3,0,10,12,11,15,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40043 : Forces 15 137 16 [1,3,0,10,12,11,0,8,13,6,15,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step37693 : Forces 15 137 15 [1,3,0,10,12,11,0,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33707 : Forces 15 137 14 [1,3,0,10,12,11,0,8,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37693
  decide +kernel

theorem step33708 : Forces 15 137 14 [1,3,0,10,12,11,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step26222 : Forces 15 137 13 [1,3,0,10,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33706⟩, True.intro⟩, step33707⟩, True.intro⟩, step33708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33709 : Forces 15 137 14 [1,3,0,10,0,11,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33710 : Forces 15 137 14 [1,3,13,10,0,11,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33711 : Forces 15 137 14 [1,3,0,10,13,11,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step40044 : Forces 15 137 16 [1,3,0,10,0,11,12,8,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40045 : Forces 15 137 16 [1,3,15,10,0,11,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42399 : Forces 15 137 18 [1,3,0,10,15,11,12,8,13,6,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42400 : Forces 15 137 18 [1,3,17,10,15,11,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step42401 : Forces 15 137 18 [1,3,0,10,15,11,12,8,13,6,17,9,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step41644 : Forces 15 137 17 [1,3,0,10,15,11,12,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40046 : Forces 15 137 16 [1,3,0,10,15,11,12,8,13,6,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41644
  decide +kernel

theorem step40047 : Forces 15 137 16 [1,3,0,10,0,11,12,8,13,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step37694 : Forces 15 137 15 [1,3,0,10,0,11,12,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40045⟩, True.intro⟩, step40046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33712 : Forces 15 137 14 [1,3,0,10,0,11,12,8,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37694
  decide +kernel

theorem step33713 : Forces 15 137 14 [1,3,0,10,0,11,12,8,0,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step26223 : Forces 15 137 13 [1,3,0,10,0,11,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33710⟩, True.intro⟩, step33711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33712⟩, True.intro⟩, step33713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33714 : Forces 15 137 14 [1,3,0,10,0,11,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33715 : Forces 15 137 14 [1,3,13,10,0,11,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step40048 : Forces 15 137 16 [1,3,0,10,13,11,0,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40049 : Forces 15 137 16 [1,3,15,10,13,11,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step40050 : Forces 15 137 16 [1,3,0,10,13,11,15,8,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step40051 : Forces 15 137 16 [1,3,0,10,13,11,0,8,12,6,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step37695 : Forces 15 137 15 [1,3,0,10,13,11,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33716 : Forces 15 137 14 [1,3,0,10,13,11,0,8,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37695
  decide +kernel

theorem step40052 : Forces 15 137 16 [1,3,0,10,0,11,13,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40053 : Forces 15 137 16 [1,3,15,10,0,11,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step40054 : Forces 15 137 16 [1,3,0,10,15,11,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 26 ?_
  decide +kernel

theorem step40055 : Forces 15 137 16 [1,3,0,10,0,11,13,8,12,6,15,9,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step37696 : Forces 15 137 15 [1,3,0,10,0,11,13,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40053⟩, True.intro⟩, step40054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33717 : Forces 15 137 14 [1,3,0,10,0,11,13,8,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37696
  decide +kernel

theorem step33718 : Forces 15 137 14 [1,3,0,10,0,11,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step26224 : Forces 15 137 13 [1,3,0,10,0,11,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33715⟩, True.intro⟩, step33716⟩, True.intro⟩, step33717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26225 : Forces 15 137 13 [1,3,0,10,0,11,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14792 : Forces 15 137 12 [1,3,0,10,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26221⟩, True.intro⟩, step26222⟩, True.intro⟩, step26223⟩, True.intro⟩, step26224⟩, True.intro⟩, step26225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26226 : Forces 15 137 13 [1,3,0,10,0,0,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26227 : Forces 15 137 13 [1,3,12,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26228 : Forces 15 137 13 [1,3,0,10,12,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33719 : Forces 15 137 14 [1,3,0,10,0,12,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33720 : Forces 15 137 14 [1,3,13,10,0,12,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33721 : Forces 15 137 14 [1,3,0,10,13,12,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step33722 : Forces 15 137 14 [1,3,0,10,0,12,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33723 : Forces 15 137 14 [1,3,0,10,0,12,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step26229 : Forces 15 137 13 [1,3,0,10,0,12,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33720⟩, True.intro⟩, step33721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33722⟩, True.intro⟩, step33723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26230 : Forces 15 137 13 [1,3,0,10,0,0,11,8,12,6,0,9,5,2] [] Required := by
  refine priced 33 [(3,p 0x1d396a18b48b5a0aa239482c518828c2),(2,p 0x1a294a1c318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step26231 : Forces 15 137 13 [1,3,0,10,0,0,11,8,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14793 : Forces 15 137 12 [1,3,0,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26227⟩, True.intro⟩, step26228⟩, step26229⟩, True.intro⟩, True.intro⟩, step26230⟩, True.intro⟩, step26231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26232 : Forces 15 137 13 [1,3,0,10,0,0,0,8,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step26233 : Forces 15 137 13 [1,3,12,10,0,0,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33724 : Forces 15 137 14 [1,3,0,10,12,0,0,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step33725 : Forces 15 137 14 [1,3,13,10,12,0,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33726 : Forces 15 137 14 [1,3,0,10,12,13,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step33727 : Forces 15 137 14 [1,3,0,10,12,0,13,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad04c831439882c518828c2),(834,p 0xb5ac318c1c318818c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step33728 : Forces 15 137 14 [1,3,0,10,12,0,0,8,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step26234 : Forces 15 137 13 [1,3,0,10,12,0,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33725⟩, True.intro⟩, True.intro⟩, step33726⟩, step33727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33729 : Forces 15 137 14 [1,3,0,10,0,12,0,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33730 : Forces 15 137 14 [1,3,13,10,0,12,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33731 : Forces 15 137 14 [1,3,0,10,13,12,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step33732 : Forces 15 137 14 [1,3,0,10,0,12,13,8,11,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step33733 : Forces 15 137 14 [1,3,0,10,0,12,0,8,11,6,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step26235 : Forces 15 137 13 [1,3,0,10,0,12,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33730⟩, True.intro⟩, step33731⟩, True.intro⟩, step33732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26236 : Forces 15 137 13 [1,3,0,10,0,0,12,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0aa239482c518828c2),(834,p 0x2d6b1a294a1c318818c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step26237 : Forces 15 137 13 [1,3,0,10,0,0,0,8,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step14794 : Forces 15 137 12 [1,3,0,10,0,0,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26233⟩, True.intro⟩, step26234⟩, step26235⟩, step26236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14795 : Forces 15 137 12 [1,3,0,10,0,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step6340 : Forces 15 137 11 [1,3,0,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14790⟩, True.intro⟩, step14791⟩, step14792⟩, step14793⟩, True.intro⟩, step14794⟩, True.intro⟩, step14795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14796 : Forces 15 137 12 [1,3,0,0,10,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14797 : Forces 15 137 12 [1,3,11,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step26238 : Forces 15 137 13 [1,3,0,11,10,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step26239 : Forces 15 137 13 [1,3,12,11,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33734 : Forces 15 137 14 [1,3,0,11,10,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step33735 : Forces 15 137 14 [1,3,13,11,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33736 : Forces 15 137 14 [1,3,0,11,10,12,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33737 : Forces 15 137 14 [1,3,0,11,10,12,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step33738 : Forces 15 137 14 [1,3,0,11,10,12,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step26240 : Forces 15 137 13 [1,3,0,11,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33736⟩, True.intro⟩, step33737⟩, True.intro⟩, step33738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26241 : Forces 15 137 13 [1,3,0,11,10,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33739 : Forces 15 137 14 [1,3,0,11,10,0,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step33740 : Forces 15 137 14 [1,3,13,11,10,0,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33741 : Forces 15 137 14 [1,3,0,11,10,13,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step33742 : Forces 15 137 14 [1,3,0,11,10,0,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33743 : Forces 15 137 14 [1,3,0,11,10,0,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step26242 : Forces 15 137 13 [1,3,0,11,10,0,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33740⟩, True.intro⟩, True.intro⟩, step33741⟩, step33742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26243 : Forces 15 137 13 [1,3,0,11,10,0,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step14798 : Forces 15 137 12 [1,3,0,11,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26239⟩, True.intro⟩, True.intro⟩, step26240⟩, step26241⟩, True.intro⟩, step26242⟩, True.intro⟩, step26243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26244 : Forces 15 137 13 [1,3,0,0,10,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26245 : Forces 15 137 13 [1,3,12,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33744 : Forces 15 137 14 [1,3,0,12,10,11,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step33745 : Forces 15 137 14 [1,3,13,12,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33746 : Forces 15 137 14 [1,3,0,12,10,11,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step33747 : Forces 15 137 14 [1,3,0,12,10,11,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step33748 : Forces 15 137 14 [1,3,0,12,10,11,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step26246 : Forces 15 137 13 [1,3,0,12,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33746⟩, True.intro⟩, step33747⟩, True.intro⟩, step33748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33749 : Forces 15 137 14 [1,3,0,0,10,11,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33750 : Forces 15 137 14 [1,3,13,0,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33751 : Forces 15 137 14 [1,3,0,13,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step33752 : Forces 15 137 14 [1,3,0,0,10,11,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step33753 : Forces 15 137 14 [1,3,0,0,10,11,12,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step26247 : Forces 15 137 13 [1,3,0,0,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33750⟩, step33751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33752⟩, True.intro⟩, step33753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26248 : Forces 15 137 13 [1,3,0,0,10,11,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step26249 : Forces 15 137 13 [1,3,0,0,10,11,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step14799 : Forces 15 137 12 [1,3,0,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26245⟩, step26246⟩, True.intro⟩, True.intro⟩, step26247⟩, True.intro⟩, step26248⟩, True.intro⟩, step26249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26250 : Forces 15 137 13 [1,3,0,0,10,0,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26251 : Forces 15 137 13 [1,3,12,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26252 : Forces 15 137 13 [1,3,0,12,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33754 : Forces 15 137 14 [1,3,0,0,10,12,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33755 : Forces 15 137 14 [1,3,13,0,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33756 : Forces 15 137 14 [1,3,0,13,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step33757 : Forces 15 137 14 [1,3,0,0,10,12,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33758 : Forces 15 137 14 [1,3,0,0,10,12,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step26253 : Forces 15 137 13 [1,3,0,0,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33755⟩, step33756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33757⟩, True.intro⟩, step33758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26254 : Forces 15 137 13 [1,3,0,0,10,0,11,8,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step26255 : Forces 15 137 13 [1,3,0,0,10,0,11,8,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14800 : Forces 15 137 12 [1,3,0,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26251⟩, step26252⟩, True.intro⟩, step26253⟩, True.intro⟩, True.intro⟩, step26254⟩, True.intro⟩, step26255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14801 : Forces 15 137 12 [1,3,0,0,10,0,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 10000 [(111,p 0x74e5a872d239682ea94629134618830c2),(56,p 0x74e5a872d231682aa94629134618830c2),(111,p 0x74e5a872d231682aa92628f34618830c2),(444,p 0x74e5a862d22d682a990628f2c518828c2),(889,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step14802 : Forces 15 137 12 [1,3,0,0,10,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6341 : Forces 15 137 11 [1,3,0,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14797⟩, step14798⟩, True.intro⟩, step14799⟩, step14800⟩, True.intro⟩, step14801⟩, True.intro⟩, step14802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14803 : Forces 15 137 12 [1,3,0,0,0,10,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step14804 : Forces 15 137 12 [1,3,11,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step26256 : Forces 15 137 13 [1,3,0,11,0,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26257 : Forces 15 137 13 [1,3,12,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33759 : Forces 15 137 14 [1,3,0,11,12,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step33760 : Forces 15 137 14 [1,3,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33761 : Forces 15 137 14 [1,3,0,11,12,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step40056 : Forces 15 137 16 [1,3,0,11,12,10,0,8,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40057 : Forces 15 137 16 [1,3,15,11,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step40058 : Forces 15 137 16 [1,3,0,11,12,10,15,8,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step40059 : Forces 15 137 16 [1,3,0,11,12,10,0,8,13,6,15,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step37697 : Forces 15 137 15 [1,3,0,11,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33762 : Forces 15 137 14 [1,3,0,11,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37697
  decide +kernel

theorem step33763 : Forces 15 137 14 [1,3,0,11,12,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step26258 : Forces 15 137 13 [1,3,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33761⟩, True.intro⟩, step33762⟩, True.intro⟩, step33763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33764 : Forces 15 137 14 [1,3,0,11,0,10,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33765 : Forces 15 137 14 [1,3,13,11,0,10,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step40060 : Forces 15 137 16 [1,3,0,11,13,10,12,8,0,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step40061 : Forces 15 137 16 [1,3,15,11,13,10,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step40062 : Forces 15 137 16 [1,3,0,11,13,10,12,8,15,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step40063 : Forces 15 137 16 [1,3,0,11,13,10,12,8,0,6,15,9,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step37698 : Forces 15 137 15 [1,3,0,11,13,10,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40062⟩, True.intro⟩, step40063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33766 : Forces 15 137 14 [1,3,0,11,13,10,12,8,0,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37698
  decide +kernel

theorem step40064 : Forces 15 137 16 [1,3,0,11,0,10,12,8,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40065 : Forces 15 137 16 [1,3,15,11,0,10,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42402 : Forces 15 137 18 [1,3,0,11,15,10,12,8,13,6,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42403 : Forces 15 137 18 [1,3,17,11,15,10,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step42404 : Forces 15 137 18 [1,3,0,11,15,10,12,8,13,6,17,9,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step41645 : Forces 15 137 17 [1,3,0,11,15,10,12,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40066 : Forces 15 137 16 [1,3,0,11,15,10,12,8,13,6,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41645
  decide +kernel

theorem step40067 : Forces 15 137 16 [1,3,0,11,0,10,12,8,13,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step37699 : Forces 15 137 15 [1,3,0,11,0,10,12,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40065⟩, True.intro⟩, step40066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33767 : Forces 15 137 14 [1,3,0,11,0,10,12,8,13,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37699
  decide +kernel

theorem step33768 : Forces 15 137 14 [1,3,0,11,0,10,12,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step26259 : Forces 15 137 13 [1,3,0,11,0,10,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33765⟩, True.intro⟩, step33766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33767⟩, True.intro⟩, step33768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33769 : Forces 15 137 14 [1,3,0,11,0,10,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33770 : Forces 15 137 14 [1,3,13,11,0,10,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step40068 : Forces 15 137 16 [1,3,0,11,13,10,0,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40069 : Forces 15 137 16 [1,3,15,11,13,10,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step40070 : Forces 15 137 16 [1,3,0,11,13,10,15,8,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40071 : Forces 15 137 16 [1,3,0,11,13,10,0,8,12,6,15,9,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step37700 : Forces 15 137 15 [1,3,0,11,13,10,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33771 : Forces 15 137 14 [1,3,0,11,13,10,0,8,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37700
  decide +kernel

theorem step40072 : Forces 15 137 16 [1,3,0,11,0,10,13,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40073 : Forces 15 137 16 [1,3,15,11,0,10,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step40074 : Forces 15 137 16 [1,3,0,11,15,10,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 10 26 ?_
  decide +kernel

theorem step40075 : Forces 15 137 16 [1,3,0,11,0,10,13,8,12,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step37701 : Forces 15 137 15 [1,3,0,11,0,10,13,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40073⟩, True.intro⟩, step40074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33772 : Forces 15 137 14 [1,3,0,11,0,10,13,8,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37701
  decide +kernel

theorem step33773 : Forces 15 137 14 [1,3,0,11,0,10,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step26260 : Forces 15 137 13 [1,3,0,11,0,10,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33770⟩, True.intro⟩, step33771⟩, True.intro⟩, step33772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26261 : Forces 15 137 13 [1,3,0,11,0,10,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14805 : Forces 15 137 12 [1,3,0,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26257⟩, True.intro⟩, step26258⟩, True.intro⟩, step26259⟩, True.intro⟩, step26260⟩, True.intro⟩, step26261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26262 : Forces 15 137 13 [1,3,0,0,11,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26263 : Forces 15 137 13 [1,3,12,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33774 : Forces 15 137 14 [1,3,0,12,11,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step33775 : Forces 15 137 14 [1,3,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33776 : Forces 15 137 14 [1,3,0,12,11,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step33777 : Forces 15 137 14 [1,3,0,12,11,10,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step33778 : Forces 15 137 14 [1,3,0,12,11,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step26264 : Forces 15 137 13 [1,3,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33776⟩, True.intro⟩, step33777⟩, True.intro⟩, step33778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33779 : Forces 15 137 14 [1,3,0,0,11,10,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33780 : Forces 15 137 14 [1,3,13,0,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step40076 : Forces 15 137 16 [1,3,0,13,11,10,12,8,0,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step40077 : Forces 15 137 16 [1,3,15,13,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(312,p 0xe9cb51b2d2814938a4984a4a),(313,p 0x74e5a8c96940a49c524c),(313,p 0x74e5a8b94940a49c4a4c)] ?_
  decide +kernel

theorem step40078 : Forces 15 137 16 [1,3,0,13,11,10,12,8,15,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step40079 : Forces 15 137 16 [1,3,0,13,11,10,12,8,0,6,15,9,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step37702 : Forces 15 137 15 [1,3,0,13,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40078⟩, True.intro⟩, step40079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33781 : Forces 15 137 14 [1,3,0,13,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37702
  decide +kernel

theorem step33782 : Forces 15 137 14 [1,3,0,0,11,10,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step33783 : Forces 15 137 14 [1,3,0,0,11,10,12,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step26265 : Forces 15 137 13 [1,3,0,0,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33780⟩, step33781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33782⟩, True.intro⟩, step33783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26266 : Forces 15 137 13 [1,3,0,0,11,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step26267 : Forces 15 137 13 [1,3,0,0,11,10,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step14806 : Forces 15 137 12 [1,3,0,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26263⟩, step26264⟩, True.intro⟩, True.intro⟩, step26265⟩, True.intro⟩, step26266⟩, True.intro⟩, step26267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26268 : Forces 15 137 13 [1,3,0,0,0,10,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26269 : Forces 15 137 13 [1,3,12,0,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33784 : Forces 15 137 14 [1,3,0,12,0,10,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33785 : Forces 15 137 14 [1,3,13,12,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step40080 : Forces 15 137 16 [1,3,0,12,13,10,11,8,0,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step40081 : Forces 15 137 16 [1,3,15,12,13,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step40082 : Forces 15 137 16 [1,3,0,12,13,10,11,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step40083 : Forces 15 137 16 [1,3,0,12,13,10,11,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step37703 : Forces 15 137 15 [1,3,0,12,13,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40082⟩, True.intro⟩, step40083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33786 : Forces 15 137 14 [1,3,0,12,13,10,11,8,0,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37703
  decide +kernel

theorem step33787 : Forces 15 137 14 [1,3,0,12,0,10,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33788 : Forces 15 137 14 [1,3,0,12,0,10,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step26270 : Forces 15 137 13 [1,3,0,12,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33785⟩, True.intro⟩, step33786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33787⟩, True.intro⟩, step33788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33789 : Forces 15 137 14 [1,3,0,0,12,10,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33790 : Forces 15 137 14 [1,3,13,0,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step40084 : Forces 15 137 16 [1,3,0,13,12,10,11,8,0,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c34518828c2),(2,p 0x3a5ad45ca4a04a4e24418820c2),(2,p 0x2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step40085 : Forces 15 137 16 [1,3,15,13,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step40086 : Forces 15 137 16 [1,3,0,13,12,10,11,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step40087 : Forces 15 137 16 [1,3,0,13,12,10,11,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step37704 : Forces 15 137 15 [1,3,0,13,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40086⟩, True.intro⟩, step40087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33791 : Forces 15 137 14 [1,3,0,13,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37704
  decide +kernel

theorem step33792 : Forces 15 137 14 [1,3,0,0,12,10,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33793 : Forces 15 137 14 [1,3,0,0,12,10,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step26271 : Forces 15 137 13 [1,3,0,0,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33790⟩, step33791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33792⟩, True.intro⟩, step33793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26272 : Forces 15 137 13 [1,3,0,0,0,10,11,8,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26273 : Forces 15 137 13 [1,3,0,0,0,10,11,8,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14807 : Forces 15 137 12 [1,3,0,0,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26269⟩, step26270⟩, step26271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26272⟩, True.intro⟩, step26273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26274 : Forces 15 137 13 [1,3,0,0,0,10,0,8,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step26275 : Forces 15 137 13 [1,3,12,0,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33794 : Forces 15 137 14 [1,3,0,12,0,10,0,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33795 : Forces 15 137 14 [1,3,13,12,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33796 : Forces 15 137 14 [1,3,0,12,13,10,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step33797 : Forces 15 137 14 [1,3,0,12,0,10,13,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a862d22d682239482c518828c2),(834,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step33798 : Forces 15 137 14 [1,3,0,12,0,10,0,8,11,6,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step26276 : Forces 15 137 13 [1,3,0,12,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33795⟩, True.intro⟩, step33796⟩, True.intro⟩, step33797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26277 : Forces 15 137 13 [1,3,0,0,12,10,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step26278 : Forces 15 137 13 [1,3,0,0,0,10,12,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26279 : Forces 15 137 13 [1,3,0,0,0,10,0,8,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step14808 : Forces 15 137 12 [1,3,0,0,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26275⟩, step26276⟩, step26277⟩, True.intro⟩, step26278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14809 : Forces 15 137 12 [1,3,0,0,0,10,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step6342 : Forces 15 137 11 [1,3,0,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14804⟩, step14805⟩, step14806⟩, True.intro⟩, step14807⟩, True.intro⟩, step14808⟩, True.intro⟩, step14809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
