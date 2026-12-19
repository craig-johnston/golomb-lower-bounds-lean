import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4474 : Forces 15 137 11 [1,3,0,6,0,0,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a9a2394834518828c2),(2,p 0x3ae96b51729282689e314824418820c2),(2,p 0x3a5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4475 : Forces 15 137 11 [1,3,10,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c9694154d11ca40c51852882942),(2,p 0x3ae96b51729282689e3148),(2,p 0x3a5ad65494a089e314a)] ?_
  decide +kernel

theorem step4476 : Forces 15 137 11 [1,3,0,6,10,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(69,p 0x1d74e5a8c9694154c8314418834618830c2),(105,p 0x1d74e5a8c9694154c8314418834518828c2),(555,p 0x1d74e5a8c9694154c8314398834518828c2),(70,p 0x1d74e5a8b9694154c8314398834518828c2),(173,p 0x1d74c5a8b9494154c831439882c518828c2),(35,p 0x1d5cb5a8a9494113c631431882c518828c2)] ?_
  decide +kernel

theorem step9770 : Forces 15 137 12 [1,3,0,6,0,10,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9771 : Forces 15 137 12 [1,3,11,6,0,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0xeba72d464b4a0a9273111ca40c51852882942),(270,p 0x7592d6a2a5250448398314a),(270,p 0x1d2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step9772 : Forces 15 137 12 [1,3,0,6,11,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step9773 : Forces 15 137 12 [1,3,0,6,0,10,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0524e29262239482c518828c2),(416,p 0xeba72d45cb4a0524e25262239482c518828c2),(417,p 0x75b2d6a2a525025271a314824418820c2)] ?_
  decide +kernel

theorem step18718 : Forces 15 137 13 [1,3,0,6,0,10,0,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18719 : Forces 15 137 13 [1,3,12,6,0,10,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step18720 : Forces 15 137 13 [1,3,0,6,12,10,0,8,11,9,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step18721 : Forces 15 137 13 [1,3,0,6,0,10,12,8,11,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step18722 : Forces 15 137 13 [1,3,0,6,0,10,0,8,11,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18723 : Forces 15 137 13 [1,3,0,6,0,10,0,8,11,9,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9774 : Forces 15 137 12 [1,3,0,6,0,10,0,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18719⟩, True.intro⟩, step18720⟩, True.intro⟩, step18721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18722⟩, step18723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9775 : Forces 15 137 12 [1,3,0,6,0,10,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0x74e62cb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step18724 : Forces 15 137 13 [1,3,0,6,0,10,0,8,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18725 : Forces 15 137 13 [1,3,12,6,0,10,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18726 : Forces 15 137 13 [1,3,0,6,12,10,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29207 : Forces 15 137 14 [1,3,0,6,0,10,12,8,0,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29208 : Forces 15 137 14 [1,3,13,6,0,10,12,8,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29209 : Forces 15 137 14 [1,3,0,6,13,10,12,8,0,9,0,11,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step29210 : Forces 15 137 14 [1,3,0,6,0,10,12,8,13,9,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step29211 : Forces 15 137 14 [1,3,0,6,0,10,12,8,0,9,13,11,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step18727 : Forces 15 137 13 [1,3,0,6,0,10,12,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29208⟩, True.intro⟩, step29209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29210⟩, True.intro⟩, step29211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29212 : Forces 15 137 14 [1,3,0,6,0,10,0,8,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29213 : Forces 15 137 14 [1,3,13,6,0,10,0,8,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29214 : Forces 15 137 14 [1,3,0,6,13,10,0,8,12,9,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step29215 : Forces 15 137 14 [1,3,0,6,0,10,13,8,12,9,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29216 : Forces 15 137 14 [1,3,0,6,0,10,0,8,12,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step18728 : Forces 15 137 13 [1,3,0,6,0,10,0,8,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29213⟩, True.intro⟩, step29214⟩, True.intro⟩, step29215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18729 : Forces 15 137 13 [1,3,0,6,0,10,0,8,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9776 : Forces 15 137 12 [1,3,0,6,0,10,0,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step18724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18725⟩, True.intro⟩, step18726⟩, True.intro⟩, step18727⟩, True.intro⟩, step18728⟩, True.intro⟩, step18729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4477 : Forces 15 137 11 [1,3,0,6,0,10,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9771⟩, True.intro⟩, step9772⟩, True.intro⟩, step9773⟩, True.intro⟩, step9774⟩, True.intro⟩, step9775⟩, step9776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4478 : Forces 15 137 11 [1,3,0,6,0,0,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1d74e5a8c96940a49caa239482c518828c2),(152,p 0x1d74e5a8c96940a49c9a239482c518828c2),(454,p 0x1d74e5a8b94940a49c9a239482c518828c2),(303,p 0x1d64b5a8a94940949c89a294824418820c2),(152,p 0xc630318c)] ?_
  decide +kernel

theorem step9777 : Forces 15 137 12 [1,3,0,6,0,0,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step9778 : Forces 15 137 12 [1,3,11,6,0,0,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b4154d11ca40c51852882942),(2,p 0xeba5ad42d692689e3148),(2,p 0x74b5ac89e314a)] ?_
  decide +kernel

theorem step9779 : Forces 15 137 12 [1,3,0,6,11,0,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 9999 [(46,p 0xeba72d4316916b415549314418834618830c2),(780,p 0xeba72d4316916b4154c8314398834518828c2),(91,p 0x75d316a16b4954c831439882c518828c2),(138,p 0x3ab96b513446314318824418820c2)] ?_
  decide +kernel

theorem step18730 : Forces 15 137 13 [1,3,0,6,0,11,0,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18731 : Forces 15 137 13 [1,3,12,6,0,11,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step18732 : Forces 15 137 13 [1,3,0,6,12,11,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step18733 : Forces 15 137 13 [1,3,0,6,0,11,12,8,10,9,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1d74e5a85ad22d682239482c518828c2),(1,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step18734 : Forces 15 137 13 [1,3,0,6,0,11,0,8,10,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18735 : Forces 15 137 13 [1,3,0,6,0,11,0,8,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step9780 : Forces 15 137 12 [1,3,0,6,0,11,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18731⟩, True.intro⟩, step18732⟩, True.intro⟩, step18733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18734⟩, step18735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9781 : Forces 15 137 12 [1,3,0,6,0,0,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step9782 : Forces 15 137 12 [1,3,0,6,0,0,0,8,10,9,11,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x74e62c731439892aaa6414834618830c2),(164,p 0x74e62c731431892a9a2394834518828c2),(164,p 0x74e62c731431892a99e394834518828c2),(164,p 0x3a7316398a2a99e39482c518828c2),(109,p 0x3a7316318a2a99e39482c518828c2),(55,p 0x3a7316318a2a99e394824418820c2),(328,p 0x1d398b2689a314824418820c2),(163,p 0x318c1e318c)] ?_
  decide +kernel

theorem step9783 : Forces 15 137 12 [1,3,0,6,0,0,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4479 : Forces 15 137 11 [1,3,0,6,0,0,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9778⟩, True.intro⟩, step9779⟩, step9780⟩, step9781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9782⟩, step9783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4480 : Forces 15 137 11 [1,3,0,6,0,0,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5192d282a9a2394834518828c2),(1,p 0xe9cc59729282689e314824418820c2)] ?_
  decide +kernel

theorem step9784 : Forces 15 137 12 [1,3,0,6,0,0,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step9785 : Forces 15 137 12 [1,3,11,6,0,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9786 : Forces 15 137 12 [1,3,0,6,11,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step18736 : Forces 15 137 13 [1,3,0,6,0,11,0,8,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18737 : Forces 15 137 13 [1,3,12,6,0,11,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18738 : Forces 15 137 13 [1,3,0,6,12,11,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step29217 : Forces 15 137 14 [1,3,0,6,0,11,12,8,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29218 : Forces 15 137 14 [1,3,13,6,0,11,12,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29219 : Forces 15 137 14 [1,3,0,6,13,11,12,8,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step35682 : Forces 15 137 15 [1,3,0,6,0,11,12,8,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35683 : Forces 15 137 15 [1,3,14,6,0,11,12,8,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35684 : Forces 15 137 15 [1,3,0,6,14,11,12,8,13,9,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step35685 : Forces 15 137 15 [1,3,0,6,0,11,12,8,13,9,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step29220 : Forces 15 137 14 [1,3,0,6,0,11,12,8,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step35682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35683⟩, True.intro⟩, step35684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29221 : Forces 15 137 14 [1,3,0,6,0,11,12,8,0,9,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step18739 : Forces 15 137 13 [1,3,0,6,0,11,12,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29218⟩, True.intro⟩, step29219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29220⟩, True.intro⟩, step29221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29222 : Forces 15 137 14 [1,3,0,6,0,11,0,8,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29223 : Forces 15 137 14 [1,3,13,6,0,11,0,8,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29224 : Forces 15 137 14 [1,3,0,6,13,11,0,8,12,9,0,10,5,2] [] Required := by
  refine priced 9995 [(312,p 0x1d396a18b48b5a0a94730839441c834618830c2),(313,p 0x1d396a18b48b5a0a92730839439c834518828c2),(312,p 0xe9cb50c5a4a92730839439c834518828c2)] ?_
  decide +kernel

theorem step29225 : Forces 15 137 14 [1,3,0,6,0,11,13,8,12,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29226 : Forces 15 137 14 [1,3,0,6,0,11,0,8,12,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18740 : Forces 15 137 13 [1,3,0,6,0,11,0,8,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29223⟩, True.intro⟩, step29224⟩, True.intro⟩, step29225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18741 : Forces 15 137 13 [1,3,0,6,0,11,0,8,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9787 : Forces 15 137 12 [1,3,0,6,0,11,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18737⟩, True.intro⟩, step18738⟩, True.intro⟩, step18739⟩, True.intro⟩, step18740⟩, True.intro⟩, step18741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9788 : Forces 15 137 12 [1,3,0,6,0,0,11,8,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a8b96940a49c9a239482c518828c2),(417,p 0x6cb5a8a94940949c89a314824418820c2),(417,p 0x94a4318c)] ?_
  decide +kernel

theorem step18742 : Forces 15 137 13 [1,3,0,6,0,0,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step18743 : Forces 15 137 13 [1,3,12,6,0,0,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step29227 : Forces 15 137 14 [1,3,0,6,12,0,0,8,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step29228 : Forces 15 137 14 [1,3,13,6,12,0,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29229 : Forces 15 137 14 [1,3,0,6,12,13,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d396a18b48b5a0a94730839441c834618830c2),(454,p 0x1d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step29230 : Forces 15 137 14 [1,3,0,6,12,0,13,8,11,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step29231 : Forces 15 137 14 [1,3,0,6,12,0,0,8,11,9,13,10,5,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step18744 : Forces 15 137 13 [1,3,0,6,12,0,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29228⟩, True.intro⟩, True.intro⟩, step29229⟩, step29230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29232 : Forces 15 137 14 [1,3,0,6,0,12,0,8,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29233 : Forces 15 137 14 [1,3,13,6,0,12,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29234 : Forces 15 137 14 [1,3,0,6,13,12,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step35686 : Forces 15 137 15 [1,3,0,6,0,12,13,8,11,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35687 : Forces 15 137 15 [1,3,14,6,0,12,13,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35688 : Forces 15 137 15 [1,3,0,6,14,12,13,8,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35689 : Forces 15 137 15 [1,3,0,6,0,12,13,8,11,9,14,10,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step29235 : Forces 15 137 14 [1,3,0,6,0,12,13,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step35686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35687⟩, True.intro⟩, step35688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29236 : Forces 15 137 14 [1,3,0,6,0,12,0,8,11,9,13,10,5,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step18745 : Forces 15 137 13 [1,3,0,6,0,12,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29233⟩, True.intro⟩, step29234⟩, True.intro⟩, step29235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18746 : Forces 15 137 13 [1,3,0,6,0,0,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step18747 : Forces 15 137 13 [1,3,0,6,0,0,0,8,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step9789 : Forces 15 137 12 [1,3,0,6,0,0,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18743⟩, True.intro⟩, step18744⟩, step18745⟩, step18746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9790 : Forces 15 137 12 [1,3,0,6,0,0,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4481 : Forces 15 137 11 [1,3,0,6,0,0,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step9784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9785⟩, True.intro⟩, step9786⟩, step9787⟩, step9788⟩, True.intro⟩, step9789⟩, True.intro⟩, step9790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2208 : Forces 15 137 10 [1,3,0,6,0,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4475⟩, True.intro⟩, step4476⟩, step4477⟩, step4478⟩, True.intro⟩, step4479⟩, True.intro⟩, step4480⟩, step4481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2209 : Forces 15 137 10 [1,3,0,6,0,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167592d282a9a2394834518828c2),(1,p 0x3a73165d729282689e314824418820c2)] ?_
  decide +kernel

end Pure15L137
