import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5962 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step5963 : Forces 15 137 11 [1,3,10,0,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step13760 : Forces 15 137 12 [1,3,0,10,0,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13761 : Forces 15 137 12 [1,3,11,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step24562 : Forces 15 137 13 [1,3,0,10,11,0,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24563 : Forces 15 137 13 [1,3,12,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32625 : Forces 15 137 14 [1,3,0,10,11,12,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32626 : Forces 15 137 14 [1,3,13,10,11,12,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32627 : Forces 15 137 14 [1,3,0,10,11,12,8,13,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step39771 : Forces 15 137 16 [1,3,0,10,11,12,8,0,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39772 : Forces 15 137 16 [1,3,15,10,11,12,8,0,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39773 : Forces 15 137 16 [1,3,0,10,11,12,8,15,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step39774 : Forces 15 137 16 [1,3,0,10,11,12,8,0,6,13,15,9,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step37205 : Forces 15 137 15 [1,3,0,10,11,12,8,0,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39773⟩, True.intro⟩, True.intro⟩, step39774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32628 : Forces 15 137 14 [1,3,0,10,11,12,8,0,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37205
  decide +kernel

theorem step32629 : Forces 15 137 14 [1,3,0,10,11,12,8,0,6,0,13,9,5,2] [] Required := by
  refine priced 33 [(3,p 0x74c524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24564 : Forces 15 137 13 [1,3,0,10,11,12,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32627⟩, True.intro⟩, step32628⟩, step32629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32630 : Forces 15 137 14 [1,3,0,10,11,0,8,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32631 : Forces 15 137 14 [1,3,13,10,11,0,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32632 : Forces 15 137 14 [1,3,0,10,11,13,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step39775 : Forces 15 137 16 [1,3,0,10,11,0,8,12,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39776 : Forces 15 137 16 [1,3,15,10,11,0,8,12,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39777 : Forces 15 137 16 [1,3,0,10,11,15,8,12,6,13,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step39778 : Forces 15 137 16 [1,3,0,10,11,0,8,12,6,13,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37206 : Forces 15 137 15 [1,3,0,10,11,0,8,12,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39776⟩, True.intro⟩, True.intro⟩, step39777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32633 : Forces 15 137 14 [1,3,0,10,11,0,8,12,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37206
  decide +kernel

theorem step32634 : Forces 15 137 14 [1,3,0,10,11,0,8,12,6,0,13,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0xe98a48b520528e4c831439882c518828c2),(953,p 0x5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step24565 : Forces 15 137 13 [1,3,0,10,11,0,8,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32631⟩, True.intro⟩, True.intro⟩, step32632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32633⟩, step32634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32635 : Forces 15 137 14 [1,3,0,10,11,0,8,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32636 : Forces 15 137 14 [1,3,13,10,11,0,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32637 : Forces 15 137 14 [1,3,0,10,11,13,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32638 : Forces 15 137 14 [1,3,0,10,11,0,8,13,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32639 : Forces 15 137 14 [1,3,0,10,11,0,8,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24566 : Forces 15 137 13 [1,3,0,10,11,0,8,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32636⟩, True.intro⟩, True.intro⟩, step32637⟩, True.intro⟩, step32638⟩, True.intro⟩, True.intro⟩, step32639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24567 : Forces 15 137 13 [1,3,0,10,11,0,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step13762 : Forces 15 137 12 [1,3,0,10,11,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24563⟩, True.intro⟩, True.intro⟩, step24564⟩, True.intro⟩, step24565⟩, True.intro⟩, step24566⟩, step24567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24568 : Forces 15 137 13 [1,3,0,10,0,11,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24569 : Forces 15 137 13 [1,3,12,10,0,11,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32640 : Forces 15 137 14 [1,3,0,10,12,11,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32641 : Forces 15 137 14 [1,3,13,10,12,11,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32642 : Forces 15 137 14 [1,3,0,10,12,11,8,13,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32643 : Forces 15 137 14 [1,3,0,10,12,11,8,0,6,13,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32644 : Forces 15 137 14 [1,3,0,10,12,11,8,0,6,0,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step24570 : Forces 15 137 13 [1,3,0,10,12,11,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32642⟩, True.intro⟩, step32643⟩, step32644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24571 : Forces 15 137 13 [1,3,0,10,0,11,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d5cb524529029471e394824418820c2)] ?_
  decide +kernel

theorem step32645 : Forces 15 137 14 [1,3,0,10,0,11,8,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32646 : Forces 15 137 14 [1,3,13,10,0,11,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39779 : Forces 15 137 16 [1,3,0,10,13,11,8,0,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39780 : Forces 15 137 16 [1,3,15,10,13,11,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39781 : Forces 15 137 16 [1,3,0,10,13,11,8,15,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39782 : Forces 15 137 16 [1,3,0,10,13,11,8,0,6,12,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step37207 : Forces 15 137 15 [1,3,0,10,13,11,8,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step39779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39781⟩, True.intro⟩, True.intro⟩, step39782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32647 : Forces 15 137 14 [1,3,0,10,13,11,8,0,6,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37207
  decide +kernel

theorem step32648 : Forces 15 137 14 [1,3,0,10,0,11,8,13,6,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32649 : Forces 15 137 14 [1,3,0,10,0,11,8,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24572 : Forces 15 137 13 [1,3,0,10,0,11,8,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32646⟩, True.intro⟩, step32647⟩, True.intro⟩, True.intro⟩, step32648⟩, True.intro⟩, True.intro⟩, step32649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24573 : Forces 15 137 13 [1,3,0,10,0,11,8,0,6,0,12,9,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13763 : Forces 15 137 12 [1,3,0,10,0,11,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24569⟩, True.intro⟩, step24570⟩, True.intro⟩, True.intro⟩, step24571⟩, True.intro⟩, step24572⟩, step24573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24574 : Forces 15 137 13 [1,3,0,10,0,0,8,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step24575 : Forces 15 137 13 [1,3,12,10,0,0,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32650 : Forces 15 137 14 [1,3,0,10,12,0,8,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32651 : Forces 15 137 14 [1,3,13,10,12,0,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32652 : Forces 15 137 14 [1,3,0,10,12,13,8,11,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step32653 : Forces 15 137 14 [1,3,0,10,12,0,8,11,6,13,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step32654 : Forces 15 137 14 [1,3,0,10,12,0,8,11,6,0,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step24576 : Forces 15 137 13 [1,3,0,10,12,0,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32651⟩, True.intro⟩, True.intro⟩, step32652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32653⟩, step32654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24577 : Forces 15 137 13 [1,3,0,10,0,12,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d5cb524529029471e394824418820c2)] ?_
  decide +kernel

theorem step24578 : Forces 15 137 13 [1,3,0,10,0,0,8,11,6,12,0,9,5,2] [] Required := by
  refine priced 10004 [(460,p 0x1d396a1ab48b5a0aa639482c518828c2),(230,p 0x1d396a1ab48b5a09a239482c518828c2),(115,p 0xe96b50b5a499e314824418820c2),(1034,p 0xb5ac79629481c318818c2)] ?_
  decide +kernel

theorem step24579 : Forces 15 137 13 [1,3,0,10,0,0,8,11,6,0,12,9,5,2] [] Required := by
  refine priced 5001 [(111,p 0x1d394918a40b51c9a639482c518828c2),(611,p 0xb96a48a52089e314824418820c2),(56,p 0xb96a48a52089a294824418820c2)] ?_
  decide +kernel

theorem step13764 : Forces 15 137 12 [1,3,0,10,0,0,8,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24575⟩, True.intro⟩, step24576⟩, step24577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24578⟩, step24579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24580 : Forces 15 137 13 [1,3,0,10,0,0,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step24581 : Forces 15 137 13 [1,3,12,10,0,0,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32655 : Forces 15 137 14 [1,3,0,10,12,0,8,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32656 : Forces 15 137 14 [1,3,13,10,12,0,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39783 : Forces 15 137 16 [1,3,0,10,12,13,8,0,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39784 : Forces 15 137 16 [1,3,15,10,12,13,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step39785 : Forces 15 137 16 [1,3,0,10,12,13,8,15,6,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39786 : Forces 15 137 16 [1,3,0,10,12,13,8,0,6,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 12 35 ?_
  decide +kernel

theorem step37208 : Forces 15 137 15 [1,3,0,10,12,13,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39785⟩, True.intro⟩, True.intro⟩, step39786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32657 : Forces 15 137 14 [1,3,0,10,12,13,8,0,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37208
  decide +kernel

theorem step39787 : Forces 15 137 16 [1,3,0,10,12,0,8,13,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39788 : Forces 15 137 16 [1,3,15,10,12,0,8,13,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39789 : Forces 15 137 16 [1,3,0,10,12,15,8,13,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 27 ?_
  decide +kernel

theorem step39790 : Forces 15 137 16 [1,3,0,10,12,0,8,13,6,11,15,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step37209 : Forces 15 137 15 [1,3,0,10,12,0,8,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39788⟩, True.intro⟩, True.intro⟩, step39789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32658 : Forces 15 137 14 [1,3,0,10,12,0,8,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37209
  decide +kernel

theorem step32659 : Forces 15 137 14 [1,3,0,10,12,0,8,0,6,11,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step24582 : Forces 15 137 13 [1,3,0,10,12,0,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32656⟩, True.intro⟩, True.intro⟩, step32657⟩, True.intro⟩, step32658⟩, True.intro⟩, True.intro⟩, step32659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32660 : Forces 15 137 14 [1,3,0,10,0,12,8,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32661 : Forces 15 137 14 [1,3,13,10,0,12,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39791 : Forces 15 137 16 [1,3,0,10,13,12,8,0,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39792 : Forces 15 137 16 [1,3,15,10,13,12,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step39793 : Forces 15 137 16 [1,3,0,10,13,12,8,15,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39794 : Forces 15 137 16 [1,3,0,10,13,12,8,0,6,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 12 35 ?_
  decide +kernel

theorem step37210 : Forces 15 137 15 [1,3,0,10,13,12,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39793⟩, True.intro⟩, True.intro⟩, step39794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32662 : Forces 15 137 14 [1,3,0,10,13,12,8,0,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37210
  decide +kernel

theorem step32663 : Forces 15 137 14 [1,3,0,10,0,12,8,13,6,11,0,9,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0x2d6b1629481c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step32664 : Forces 15 137 14 [1,3,0,10,0,12,8,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24583 : Forces 15 137 13 [1,3,0,10,0,12,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32661⟩, True.intro⟩, step32662⟩, True.intro⟩, True.intro⟩, step32663⟩, True.intro⟩, True.intro⟩, step32664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24584 : Forces 15 137 13 [1,3,0,10,0,0,8,12,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(460,p 0x1d396a1ab48b5a0aa639482c518828c2),(230,p 0x1d396a1ab48b5a09a239482c518828c2),(115,p 0xe96b50b5a499e314824418820c2),(1034,p 0xb5ac79629481c318818c2)] ?_
  decide +kernel

theorem step24585 : Forces 15 137 13 [1,3,0,10,0,0,8,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13765 : Forces 15 137 12 [1,3,0,10,0,0,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step24580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24581⟩, True.intro⟩, step24582⟩, step24583⟩, True.intro⟩, step24584⟩, True.intro⟩, True.intro⟩, step24585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13766 : Forces 15 137 12 [1,3,0,10,0,0,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72925ca41c99e39482c518828c2),(4,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step5964 : Forces 15 137 11 [1,3,0,10,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13761⟩, True.intro⟩, step13762⟩, step13763⟩, True.intro⟩, step13764⟩, True.intro⟩, step13765⟩, step13766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13767 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13768 : Forces 15 137 12 [1,3,11,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step24586 : Forces 15 137 13 [1,3,0,11,10,0,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24587 : Forces 15 137 13 [1,3,12,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32665 : Forces 15 137 14 [1,3,0,11,10,12,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32666 : Forces 15 137 14 [1,3,13,11,10,12,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32667 : Forces 15 137 14 [1,3,0,11,10,12,8,13,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32668 : Forces 15 137 14 [1,3,0,11,10,12,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32669 : Forces 15 137 14 [1,3,0,11,10,12,8,0,6,0,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step24588 : Forces 15 137 13 [1,3,0,11,10,12,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32667⟩, True.intro⟩, step32668⟩, step32669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32670 : Forces 15 137 14 [1,3,0,11,10,0,8,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32671 : Forces 15 137 14 [1,3,13,11,10,0,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32672 : Forces 15 137 14 [1,3,0,11,10,13,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step39795 : Forces 15 137 16 [1,3,0,11,10,0,8,12,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39796 : Forces 15 137 16 [1,3,15,11,10,0,8,12,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39797 : Forces 15 137 16 [1,3,0,11,10,15,8,12,6,13,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad02c518828c2),(834,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step39798 : Forces 15 137 16 [1,3,0,11,10,0,8,12,6,13,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37211 : Forces 15 137 15 [1,3,0,11,10,0,8,12,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39796⟩, True.intro⟩, True.intro⟩, step39797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32673 : Forces 15 137 14 [1,3,0,11,10,0,8,12,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37211
  decide +kernel

theorem step32674 : Forces 15 137 14 [1,3,0,11,10,0,8,12,6,0,13,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0xe9ca48b520528e4c831439882c518828c2),(1905,p 0x1529491e318a1c318818c2)] ?_
  decide +kernel

theorem step24589 : Forces 15 137 13 [1,3,0,11,10,0,8,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32671⟩, True.intro⟩, True.intro⟩, step32672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32673⟩, step32674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32675 : Forces 15 137 14 [1,3,0,11,10,0,8,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32676 : Forces 15 137 14 [1,3,13,11,10,0,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32677 : Forces 15 137 14 [1,3,0,11,10,13,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step32678 : Forces 15 137 14 [1,3,0,11,10,0,8,13,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32679 : Forces 15 137 14 [1,3,0,11,10,0,8,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24590 : Forces 15 137 13 [1,3,0,11,10,0,8,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32676⟩, True.intro⟩, True.intro⟩, step32677⟩, True.intro⟩, step32678⟩, True.intro⟩, True.intro⟩, step32679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24591 : Forces 15 137 13 [1,3,0,11,10,0,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step13769 : Forces 15 137 12 [1,3,0,11,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24587⟩, True.intro⟩, True.intro⟩, step24588⟩, True.intro⟩, step24589⟩, True.intro⟩, step24590⟩, step24591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24592 : Forces 15 137 13 [1,3,0,0,10,11,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24593 : Forces 15 137 13 [1,3,12,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32680 : Forces 15 137 14 [1,3,0,12,10,11,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32681 : Forces 15 137 14 [1,3,13,12,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32682 : Forces 15 137 14 [1,3,0,12,10,11,8,13,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32683 : Forces 15 137 14 [1,3,0,12,10,11,8,0,6,13,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32684 : Forces 15 137 14 [1,3,0,12,10,11,8,0,6,0,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step24594 : Forces 15 137 13 [1,3,0,12,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32682⟩, True.intro⟩, step32683⟩, step32684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24595 : Forces 15 137 13 [1,3,0,0,10,11,8,12,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step24596 : Forces 15 137 13 [1,3,0,0,10,11,8,0,6,12,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step24597 : Forces 15 137 13 [1,3,0,0,10,11,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step13770 : Forces 15 137 12 [1,3,0,0,10,11,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24593⟩, step24594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24595⟩, True.intro⟩, step24596⟩, step24597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13771 : Forces 15 137 12 [1,3,0,0,10,0,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step24598 : Forces 15 137 13 [1,3,0,0,10,0,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24599 : Forces 15 137 13 [1,3,12,0,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32685 : Forces 15 137 14 [1,3,0,12,10,0,8,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32686 : Forces 15 137 14 [1,3,13,12,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39799 : Forces 15 137 16 [1,3,0,12,10,13,8,0,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39800 : Forces 15 137 16 [1,3,15,12,10,13,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step39801 : Forces 15 137 16 [1,3,0,12,10,13,8,15,6,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39802 : Forces 15 137 16 [1,3,0,12,10,13,8,0,6,11,15,9,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step37212 : Forces 15 137 15 [1,3,0,12,10,13,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39801⟩, True.intro⟩, True.intro⟩, step39802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32687 : Forces 15 137 14 [1,3,0,12,10,13,8,0,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37212
  decide +kernel

theorem step32688 : Forces 15 137 14 [1,3,0,12,10,0,8,13,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0xe9cb50e5a45ad054931439882c518828c2),(1333,p 0xb5ac398c1c318818c2)] ?_
  decide +kernel

theorem step32689 : Forces 15 137 14 [1,3,0,12,10,0,8,0,6,11,13,9,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step24600 : Forces 15 137 13 [1,3,0,12,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32686⟩, True.intro⟩, True.intro⟩, step32687⟩, True.intro⟩, step32688⟩, True.intro⟩, True.intro⟩, step32689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24601 : Forces 15 137 13 [1,3,0,0,10,12,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step24602 : Forces 15 137 13 [1,3,0,0,10,0,8,12,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step24603 : Forces 15 137 13 [1,3,0,0,10,0,8,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13772 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step24598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24599⟩, step24600⟩, True.intro⟩, step24601⟩, True.intro⟩, step24602⟩, True.intro⟩, True.intro⟩, step24603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13773 : Forces 15 137 12 [1,3,0,0,10,0,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5965 : Forces 15 137 11 [1,3,0,0,10,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13768⟩, step13769⟩, True.intro⟩, step13770⟩, True.intro⟩, step13771⟩, True.intro⟩, step13772⟩, step13773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13774 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step13775 : Forces 15 137 12 [1,3,11,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step24604 : Forces 15 137 13 [1,3,0,11,0,10,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24605 : Forces 15 137 13 [1,3,12,11,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32690 : Forces 15 137 14 [1,3,0,11,12,10,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32691 : Forces 15 137 14 [1,3,13,11,12,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32692 : Forces 15 137 14 [1,3,0,11,12,10,8,13,6,0,0,9,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a40a51c528c34618830c2),(833,p 0x1d5ca524529024418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step32693 : Forces 15 137 14 [1,3,0,11,12,10,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32694 : Forces 15 137 14 [1,3,0,11,12,10,8,0,6,0,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step24606 : Forces 15 137 13 [1,3,0,11,12,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32692⟩, True.intro⟩, step32693⟩, step32694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24607 : Forces 15 137 13 [1,3,0,11,0,10,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24608 : Forces 15 137 13 [1,3,0,11,0,10,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24609 : Forces 15 137 13 [1,3,0,11,0,10,8,0,6,0,12,9,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13776 : Forces 15 137 12 [1,3,0,11,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24605⟩, True.intro⟩, step24606⟩, True.intro⟩, True.intro⟩, step24607⟩, True.intro⟩, step24608⟩, step24609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24610 : Forces 15 137 13 [1,3,0,0,11,10,8,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24611 : Forces 15 137 13 [1,3,12,0,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32695 : Forces 15 137 14 [1,3,0,12,11,10,8,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32696 : Forces 15 137 14 [1,3,13,12,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32697 : Forces 15 137 14 [1,3,0,12,11,10,8,13,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32698 : Forces 15 137 14 [1,3,0,12,11,10,8,0,6,13,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step32699 : Forces 15 137 14 [1,3,0,12,11,10,8,0,6,0,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step24612 : Forces 15 137 13 [1,3,0,12,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32697⟩, True.intro⟩, step32698⟩, step32699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24613 : Forces 15 137 13 [1,3,0,0,11,10,8,12,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24614 : Forces 15 137 13 [1,3,0,0,11,10,8,0,6,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24615 : Forces 15 137 13 [1,3,0,0,11,10,8,0,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step13777 : Forces 15 137 12 [1,3,0,0,11,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24611⟩, step24612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24613⟩, True.intro⟩, step24614⟩, step24615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13778 : Forces 15 137 12 [1,3,0,0,0,10,8,11,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(294,p 0x3ac96a48a520528e44d24418820c2),(882,p 0x1d5cb52452903cd24418820c2),(295,p 0x1d5ca52452903cd24318818c2),(588,p 0x1954a524529034b1c318818c2),(588,p 0x294a162108)] ?_
  decide +kernel

theorem step24616 : Forces 15 137 13 [1,3,0,0,0,10,8,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step24617 : Forces 15 137 13 [1,3,12,0,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32700 : Forces 15 137 14 [1,3,0,12,0,10,8,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32701 : Forces 15 137 14 [1,3,13,12,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39803 : Forces 15 137 16 [1,3,0,12,13,10,8,0,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39804 : Forces 15 137 16 [1,3,15,12,13,10,8,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step39805 : Forces 15 137 16 [1,3,0,12,13,10,8,15,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39806 : Forces 15 137 16 [1,3,0,12,13,10,8,0,6,11,15,9,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step37213 : Forces 15 137 15 [1,3,0,12,13,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39805⟩, True.intro⟩, True.intro⟩, step39806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32702 : Forces 15 137 14 [1,3,0,12,13,10,8,0,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37213
  decide +kernel

theorem step32703 : Forces 15 137 14 [1,3,0,12,0,10,8,13,6,11,0,9,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0x2d6b1629481c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step32704 : Forces 15 137 14 [1,3,0,12,0,10,8,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24618 : Forces 15 137 13 [1,3,0,12,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32701⟩, True.intro⟩, step32702⟩, True.intro⟩, True.intro⟩, step32703⟩, True.intro⟩, True.intro⟩, step32704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24619 : Forces 15 137 13 [1,3,0,0,12,10,8,0,6,11,0,9,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step24620 : Forces 15 137 13 [1,3,0,0,0,10,8,12,6,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24621 : Forces 15 137 13 [1,3,0,0,0,10,8,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step13779 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step24616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24617⟩, step24618⟩, step24619⟩, True.intro⟩, True.intro⟩, step24620⟩, True.intro⟩, True.intro⟩, step24621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13780 : Forces 15 137 12 [1,3,0,0,0,10,8,0,6,0,11,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9254941c4a0c3cd24418820c2),(834,p 0x325a924c941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step5966 : Forces 15 137 11 [1,3,0,0,0,10,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13775⟩, step13776⟩, step13777⟩, True.intro⟩, True.intro⟩, step13778⟩, True.intro⟩, step13779⟩, step13780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5967 : Forces 15 137 11 [1,3,0,0,0,0,8,10,6,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step5968 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,10,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step5969 : Forces 15 137 11 [1,3,0,0,0,0,8,0,6,0,10,9,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2534 : Forces 15 137 10 [1,3,0,0,0,0,8,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5963⟩, step5964⟩, step5965⟩, step5966⟩, True.intro⟩, step5967⟩, True.intro⟩, step5968⟩, step5969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2535 : Forces 15 137 10 [1,3,0,0,0,0,0,8,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c5245a9055344f34518828c2),(2,p 0x75d5cb52452904d13cd24418820c2),(2,p 0x3abaa529244f3491c318818c2)] ?_
  decide +kernel

theorem step2536 : Forces 15 137 10 [1,3,9,0,0,0,0,8,6,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3aeb25a922d482699e68a41852082902),(1,p 0x3acae529229482689a58841842082102),(2,p 0x657294a226962108),(3,p 0x657294a1a294a)] ?_
  decide +kernel

end Pure15L137
