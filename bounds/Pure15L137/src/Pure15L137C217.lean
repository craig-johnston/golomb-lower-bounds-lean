import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6298 : Forces 15 137 11 [1,3,0,0,0,0,8,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32b94839344f34518828c2),(2,p 0x1d2d6a2ea9283913cd24418820c2),(2,p 0x2d6b2a990838f3491c318818c2)] ?_
  decide +kernel

theorem step6299 : Forces 15 137 11 [1,3,10,0,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step14677 : Forces 15 137 12 [1,3,0,10,0,0,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c9a2394834518828c2),(2,p 0xe96b51754941c89e314824418820c2),(2,p 0x5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14678 : Forces 15 137 12 [1,3,11,10,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step14679 : Forces 15 137 12 [1,3,0,10,11,0,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step25992 : Forces 15 137 13 [1,3,0,10,0,11,8,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25993 : Forces 15 137 13 [1,3,12,10,0,11,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step25994 : Forces 15 137 13 [1,3,0,10,12,11,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step33564 : Forces 15 137 14 [1,3,0,10,0,11,8,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33565 : Forces 15 137 14 [1,3,13,10,0,11,8,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33566 : Forces 15 137 14 [1,3,0,10,13,11,8,12,0,6,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33567 : Forces 15 137 14 [1,3,0,10,0,11,8,12,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33568 : Forces 15 137 14 [1,3,0,10,0,11,8,12,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step25995 : Forces 15 137 13 [1,3,0,10,0,11,8,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33565⟩, True.intro⟩, step33566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33567⟩, True.intro⟩, step33568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33569 : Forces 15 137 14 [1,3,0,10,0,11,8,0,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33570 : Forces 15 137 14 [1,3,13,10,0,11,8,0,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33571 : Forces 15 137 14 [1,3,0,10,13,11,8,0,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40026 : Forces 15 137 16 [1,3,0,10,0,11,8,13,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40027 : Forces 15 137 16 [1,3,15,10,0,11,8,13,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step40028 : Forces 15 137 16 [1,3,0,10,15,11,8,13,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step40029 : Forces 15 137 16 [1,3,0,10,0,11,8,13,12,6,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37666 : Forces 15 137 15 [1,3,0,10,0,11,8,13,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40027⟩, True.intro⟩, step40028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33572 : Forces 15 137 14 [1,3,0,10,0,11,8,13,12,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37666
  decide +kernel

theorem step33573 : Forces 15 137 14 [1,3,0,10,0,11,8,0,12,6,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step25996 : Forces 15 137 13 [1,3,0,10,0,11,8,0,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33570⟩, True.intro⟩, step33571⟩, True.intro⟩, True.intro⟩, step33572⟩, True.intro⟩, True.intro⟩, step33573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25997 : Forces 15 137 13 [1,3,0,10,0,11,8,0,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14680 : Forces 15 137 12 [1,3,0,10,0,11,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25993⟩, True.intro⟩, step25994⟩, True.intro⟩, True.intro⟩, step25995⟩, step25996⟩, True.intro⟩, step25997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25998 : Forces 15 137 13 [1,3,0,10,0,0,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step25999 : Forces 15 137 13 [1,3,12,10,0,0,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26000 : Forces 15 137 13 [1,3,0,10,12,0,8,11,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33574 : Forces 15 137 14 [1,3,0,10,0,12,8,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33575 : Forces 15 137 14 [1,3,13,10,0,12,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33576 : Forces 15 137 14 [1,3,0,10,13,12,8,11,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33577 : Forces 15 137 14 [1,3,0,10,0,12,8,11,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33578 : Forces 15 137 14 [1,3,0,10,0,12,8,11,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step26001 : Forces 15 137 13 [1,3,0,10,0,12,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33575⟩, True.intro⟩, step33576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33577⟩, True.intro⟩, step33578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33579 : Forces 15 137 14 [1,3,0,10,0,0,8,11,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step33580 : Forces 15 137 14 [1,3,13,10,0,0,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33581 : Forces 15 137 14 [1,3,0,10,13,0,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step33582 : Forces 15 137 14 [1,3,0,10,0,13,8,11,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692239482c518828c2),(477,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step33583 : Forces 15 137 14 [1,3,0,10,0,0,8,11,12,6,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step26002 : Forces 15 137 13 [1,3,0,10,0,0,8,11,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33580⟩, True.intro⟩, step33581⟩, step33582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26003 : Forces 15 137 13 [1,3,0,10,0,0,8,11,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14681 : Forces 15 137 12 [1,3,0,10,0,0,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step25998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25999⟩, True.intro⟩, step26000⟩, step26001⟩, True.intro⟩, True.intro⟩, step26002⟩, True.intro⟩, step26003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26004 : Forces 15 137 13 [1,3,0,10,0,0,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26005 : Forces 15 137 13 [1,3,12,10,0,0,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26006 : Forces 15 137 13 [1,3,0,10,12,0,8,0,11,6,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d431692a520e4c731439882c518828c2),(1,p 0x10840631818c6),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33584 : Forces 15 137 14 [1,3,0,10,0,12,8,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33585 : Forces 15 137 14 [1,3,13,10,0,12,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33586 : Forces 15 137 14 [1,3,0,10,13,12,8,0,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50c5a4a948389418420a2c518828c2),(477,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40030 : Forces 15 137 16 [1,3,0,10,0,12,8,13,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40031 : Forces 15 137 16 [1,3,15,10,0,12,8,13,11,6,0,9,5,2] [] Required := by
  refine priced 9998 [(952,p 0x3a72d42d691e3148),(1429,p 0xb5ac294a),(3809,p 0x294a)] ?_
  decide +kernel

theorem step40032 : Forces 15 137 16 [1,3,0,10,15,12,8,13,11,6,0,9,5,2] [] Required := by
  refine priced 10000 [(1000,p 0x74e5a862d22c518828c2),(333,p 0x1c318818c2)] ?_
  decide +kernel

theorem step40033 : Forces 15 137 16 [1,3,0,10,0,12,8,13,11,6,15,9,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step37667 : Forces 15 137 15 [1,3,0,10,0,12,8,13,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step40030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40031⟩, True.intro⟩, step40032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33587 : Forces 15 137 14 [1,3,0,10,0,12,8,13,11,6,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37667
  decide +kernel

theorem step33588 : Forces 15 137 14 [1,3,0,10,0,12,8,0,11,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26007 : Forces 15 137 13 [1,3,0,10,0,12,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33585⟩, True.intro⟩, step33586⟩, True.intro⟩, True.intro⟩, step33587⟩, True.intro⟩, True.intro⟩, step33588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33589 : Forces 15 137 14 [1,3,0,10,0,0,8,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step33590 : Forces 15 137 14 [1,3,13,10,0,0,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33591 : Forces 15 137 14 [1,3,0,10,13,0,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step33592 : Forces 15 137 14 [1,3,0,10,0,13,8,12,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692239482c518828c2),(477,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step33593 : Forces 15 137 14 [1,3,0,10,0,0,8,12,11,6,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step26008 : Forces 15 137 13 [1,3,0,10,0,0,8,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33590⟩, True.intro⟩, step33591⟩, step33592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26009 : Forces 15 137 13 [1,3,0,10,0,0,8,0,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14682 : Forces 15 137 12 [1,3,0,10,0,0,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26005⟩, True.intro⟩, step26006⟩, step26007⟩, True.intro⟩, step26008⟩, True.intro⟩, True.intro⟩, step26009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14683 : Forces 15 137 12 [1,3,0,10,0,0,8,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c9a2394834518828c2),(2,p 0x1754941c89e314824418820c2),(2,p 0x55321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6300 : Forces 15 137 11 [1,3,0,10,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14678⟩, True.intro⟩, step14679⟩, step14680⟩, True.intro⟩, step14681⟩, step14682⟩, True.intro⟩, step14683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6301 : Forces 15 137 11 [1,3,0,0,10,0,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14684 : Forces 15 137 12 [1,3,0,0,0,10,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step14685 : Forces 15 137 12 [1,3,11,0,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step26010 : Forces 15 137 13 [1,3,0,11,0,10,8,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26011 : Forces 15 137 13 [1,3,12,11,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26012 : Forces 15 137 13 [1,3,0,11,12,10,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(370,p 0x3a72d47572907148309414420834618830c2),(186,p 0x1d396a32a948389418420a34618830c2),(370,p 0x1d396a2ea948389418420a2c518828c2),(185,p 0x264210)] ?_
  decide +kernel

theorem step33594 : Forces 15 137 14 [1,3,0,11,0,10,8,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33595 : Forces 15 137 14 [1,3,13,11,0,10,8,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33596 : Forces 15 137 14 [1,3,0,11,13,10,8,12,0,6,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33597 : Forces 15 137 14 [1,3,0,11,0,10,8,12,13,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692239482c518828c2),(477,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step33598 : Forces 15 137 14 [1,3,0,11,0,10,8,12,0,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step26013 : Forces 15 137 13 [1,3,0,11,0,10,8,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33595⟩, True.intro⟩, step33596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33597⟩, True.intro⟩, step33598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26014 : Forces 15 137 13 [1,3,0,11,0,10,8,0,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step26015 : Forces 15 137 13 [1,3,0,11,0,10,8,0,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step14686 : Forces 15 137 12 [1,3,0,11,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26011⟩, True.intro⟩, step26012⟩, True.intro⟩, True.intro⟩, step26013⟩, step26014⟩, True.intro⟩, step26015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14687 : Forces 15 137 12 [1,3,0,0,11,10,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a8caa520e290610828f2c518828c2),(476,p 0x74e5a8caa520e250610828f2c518828c2),(477,p 0x2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step26016 : Forces 15 137 13 [1,3,0,0,0,10,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26017 : Forces 15 137 13 [1,3,12,0,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33599 : Forces 15 137 14 [1,3,0,12,0,10,8,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33600 : Forces 15 137 14 [1,3,13,12,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33601 : Forces 15 137 14 [1,3,0,12,13,10,8,11,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33602 : Forces 15 137 14 [1,3,0,12,0,10,8,11,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33603 : Forces 15 137 14 [1,3,0,12,0,10,8,11,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step26018 : Forces 15 137 13 [1,3,0,12,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33600⟩, True.intro⟩, step33601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33602⟩, True.intro⟩, step33603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26019 : Forces 15 137 13 [1,3,0,0,12,10,8,11,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a325a50292714930f2c518828c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(477,p 0x2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step26020 : Forces 15 137 13 [1,3,0,0,0,10,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step26021 : Forces 15 137 13 [1,3,0,0,0,10,8,11,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step14688 : Forces 15 137 12 [1,3,0,0,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26017⟩, step26018⟩, step26019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26020⟩, True.intro⟩, step26021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26022 : Forces 15 137 13 [1,3,0,0,0,10,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step26023 : Forces 15 137 13 [1,3,12,0,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33604 : Forces 15 137 14 [1,3,0,12,0,10,8,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33605 : Forces 15 137 14 [1,3,13,12,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33606 : Forces 15 137 14 [1,3,0,12,13,10,8,0,11,6,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0xe9cb50c5a4a948389418420a2c518828c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step33607 : Forces 15 137 14 [1,3,0,12,0,10,8,13,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692239482c518828c2),(477,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step33608 : Forces 15 137 14 [1,3,0,12,0,10,8,0,11,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26024 : Forces 15 137 13 [1,3,0,12,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33605⟩, True.intro⟩, step33606⟩, True.intro⟩, True.intro⟩, step33607⟩, True.intro⟩, True.intro⟩, step33608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26025 : Forces 15 137 13 [1,3,0,0,12,10,8,0,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e290610828f2c518828c2),(477,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step26026 : Forces 15 137 13 [1,3,0,0,0,10,8,12,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad044f2c518828c2),(834,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step26027 : Forces 15 137 13 [1,3,0,0,0,10,8,0,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step14689 : Forces 15 137 12 [1,3,0,0,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26023⟩, step26024⟩, step26025⟩, True.intro⟩, True.intro⟩, step26026⟩, True.intro⟩, True.intro⟩, step26027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14690 : Forces 15 137 12 [1,3,0,0,0,10,8,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c4a0c44f34518828c2),(2,p 0x1754941c420c3cd24418820c2),(2,p 0xaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step6302 : Forces 15 137 11 [1,3,0,0,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14685⟩, step14686⟩, step14687⟩, True.intro⟩, True.intro⟩, step14688⟩, step14689⟩, True.intro⟩, step14690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14691 : Forces 15 137 12 [1,3,0,0,0,0,8,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d2814939344f34518828c2),(2,p 0xe96b51729281293913cd24418820c2),(2,p 0xb5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step14692 : Forces 15 137 12 [1,3,11,0,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step26028 : Forces 15 137 13 [1,3,0,11,0,0,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26029 : Forces 15 137 13 [1,3,12,11,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26030 : Forces 15 137 13 [1,3,0,11,12,0,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33609 : Forces 15 137 14 [1,3,0,11,0,12,8,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33610 : Forces 15 137 14 [1,3,13,11,0,12,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33611 : Forces 15 137 14 [1,3,0,11,13,12,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33612 : Forces 15 137 14 [1,3,0,11,0,12,8,10,13,6,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692239482c518828c2),(477,p 0xb5ac294a1c318818c2)] ?_
  decide +kernel

theorem step33613 : Forces 15 137 14 [1,3,0,11,0,12,8,10,0,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step26031 : Forces 15 137 13 [1,3,0,11,0,12,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33610⟩, True.intro⟩, step33611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33612⟩, True.intro⟩, step33613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26032 : Forces 15 137 13 [1,3,0,11,0,0,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26033 : Forces 15 137 13 [1,3,0,11,0,0,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step14693 : Forces 15 137 12 [1,3,0,11,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26029⟩, True.intro⟩, step26030⟩, step26031⟩, True.intro⟩, True.intro⟩, step26032⟩, True.intro⟩, step26033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26034 : Forces 15 137 13 [1,3,0,0,11,0,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26035 : Forces 15 137 13 [1,3,12,0,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step26036 : Forces 15 137 13 [1,3,0,12,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step26037 : Forces 15 137 13 [1,3,0,0,11,12,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a325a50292714930f2c518828c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(477,p 0x2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step26038 : Forces 15 137 13 [1,3,0,0,11,0,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26039 : Forces 15 137 13 [1,3,0,0,11,0,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step14694 : Forces 15 137 12 [1,3,0,0,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26035⟩, step26036⟩, True.intro⟩, step26037⟩, True.intro⟩, True.intro⟩, step26038⟩, True.intro⟩, step26039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26040 : Forces 15 137 13 [1,3,0,0,0,11,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step26041 : Forces 15 137 13 [1,3,12,0,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step33614 : Forces 15 137 14 [1,3,0,12,0,11,8,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33615 : Forces 15 137 14 [1,3,13,12,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step33616 : Forces 15 137 14 [1,3,0,12,13,11,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33617 : Forces 15 137 14 [1,3,0,12,0,11,8,10,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33618 : Forces 15 137 14 [1,3,0,12,0,11,8,10,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 10 14 29 ?_
  decide +kernel

theorem step26042 : Forces 15 137 13 [1,3,0,12,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step33614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33615⟩, True.intro⟩, step33616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33617⟩, True.intro⟩, step33618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26043 : Forces 15 137 13 [1,3,0,0,12,11,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a325a50292714930f2c518828c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(477,p 0x2d6b1494891c318818c2)] ?_
  decide +kernel

theorem step26044 : Forces 15 137 13 [1,3,0,0,0,11,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26045 : Forces 15 137 13 [1,3,0,0,0,11,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step14695 : Forces 15 137 12 [1,3,0,0,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step26040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26041⟩, step26042⟩, step26043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26044⟩, True.intro⟩, step26045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14696 : Forces 15 137 12 [1,3,0,0,0,0,8,10,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3a72d4316916b41544f2c518828c2),(834,p 0x16b58f2c91c318818c2)] ?_
  decide +kernel

theorem step14697 : Forces 15 137 12 [1,3,0,0,0,0,8,10,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d2814939344f34518828c2),(2,p 0x1729281293913cd24418820c2),(2,p 0xa92940f3491c318818c2)] ?_
  decide +kernel

theorem step6303 : Forces 15 137 11 [1,3,0,0,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step14691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14692⟩, step14693⟩, step14694⟩, step14695⟩, True.intro⟩, True.intro⟩, step14696⟩, True.intro⟩, step14697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6304 : Forces 15 137 11 [1,3,0,0,0,0,8,0,10,6,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step6305 : Forces 15 137 11 [1,3,0,0,0,0,8,0,0,6,10,9,5,2] [] Required := by
  refine collision 9 11 11 14 16 ?_
  decide +kernel

theorem step2606 : Forces 15 137 10 [1,3,0,0,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step6298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6299⟩, step6300⟩, step6301⟩, step6302⟩, True.intro⟩, step6303⟩, step6304⟩, True.intro⟩, step6305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2607 : Forces 15 137 10 [1,3,0,0,0,0,0,8,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a325a5055344f34518828c2),(2,p 0x75d2d6a2e52504d13cd24418820c2),(2,p 0x1d2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2608 : Forces 15 137 10 [1,3,9,0,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x3ae9cb5172d282a9a268c41852082902),(270,p 0x3ac96b51529282289a58841842082102),(541,p 0x3ab96b51525282279a2108)] ?_
  decide +kernel

end Pure15L137
