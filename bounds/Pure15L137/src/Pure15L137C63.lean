import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4434 : Forces 15 137 11 [1,3,0,6,0,9,8,0,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e250622394834518828c2),(2,p 0x3aeaebaa4a0e21061e314824418820c2),(2,p 0x7575554c841c314a1c318818c2)] ?_
  decide +kernel

theorem step4435 : Forces 15 137 11 [1,3,10,6,0,9,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d65729071283111ca40c51852882942),(2,p 0x3aeaebaa4a0e21061e3148),(2,p 0x7575554c841c314a)] ?_
  decide +kernel

theorem step4436 : Forces 15 137 11 [1,3,0,6,10,9,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x1d75d7572907148309414420834618830c2),(164,p 0xebaeb2b948389418420a34518828c2),(164,p 0x75d7595ca41c4a0c34518828c2),(164,p 0x75d75754a41c4a0c2c518828c2),(109,p 0x75d65754a41c4a0c2c518828c2),(55,p 0x75d65754a41c4a0c24418820c2),(328,p 0x75d5d554941c420c24418820c2),(163,p 0xc630aa64210)] ?_
  decide +kernel

theorem step4437 : Forces 15 137 11 [1,3,0,6,0,9,8,10,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step9686 : Forces 15 137 12 [1,3,0,6,0,9,8,0,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9687 : Forces 15 137 12 [1,3,11,6,0,9,8,0,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step9688 : Forces 15 137 12 [1,3,0,6,11,9,8,0,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step9689 : Forces 15 137 12 [1,3,0,6,0,9,8,11,10,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3aeae5a9229481e394824418820c2)] ?_
  decide +kernel

theorem step18622 : Forces 15 137 13 [1,3,0,6,0,9,8,0,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18623 : Forces 15 137 13 [1,3,12,6,0,9,8,0,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step18624 : Forces 15 137 13 [1,3,0,6,12,9,8,0,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step18625 : Forces 15 137 13 [1,3,0,6,0,9,8,12,10,11,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xeba62d42d691e39482c418820c2),(1,p 0xeba5ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step18626 : Forces 15 137 13 [1,3,0,6,0,9,8,0,10,11,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18627 : Forces 15 137 13 [1,3,0,6,0,9,8,0,10,11,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step9690 : Forces 15 137 12 [1,3,0,6,0,9,8,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step18622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18623⟩, True.intro⟩, step18624⟩, True.intro⟩, True.intro⟩, step18625⟩, True.intro⟩, True.intro⟩, step18626⟩, step18627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9691 : Forces 15 137 12 [1,3,0,6,0,9,8,0,10,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18628 : Forces 15 137 13 [1,3,0,6,0,9,8,0,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18629 : Forces 15 137 13 [1,3,12,6,0,9,8,0,10,0,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18630 : Forces 15 137 13 [1,3,0,6,12,9,8,0,10,0,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step18631 : Forces 15 137 13 [1,3,0,6,0,9,8,12,10,0,0,11,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step29142 : Forces 15 137 14 [1,3,0,6,0,9,8,0,10,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29143 : Forces 15 137 14 [1,3,13,6,0,9,8,0,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29144 : Forces 15 137 14 [1,3,0,6,13,9,8,0,10,12,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step29145 : Forces 15 137 14 [1,3,0,6,0,9,8,13,10,12,0,11,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a72d42d692239482c518828c2),(476,p 0x3a62d42d691e394824418820c2),(477,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step29146 : Forces 15 137 14 [1,3,0,6,0,9,8,0,10,12,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18632 : Forces 15 137 13 [1,3,0,6,0,9,8,0,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step29142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29143⟩, True.intro⟩, step29144⟩, True.intro⟩, True.intro⟩, step29145⟩, True.intro⟩, True.intro⟩, step29146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18633 : Forces 15 137 13 [1,3,0,6,0,9,8,0,10,0,12,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9692 : Forces 15 137 12 [1,3,0,6,0,9,8,0,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step18628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18629⟩, True.intro⟩, step18630⟩, True.intro⟩, True.intro⟩, step18631⟩, True.intro⟩, step18632⟩, step18633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4438 : Forces 15 137 11 [1,3,0,6,0,9,8,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9687⟩, True.intro⟩, step9688⟩, True.intro⟩, True.intro⟩, step9689⟩, True.intro⟩, step9690⟩, step9691⟩, step9692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9693 : Forces 15 137 12 [1,3,0,6,0,9,8,0,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9694 : Forces 15 137 12 [1,3,11,6,0,9,8,0,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step9695 : Forces 15 137 12 [1,3,0,6,11,9,8,0,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step18634 : Forces 15 137 13 [1,3,0,6,0,9,8,11,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step18635 : Forces 15 137 13 [1,3,12,6,0,9,8,11,0,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51525281a2948)] ?_
  decide +kernel

theorem step18636 : Forces 15 137 13 [1,3,0,6,12,9,8,11,0,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c34518828c2),(2,p 0xeba5ad45ca4a04a4e24418820c2),(2,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step18637 : Forces 15 137 13 [1,3,0,6,0,9,8,11,12,10,0,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xeba62d42d691e39482c418820c2)] ?_
  decide +kernel

theorem step18638 : Forces 15 137 13 [1,3,0,6,0,9,8,11,0,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731464b4a0524e252622394834518828c2),(1,p 0x1d398b2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step18639 : Forces 15 137 13 [1,3,0,6,0,9,8,11,0,10,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step9696 : Forces 15 137 12 [1,3,0,6,0,9,8,11,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18635⟩, True.intro⟩, step18636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18637⟩, True.intro⟩, step18638⟩, step18639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18640 : Forces 15 137 13 [1,3,0,6,0,9,8,0,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18641 : Forces 15 137 13 [1,3,12,6,0,9,8,0,11,10,0,0,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step18642 : Forces 15 137 13 [1,3,0,6,12,9,8,0,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step18643 : Forces 15 137 13 [1,3,0,6,0,9,8,12,11,10,0,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xeba62d42d691e39482c418820c2)] ?_
  decide +kernel

theorem step18644 : Forces 15 137 13 [1,3,0,6,0,9,8,0,11,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18645 : Forces 15 137 13 [1,3,0,6,0,9,8,0,11,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step9697 : Forces 15 137 12 [1,3,0,6,0,9,8,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18641⟩, True.intro⟩, step18642⟩, True.intro⟩, True.intro⟩, step18643⟩, True.intro⟩, True.intro⟩, step18644⟩, step18645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9698 : Forces 15 137 12 [1,3,0,6,0,9,8,0,0,10,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628cae520e250622394834518828c2),(1,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18646 : Forces 15 137 13 [1,3,0,6,0,9,8,0,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18647 : Forces 15 137 13 [1,3,12,6,0,9,8,0,0,10,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18648 : Forces 15 137 13 [1,3,0,6,12,9,8,0,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step18649 : Forces 15 137 13 [1,3,0,6,0,9,8,12,0,10,0,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c518828c2),(666,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step29147 : Forces 15 137 14 [1,3,0,6,0,9,8,0,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29148 : Forces 15 137 14 [1,3,13,6,0,9,8,0,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29149 : Forces 15 137 14 [1,3,0,6,13,9,8,0,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step35658 : Forces 15 137 15 [1,3,0,6,0,9,8,13,12,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35659 : Forces 15 137 15 [1,3,14,6,0,9,8,13,12,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35660 : Forces 15 137 15 [1,3,0,6,14,9,8,13,12,10,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a45ad034618830c2),(370,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step35661 : Forces 15 137 15 [1,3,0,6,0,9,8,13,12,10,14,11,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step29150 : Forces 15 137 14 [1,3,0,6,0,9,8,13,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step35658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35659⟩, True.intro⟩, step35660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29151 : Forces 15 137 14 [1,3,0,6,0,9,8,0,12,10,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18650 : Forces 15 137 13 [1,3,0,6,0,9,8,0,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step29147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29148⟩, True.intro⟩, step29149⟩, True.intro⟩, True.intro⟩, step29150⟩, True.intro⟩, True.intro⟩, step29151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18651 : Forces 15 137 13 [1,3,0,6,0,9,8,0,0,10,12,11,5,2] [] Required := by
  refine priced 10003 [(164,p 0xeae520e290626414834618830c2),(164,p 0xcae520e250622394834518828c2),(164,p 0xcae520e25061e394834518828c2),(273,p 0xbaa520e25061e39482c518828c2),(55,p 0xbaa520e25061e394824418820c2),(328,p 0xaaa4a0e21061a314824418820c2),(163,p 0x264210)] ?_
  decide +kernel

theorem step9699 : Forces 15 137 12 [1,3,0,6,0,9,8,0,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step18646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18647⟩, True.intro⟩, step18648⟩, True.intro⟩, True.intro⟩, step18649⟩, step18650⟩, True.intro⟩, step18651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4439 : Forces 15 137 11 [1,3,0,6,0,9,8,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9694⟩, True.intro⟩, step9695⟩, True.intro⟩, True.intro⟩, step9696⟩, step9697⟩, True.intro⟩, step9698⟩, step9699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4440 : Forces 15 137 11 [1,3,0,6,0,9,8,0,0,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e250622394834518828c2),(1,p 0x1d398b2ebaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4441 : Forces 15 137 11 [1,3,0,6,0,9,8,0,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step2196 : Forces 15 137 10 [1,3,0,6,0,9,8,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4435⟩, True.intro⟩, step4436⟩, True.intro⟩, True.intro⟩, step4437⟩, step4438⟩, step4439⟩, step4440⟩, step4441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2197 : Forces 15 137 10 [1,3,0,6,0,0,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3aebab94940a49c9a239482c518828c2),(1,p 0x3aeb2b94940a49c99e31482c418820c2)] ?_
  decide +kernel

theorem step4442 : Forces 15 137 11 [1,3,0,6,0,0,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step4443 : Forces 15 137 11 [1,3,10,6,0,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4d11ca40c51852882942),(2,p 0x3aeae5a9254941c89e3148),(2,p 0xeaea94a49321071e314a)] ?_
  decide +kernel

theorem step4444 : Forces 15 137 11 [1,3,0,6,10,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d75931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step9700 : Forces 15 137 12 [1,3,0,6,0,10,8,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9701 : Forces 15 137 12 [1,3,11,6,0,10,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(37,p 0xebae9ca4972d0716831524a41051872883942),(224,p 0xebae9ca49729071483111ca40e51872883942),(1061,p 0x1d7572d492a4a0e21061e3148),(168,p 0x3abaa52924c841c314a)] ?_
  decide +kernel

theorem step9702 : Forces 15 137 12 [1,3,0,6,11,10,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10005 [(400,p 0xebae9ca4992d0714830a4144a083c718838c2),(267,p 0xebae9aa495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step9703 : Forces 15 137 12 [1,3,0,6,0,10,8,11,9,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3aeae5a9229481e394824418820c2)] ?_
  decide +kernel

theorem step18652 : Forces 15 137 13 [1,3,0,6,0,10,8,0,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18653 : Forces 15 137 13 [1,3,12,6,0,10,8,0,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step18654 : Forces 15 137 13 [1,3,0,6,12,10,8,0,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step18655 : Forces 15 137 13 [1,3,0,6,0,10,8,12,9,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step18656 : Forces 15 137 13 [1,3,0,6,0,10,8,0,9,11,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step29152 : Forces 15 137 14 [1,3,0,6,0,10,8,0,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29153 : Forces 15 137 14 [1,3,13,6,0,10,8,0,9,11,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29154 : Forces 15 137 14 [1,3,0,6,13,10,8,0,9,11,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step29155 : Forces 15 137 14 [1,3,0,6,0,10,8,13,9,11,0,12,5,2] [] Required := by
  refine priced 7 [(1,p 0x3a62d42d691e39482c418820c2)] ?_
  decide +kernel

theorem step29156 : Forces 15 137 14 [1,3,0,6,0,10,8,0,9,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18657 : Forces 15 137 13 [1,3,0,6,0,10,8,0,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step29152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29153⟩, True.intro⟩, step29154⟩, True.intro⟩, True.intro⟩, step29155⟩, True.intro⟩, True.intro⟩, step29156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9704 : Forces 15 137 12 [1,3,0,6,0,10,8,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step18652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18653⟩, True.intro⟩, step18654⟩, True.intro⟩, True.intro⟩, step18655⟩, True.intro⟩, True.intro⟩, step18656⟩, step18657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9705 : Forces 15 137 12 [1,3,0,6,0,10,8,0,9,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9706 : Forces 15 137 12 [1,3,0,6,0,10,8,0,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step4445 : Forces 15 137 11 [1,3,0,6,0,10,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9701⟩, True.intro⟩, step9702⟩, True.intro⟩, True.intro⟩, step9703⟩, True.intro⟩, step9704⟩, step9705⟩, step9706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9707 : Forces 15 137 12 [1,3,0,6,0,0,8,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c9a2394834518828c2),(2,p 0xebab96a48a52089e314824418820c2),(2,p 0x1d5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step9708 : Forces 15 137 12 [1,3,11,6,0,0,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4d11ca40c51852882942),(2,p 0xebab96a48a52089e3148),(2,p 0x1d5d529491e314a)] ?_
  decide +kernel

theorem step9709 : Forces 15 137 12 [1,3,0,6,11,0,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xebae98a48b520528e4c8314398834518828c2),(257,p 0xebab96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step9710 : Forces 15 137 12 [1,3,0,6,0,11,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step9711 : Forces 15 137 12 [1,3,0,6,0,0,8,10,9,11,0,0,5,2] [] Required := by
  refine priced 10001 [(316,p 0x75d396a18b48b5a09a239482c518828c2),(316,p 0x3ae9ab50b5a499e39482c518828c2),(526,p 0x3ae98b50b5a499e39482c418820c2),(105,p 0x1d64b5a889a294824418820c2)] ?_
  decide +kernel

theorem step9712 : Forces 15 137 12 [1,3,0,6,0,0,8,10,9,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a40a51c9a2394834518828c2),(1,p 0x74e62cb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step9713 : Forces 15 137 12 [1,3,0,6,0,0,8,10,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4446 : Forces 15 137 11 [1,3,0,6,0,0,8,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9708⟩, True.intro⟩, step9709⟩, step9710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9711⟩, step9712⟩, step9713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9714 : Forces 15 137 12 [1,3,0,6,0,0,8,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9715 : Forces 15 137 12 [1,3,11,6,0,0,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 10004 [(380,p 0xeba72d439692e5a0e55120a40e51872883942),(126,p 0xeb25ad44c841c7962948),(1519,p 0xeae5ad44c841c7962948),(127,p 0x3ab96b5084207962948)] ?_
  decide +kernel

theorem step9716 : Forces 15 137 12 [1,3,0,6,11,0,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 10003 [(208,p 0xeba72d435692e520e549314398834518828c2),(417,p 0xeba72d431692e520e4c8314398834518828c2),(417,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step9717 : Forces 15 137 12 [1,3,0,6,0,11,8,0,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step9718 : Forces 15 137 12 [1,3,0,6,0,0,8,11,9,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step9719 : Forces 15 137 12 [1,3,0,6,0,0,8,0,9,10,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125ca41c9a2394834518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step18658 : Forces 15 137 13 [1,3,0,6,0,0,8,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step18659 : Forces 15 137 13 [1,3,12,6,0,0,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18660 : Forces 15 137 13 [1,3,0,6,12,0,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29157 : Forces 15 137 14 [1,3,0,6,0,12,8,0,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29158 : Forces 15 137 14 [1,3,13,6,0,12,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29159 : Forces 15 137 14 [1,3,0,6,13,12,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35662 : Forces 15 137 15 [1,3,0,6,0,12,8,13,9,10,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35663 : Forces 15 137 15 [1,3,14,6,0,12,8,13,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35664 : Forces 15 137 15 [1,3,0,6,14,12,8,13,9,10,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step35665 : Forces 15 137 15 [1,3,0,6,0,12,8,13,9,10,14,11,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step29160 : Forces 15 137 14 [1,3,0,6,0,12,8,13,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step35662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35663⟩, True.intro⟩, step35664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29161 : Forces 15 137 14 [1,3,0,6,0,12,8,0,9,10,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18661 : Forces 15 137 13 [1,3,0,6,0,12,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step29157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29158⟩, True.intro⟩, step29159⟩, True.intro⟩, True.intro⟩, step29160⟩, True.intro⟩, True.intro⟩, step29161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29162 : Forces 15 137 14 [1,3,0,6,0,0,8,12,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29163 : Forces 15 137 14 [1,3,13,6,0,0,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29164 : Forces 15 137 14 [1,3,0,6,13,0,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29165 : Forces 15 137 14 [1,3,0,6,0,13,8,12,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29166 : Forces 15 137 14 [1,3,0,6,0,0,8,12,9,10,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step18662 : Forces 15 137 13 [1,3,0,6,0,0,8,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step29162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29163⟩, True.intro⟩, step29164⟩, step29165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18663 : Forces 15 137 13 [1,3,0,6,0,0,8,0,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9720 : Forces 15 137 12 [1,3,0,6,0,0,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step18658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18659⟩, True.intro⟩, step18660⟩, step18661⟩, True.intro⟩, step18662⟩, True.intro⟩, True.intro⟩, step18663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4447 : Forces 15 137 11 [1,3,0,6,0,0,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9715⟩, True.intro⟩, step9716⟩, step9717⟩, True.intro⟩, step9718⟩, True.intro⟩, True.intro⟩, step9719⟩, step9720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4448 : Forces 15 137 11 [1,3,0,6,0,0,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925ca41c9a2394834518828c2),(1,p 0x1d398b2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step9721 : Forces 15 137 12 [1,3,0,6,0,0,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9722 : Forces 15 137 12 [1,3,11,6,0,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9723 : Forces 15 137 12 [1,3,0,6,11,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step18664 : Forces 15 137 13 [1,3,0,6,0,11,8,0,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18665 : Forces 15 137 13 [1,3,12,6,0,11,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18666 : Forces 15 137 13 [1,3,0,6,12,11,8,0,9,0,0,10,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step18667 : Forces 15 137 13 [1,3,0,6,0,11,8,12,9,0,0,10,5,2] [] Required := by
  refine priced 7 [(1,p 0x1d64b524529029471e39482c418820c2)] ?_
  decide +kernel

theorem step29167 : Forces 15 137 14 [1,3,0,6,0,11,8,0,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29168 : Forces 15 137 14 [1,3,13,6,0,11,8,0,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29169 : Forces 15 137 14 [1,3,0,6,13,11,8,0,9,12,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step29170 : Forces 15 137 14 [1,3,0,6,0,11,8,13,9,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29171 : Forces 15 137 14 [1,3,0,6,0,11,8,0,9,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18668 : Forces 15 137 13 [1,3,0,6,0,11,8,0,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step29167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29168⟩, True.intro⟩, step29169⟩, True.intro⟩, True.intro⟩, step29170⟩, True.intro⟩, True.intro⟩, step29171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18669 : Forces 15 137 13 [1,3,0,6,0,11,8,0,9,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9724 : Forces 15 137 12 [1,3,0,6,0,11,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18665⟩, True.intro⟩, step18666⟩, True.intro⟩, True.intro⟩, step18667⟩, True.intro⟩, step18668⟩, step18669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18670 : Forces 15 137 13 [1,3,0,6,0,0,8,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step18671 : Forces 15 137 13 [1,3,12,6,0,0,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18672 : Forces 15 137 13 [1,3,0,6,12,0,8,11,9,0,0,10,5,2] [] Required := by
  refine priced 10002 [(131,p 0x3ae9ca48c5205a8e549314498834618830c2),(327,p 0x3ae98a48b520528e4c831439882c518828c2),(522,p 0x3ac96a48a520528e4c731439882c518828c2),(131,p 0x1d5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step18673 : Forces 15 137 13 [1,3,0,6,0,12,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step29172 : Forces 15 137 14 [1,3,0,6,0,0,8,11,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29173 : Forces 15 137 14 [1,3,13,6,0,0,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29174 : Forces 15 137 14 [1,3,0,6,13,0,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step29175 : Forces 15 137 14 [1,3,0,6,0,13,8,11,9,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29176 : Forces 15 137 14 [1,3,0,6,0,0,8,11,9,12,13,10,5,2] [] Required := by
  refine collision 6 9 10 13 28 ?_
  decide +kernel

theorem step18674 : Forces 15 137 13 [1,3,0,6,0,0,8,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step29172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29173⟩, True.intro⟩, step29174⟩, step29175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18675 : Forces 15 137 13 [1,3,0,6,0,0,8,11,9,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a40a51c9a2394834518828c2),(1,p 0xb96a48a52089e314824418820c2)] ?_
  decide +kernel

theorem step9725 : Forces 15 137 12 [1,3,0,6,0,0,8,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18671⟩, True.intro⟩, step18672⟩, step18673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18674⟩, step18675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18676 : Forces 15 137 13 [1,3,0,6,0,0,8,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step18677 : Forces 15 137 13 [1,3,12,6,0,0,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18678 : Forces 15 137 13 [1,3,0,6,12,0,8,0,9,11,0,10,5,2] [] Required := by
  refine priced 9997 [(112,p 0x3a72d439692e520e549314418834618830c2),(562,p 0x3a72d431692e520e4c8314398834518828c2),(337,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18679 : Forces 15 137 13 [1,3,0,6,0,12,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step18680 : Forces 15 137 13 [1,3,0,6,0,0,8,12,9,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step18681 : Forces 15 137 13 [1,3,0,6,0,0,8,0,9,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9726 : Forces 15 137 12 [1,3,0,6,0,0,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step18676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18677⟩, True.intro⟩, step18678⟩, step18679⟩, True.intro⟩, step18680⟩, True.intro⟩, True.intro⟩, step18681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9727 : Forces 15 137 12 [1,3,0,6,0,0,8,0,9,0,11,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a62925ca41c9a2394834518828c2),(1,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step4449 : Forces 15 137 11 [1,3,0,6,0,0,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9722⟩, True.intro⟩, step9723⟩, step9724⟩, True.intro⟩, step9725⟩, True.intro⟩, step9726⟩, step9727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2198 : Forces 15 137 10 [1,3,0,6,0,0,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4443⟩, True.intro⟩, step4444⟩, step4445⟩, True.intro⟩, step4446⟩, True.intro⟩, step4447⟩, step4448⟩, step4449⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
