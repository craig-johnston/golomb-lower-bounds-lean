import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28110 : Forces 14 118 11 [1,3,0,7,0,5,9,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28111 : Forces 14 118 11 [1,3,10,7,0,5,9,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step28112 : Forces 14 118 11 [1,3,0,7,10,5,9,0,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db6d52907128308414420834518828c2)] ?_
  decide +kernel

theorem step51741 : Forces 14 118 12 [1,3,0,7,0,5,9,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step51742 : Forces 14 118 12 [1,3,11,7,0,5,9,10,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step51743 : Forces 14 118 12 [1,3,0,7,11,5,9,10,0,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xdb6d96940a49c4a4c34518828c2),(172,p 0xdb6b94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step90719 : Forces 14 118 13 [1,3,0,7,0,5,9,10,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step90720 : Forces 14 118 13 [1,3,12,7,0,5,9,10,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step90721 : Forces 14 118 13 [1,3,0,7,12,5,9,10,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step134774 : Forces 14 118 14 [1,3,0,7,0,5,9,10,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134775 : Forces 14 118 14 [1,3,13,7,0,5,9,10,11,12,0,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step134776 : Forces 14 118 14 [1,3,0,7,13,5,9,10,11,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step134777 : Forces 14 118 14 [1,3,0,7,0,5,9,10,11,12,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90722 : Forces 14 118 13 [1,3,0,7,0,5,9,10,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step134774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134775⟩, True.intro⟩, step134776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134778 : Forces 14 118 14 [1,3,0,7,0,5,9,10,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134779 : Forces 14 118 14 [1,3,13,7,0,5,9,10,11,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step134780 : Forces 14 118 14 [1,3,0,7,13,5,9,10,11,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step134781 : Forces 14 118 14 [1,3,0,7,0,5,9,10,11,13,12,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step90723 : Forces 14 118 13 [1,3,0,7,0,5,9,10,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step134778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134779⟩, True.intro⟩, step134780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51744 : Forces 14 118 12 [1,3,0,7,0,5,9,10,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step90719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90720⟩, True.intro⟩, step90721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90722⟩, step90723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90724 : Forces 14 118 13 [1,3,0,7,0,5,9,10,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90725 : Forces 14 118 13 [1,3,12,7,0,5,9,10,0,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step90726 : Forces 14 118 13 [1,3,0,7,12,5,9,10,0,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step134782 : Forces 14 118 14 [1,3,0,7,0,5,9,10,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134783 : Forces 14 118 14 [1,3,13,7,0,5,9,10,12,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step134784 : Forces 14 118 14 [1,3,0,7,13,5,9,10,12,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step134785 : Forces 14 118 14 [1,3,0,7,0,5,9,10,12,11,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step90727 : Forces 14 118 13 [1,3,0,7,0,5,9,10,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step134782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134783⟩, True.intro⟩, step134784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90728 : Forces 14 118 13 [1,3,0,7,0,5,9,10,0,11,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step51745 : Forces 14 118 12 [1,3,0,7,0,5,9,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step90724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90725⟩, True.intro⟩, step90726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90727⟩, True.intro⟩, step90728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51746 : Forces 14 118 12 [1,3,0,7,0,5,9,10,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step28113 : Forces 14 118 11 [1,3,0,7,0,5,9,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step51741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51742⟩, True.intro⟩, step51743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51744⟩, step51745⟩, step51746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51747 : Forces 14 118 12 [1,3,0,7,0,5,9,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51748 : Forces 14 118 12 [1,3,11,7,0,5,9,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step51749 : Forces 14 118 12 [1,3,0,7,11,5,9,0,10,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step90729 : Forces 14 118 13 [1,3,0,7,0,5,9,11,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step90730 : Forces 14 118 13 [1,3,12,7,0,5,9,11,10,0,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b6ca52452903c62902946),(953,p 0xdb6529229481e3148),(476,p 0x6d529491e3148)] ?_
  decide +kernel

theorem step90731 : Forces 14 118 13 [1,3,0,7,12,5,9,11,10,0,0,6,2] [] Required := by
  refine priced 9996 [(149,p 0x6db354916a40a51c528c3c718838c2),(448,p 0x6db354916a40a51c528c3c618830c2),(149,p 0x36d9aa48a520528e3c618830c2)] ?_
  decide +kernel

theorem step134786 : Forces 14 118 14 [1,3,0,7,0,5,9,11,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134787 : Forces 14 118 14 [1,3,13,7,0,5,9,11,10,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step134788 : Forces 14 118 14 [1,3,0,7,13,5,9,11,10,12,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step134789 : Forces 14 118 14 [1,3,0,7,0,5,9,11,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90732 : Forces 14 118 13 [1,3,0,7,0,5,9,11,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step134786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134787⟩, True.intro⟩, step134788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90733 : Forces 14 118 13 [1,3,0,7,0,5,9,11,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51750 : Forces 14 118 12 [1,3,0,7,0,5,9,11,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step90729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90730⟩, True.intro⟩, step90731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90732⟩, step90733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90734 : Forces 14 118 13 [1,3,0,7,0,5,9,0,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90735 : Forces 14 118 13 [1,3,12,7,0,5,9,0,10,11,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a26420e21061a3148)] ?_
  decide +kernel

theorem step90736 : Forces 14 118 13 [1,3,0,7,12,5,9,0,10,11,0,6,2] [] Required := by
  refine priced 10002 [(439,p 0x1b356a1ab4972907148309414420834618830c2),(87,p 0xd9ab50c5a4a948389418420a24418820c2),(702,p 0x6cd5a85ad24c941c420c24418820c2)] ?_
  decide +kernel

theorem step90737 : Forces 14 118 13 [1,3,0,7,0,5,9,12,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step90738 : Forces 14 118 13 [1,3,0,7,0,5,9,0,10,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51751 : Forces 14 118 12 [1,3,0,7,0,5,9,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step90734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90735⟩, True.intro⟩, step90736⟩, True.intro⟩, True.intro⟩, step90737⟩, True.intro⟩, True.intro⟩, step90738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90739 : Forces 14 118 13 [1,3,0,7,0,5,9,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90740 : Forces 14 118 13 [1,3,12,7,0,5,9,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step90741 : Forces 14 118 13 [1,3,0,7,12,5,9,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step134790 : Forces 14 118 14 [1,3,0,7,0,5,9,12,10,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134791 : Forces 14 118 14 [1,3,13,7,0,5,9,12,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step174140 : Forces 14 118 16 [1,3,0,7,13,5,9,12,10,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174141 : Forces 14 118 16 [1,3,15,7,13,5,9,12,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174142 : Forces 14 118 16 [1,3,0,7,13,5,9,12,10,15,11,6,2] [] Required := by
  refine collision 3 7 9 13 34 ?_
  decide +kernel

theorem step161747 : Forces 14 118 15 [1,3,0,7,13,5,9,12,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step174140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134792 : Forces 14 118 14 [1,3,0,7,13,5,9,12,10,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step161747
  decide +kernel

theorem step134793 : Forces 14 118 14 [1,3,0,7,0,5,9,12,10,13,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step90742 : Forces 14 118 13 [1,3,0,7,0,5,9,12,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step134790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134791⟩, True.intro⟩, step134792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90743 : Forces 14 118 13 [1,3,0,7,0,5,9,0,10,12,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51752 : Forces 14 118 12 [1,3,0,7,0,5,9,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step90739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90740⟩, True.intro⟩, step90741⟩, True.intro⟩, True.intro⟩, step90742⟩, True.intro⟩, step90743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28114 : Forces 14 118 11 [1,3,0,7,0,5,9,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step51747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51748⟩, True.intro⟩, step51749⟩, True.intro⟩, True.intro⟩, step51750⟩, True.intro⟩, step51751⟩, step51752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51753 : Forces 14 118 12 [1,3,0,7,0,5,9,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51754 : Forces 14 118 12 [1,3,11,7,0,5,9,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step51755 : Forces 14 118 12 [1,3,0,7,11,5,9,0,0,10,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46d72907148308414420834618830c2),(769,p 0x1b356a32a928388418420a2c418820c2)] ?_
  decide +kernel

theorem step90744 : Forces 14 118 13 [1,3,0,7,0,5,9,11,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90745 : Forces 14 118 13 [1,3,12,7,0,5,9,11,0,10,0,6,2] [] Required := by
  refine priced 4998 [(128,p 0x1b356a36525029271493111ca40e51862883142),(513,p 0x1b356a2a525025271e3148),(128,p 0x1b356a2a4a5025271e3148)] ?_
  decide +kernel

theorem step90746 : Forces 14 118 13 [1,3,0,7,12,5,9,11,0,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step134794 : Forces 14 118 14 [1,3,0,7,0,5,9,11,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134795 : Forces 14 118 14 [1,3,13,7,0,5,9,11,12,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step134796 : Forces 14 118 14 [1,3,0,7,13,5,9,11,12,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step134797 : Forces 14 118 14 [1,3,0,7,0,5,9,11,12,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step90747 : Forces 14 118 13 [1,3,0,7,0,5,9,11,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step134794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134795⟩, True.intro⟩, step134796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90748 : Forces 14 118 13 [1,3,0,7,0,5,9,11,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51756 : Forces 14 118 12 [1,3,0,7,0,5,9,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step90744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90745⟩, True.intro⟩, step90746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90747⟩, True.intro⟩, step90748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90749 : Forces 14 118 13 [1,3,0,7,0,5,9,0,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90750 : Forces 14 118 13 [1,3,12,7,0,5,9,0,11,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a26420e21061a3148)] ?_
  decide +kernel

theorem step90751 : Forces 14 118 13 [1,3,0,7,12,5,9,0,11,10,0,6,2] [] Required := by
  refine priced 10002 [(439,p 0x1b356a1ab4972907148309414420834618830c2),(87,p 0xd9ab50c5a4a948389418420a24418820c2),(702,p 0x6cd5a85ad24c941c420c24418820c2)] ?_
  decide +kernel

theorem step90752 : Forces 14 118 13 [1,3,0,7,0,5,9,12,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step90753 : Forces 14 118 13 [1,3,0,7,0,5,9,0,11,10,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51757 : Forces 14 118 12 [1,3,0,7,0,5,9,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step90749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90750⟩, True.intro⟩, step90751⟩, True.intro⟩, True.intro⟩, step90752⟩, True.intro⟩, True.intro⟩, step90753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51758 : Forces 14 118 12 [1,3,0,7,0,5,9,0,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step28115 : Forces 14 118 11 [1,3,0,7,0,5,9,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step51753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51754⟩, True.intro⟩, step51755⟩, True.intro⟩, True.intro⟩, step51756⟩, step51757⟩, True.intro⟩, step51758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51759 : Forces 14 118 12 [1,3,0,7,0,5,9,0,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step51760 : Forces 14 118 12 [1,3,11,7,0,5,9,0,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step51761 : Forces 14 118 12 [1,3,0,7,11,5,9,0,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step90754 : Forces 14 118 13 [1,3,0,7,0,5,9,11,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90755 : Forces 14 118 13 [1,3,12,7,0,5,9,11,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step90756 : Forces 14 118 13 [1,3,0,7,12,5,9,11,0,0,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5c94a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step134798 : Forces 14 118 14 [1,3,0,7,0,5,9,11,12,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134799 : Forces 14 118 14 [1,3,13,7,0,5,9,11,12,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134800 : Forces 14 118 14 [1,3,0,7,13,5,9,11,12,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step134801 : Forces 14 118 14 [1,3,0,7,0,5,9,11,12,13,10,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step90757 : Forces 14 118 13 [1,3,0,7,0,5,9,11,12,0,10,6,2] [] Required := by
  refine splitGap ?_ step134798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134799⟩, True.intro⟩, step134800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90758 : Forces 14 118 13 [1,3,0,7,0,5,9,11,0,12,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step51762 : Forces 14 118 12 [1,3,0,7,0,5,9,11,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step90754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90755⟩, True.intro⟩, step90756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90757⟩, step90758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90759 : Forces 14 118 13 [1,3,0,7,0,5,9,0,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step90760 : Forces 14 118 13 [1,3,12,7,0,5,9,0,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step134802 : Forces 14 118 14 [1,3,0,7,12,5,9,0,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step134803 : Forces 14 118 14 [1,3,13,7,12,5,9,0,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134804 : Forces 14 118 14 [1,3,0,7,12,5,9,13,11,0,10,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step134805 : Forces 14 118 14 [1,3,0,7,12,5,9,0,11,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step90761 : Forces 14 118 13 [1,3,0,7,12,5,9,0,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step134802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134804⟩, True.intro⟩, step134805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134806 : Forces 14 118 14 [1,3,0,7,0,5,9,12,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134807 : Forces 14 118 14 [1,3,13,7,0,5,9,12,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134808 : Forces 14 118 14 [1,3,0,7,13,5,9,12,11,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step134809 : Forces 14 118 14 [1,3,0,7,0,5,9,12,11,13,10,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step90762 : Forces 14 118 13 [1,3,0,7,0,5,9,12,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step134806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134807⟩, True.intro⟩, step134808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90763 : Forces 14 118 13 [1,3,0,7,0,5,9,0,11,12,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51763 : Forces 14 118 12 [1,3,0,7,0,5,9,0,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step90759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90760⟩, True.intro⟩, step90761⟩, True.intro⟩, True.intro⟩, step90762⟩, True.intro⟩, step90763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51764 : Forces 14 118 12 [1,3,0,7,0,5,9,0,0,11,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e25061e394824418820c2),(834,p 0xba6420e21061e394824418820c2)] ?_
  decide +kernel

theorem step28116 : Forces 14 118 11 [1,3,0,7,0,5,9,0,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step51759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51760⟩, True.intro⟩, step51761⟩, True.intro⟩, True.intro⟩, step51762⟩, step51763⟩, step51764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14915 : Forces 14 118 10 [1,3,0,7,0,5,9,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28111⟩, True.intro⟩, step28112⟩, True.intro⟩, True.intro⟩, step28113⟩, step28114⟩, step28115⟩, step28116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28117 : Forces 14 118 11 [1,3,0,7,0,5,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28118 : Forces 14 118 11 [1,3,10,7,0,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step28119 : Forces 14 118 11 [1,3,0,7,10,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 87 [(1,p 0x6db6cc4a0a92730939441c834618830c2),(2,p 0x6db6cc4a0a92730839441c834618830c2),(1,p 0x6db6cb4a0a92730839441c834618830c2),(3,p 0x6db6cb4a0a92730839441c834518828c2),(1,p 0x6db5ca4a0990730839441c82c518828c2)] ?_
  decide +kernel

theorem step51765 : Forces 14 118 12 [1,3,0,7,0,5,10,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step51766 : Forces 14 118 12 [1,3,11,7,0,5,10,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step51767 : Forces 14 118 12 [1,3,0,7,11,5,10,9,0,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xdb6d96940a49c4a4c34518828c2),(172,p 0xdb6b94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step90764 : Forces 14 118 13 [1,3,0,7,0,5,10,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step90765 : Forces 14 118 13 [1,3,12,7,0,5,10,9,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step90766 : Forces 14 118 13 [1,3,0,7,12,5,10,9,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step134810 : Forces 14 118 14 [1,3,0,7,0,5,10,9,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134811 : Forces 14 118 14 [1,3,13,7,0,5,10,9,11,12,0,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step134812 : Forces 14 118 14 [1,3,0,7,13,5,10,9,11,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step134813 : Forces 14 118 14 [1,3,0,7,0,5,10,9,11,12,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step90767 : Forces 14 118 13 [1,3,0,7,0,5,10,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step134810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134811⟩, True.intro⟩, step134812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90768 : Forces 14 118 13 [1,3,0,7,0,5,10,9,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51768 : Forces 14 118 12 [1,3,0,7,0,5,10,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step90764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90765⟩, True.intro⟩, step90766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90767⟩, step90768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90769 : Forces 14 118 13 [1,3,0,7,0,5,10,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90770 : Forces 14 118 13 [1,3,12,7,0,5,10,9,0,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step90771 : Forces 14 118 13 [1,3,0,7,12,5,10,9,0,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step134814 : Forces 14 118 14 [1,3,0,7,0,5,10,9,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134815 : Forces 14 118 14 [1,3,13,7,0,5,10,9,12,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step134816 : Forces 14 118 14 [1,3,0,7,13,5,10,9,12,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad234518828c2)] ?_
  decide +kernel

theorem step134817 : Forces 14 118 14 [1,3,0,7,0,5,10,9,12,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90772 : Forces 14 118 13 [1,3,0,7,0,5,10,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step134814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134815⟩, True.intro⟩, step134816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90773 : Forces 14 118 13 [1,3,0,7,0,5,10,9,0,11,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step51769 : Forces 14 118 12 [1,3,0,7,0,5,10,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step90769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90770⟩, True.intro⟩, step90771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90772⟩, True.intro⟩, step90773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51770 : Forces 14 118 12 [1,3,0,7,0,5,10,9,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step28120 : Forces 14 118 11 [1,3,0,7,0,5,10,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step51765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51766⟩, True.intro⟩, step51767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51768⟩, step51769⟩, step51770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51771 : Forces 14 118 12 [1,3,0,7,0,5,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51772 : Forces 14 118 12 [1,3,11,7,0,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x36d9aa48b520a9473111ca40c51862883142),(217,p 0x6d7294914a41324e61a3148),(870,p 0x6d7294914a4111ce61a2948),(435,p 0x365294447398314a)] ?_
  decide +kernel

theorem step51773 : Forces 14 118 12 [1,3,0,7,11,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step90774 : Forces 14 118 13 [1,3,0,7,0,5,11,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step90775 : Forces 14 118 13 [1,3,12,7,0,5,11,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step90776 : Forces 14 118 13 [1,3,0,7,12,5,11,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step134818 : Forces 14 118 14 [1,3,0,7,0,5,11,9,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134819 : Forces 14 118 14 [1,3,13,7,0,5,11,9,10,12,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step134820 : Forces 14 118 14 [1,3,0,7,13,5,11,9,10,12,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step134821 : Forces 14 118 14 [1,3,0,7,0,5,11,9,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step90777 : Forces 14 118 13 [1,3,0,7,0,5,11,9,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step134818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134819⟩, True.intro⟩, step134820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90778 : Forces 14 118 13 [1,3,0,7,0,5,11,9,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51774 : Forces 14 118 12 [1,3,0,7,0,5,11,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step90774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90775⟩, True.intro⟩, step90776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90777⟩, step90778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90779 : Forces 14 118 13 [1,3,0,7,0,5,0,9,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90780 : Forces 14 118 13 [1,3,12,7,0,5,0,9,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step90781 : Forces 14 118 13 [1,3,0,7,12,5,0,9,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step90782 : Forces 14 118 13 [1,3,0,7,0,5,12,9,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step90783 : Forces 14 118 13 [1,3,0,7,0,5,0,9,10,11,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51775 : Forces 14 118 12 [1,3,0,7,0,5,0,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step90779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90780⟩, True.intro⟩, step90781⟩, True.intro⟩, step90782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51776 : Forces 14 118 12 [1,3,0,7,0,5,0,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28121 : Forces 14 118 11 [1,3,0,7,0,5,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step51771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51772⟩, True.intro⟩, step51773⟩, True.intro⟩, step51774⟩, True.intro⟩, True.intro⟩, step51775⟩, step51776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51777 : Forces 14 118 12 [1,3,0,7,0,5,0,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51778 : Forces 14 118 12 [1,3,11,7,0,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step51779 : Forces 14 118 12 [1,3,0,7,11,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step90784 : Forces 14 118 13 [1,3,0,7,0,5,11,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step90785 : Forces 14 118 13 [1,3,12,7,0,5,11,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step90786 : Forces 14 118 13 [1,3,0,7,12,5,11,9,0,10,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step134822 : Forces 14 118 14 [1,3,0,7,0,5,11,9,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step134823 : Forces 14 118 14 [1,3,13,7,0,5,11,9,12,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step134824 : Forces 14 118 14 [1,3,0,7,13,5,11,9,12,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step134825 : Forces 14 118 14 [1,3,0,7,0,5,11,9,12,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step90787 : Forces 14 118 13 [1,3,0,7,0,5,11,9,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step134822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134823⟩, True.intro⟩, step134824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90788 : Forces 14 118 13 [1,3,0,7,0,5,11,9,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step51780 : Forces 14 118 12 [1,3,0,7,0,5,11,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step90784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90785⟩, True.intro⟩, step90786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90787⟩, True.intro⟩, step90788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90789 : Forces 14 118 13 [1,3,0,7,0,5,0,9,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step90790 : Forces 14 118 13 [1,3,12,7,0,5,0,9,11,10,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a3148)] ?_
  decide +kernel

theorem step90791 : Forces 14 118 13 [1,3,0,7,12,5,0,9,11,10,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0x1b356a1ab48d5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step90792 : Forces 14 118 13 [1,3,0,7,0,5,12,9,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step90793 : Forces 14 118 13 [1,3,0,7,0,5,0,9,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step51781 : Forces 14 118 12 [1,3,0,7,0,5,0,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step90789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90790⟩, True.intro⟩, step90791⟩, True.intro⟩, step90792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90794 : Forces 14 118 13 [1,3,0,7,0,5,0,9,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step90795 : Forces 14 118 13 [1,3,12,7,0,5,0,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step90796 : Forces 14 118 13 [1,3,0,7,12,5,0,9,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step90797 : Forces 14 118 13 [1,3,0,7,0,5,12,9,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step90798 : Forces 14 118 13 [1,3,0,7,0,5,0,9,12,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step51782 : Forces 14 118 12 [1,3,0,7,0,5,0,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step90794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90795⟩, True.intro⟩, step90796⟩, True.intro⟩, step90797⟩, True.intro⟩, step90798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28122 : Forces 14 118 11 [1,3,0,7,0,5,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step51777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51778⟩, True.intro⟩, step51779⟩, True.intro⟩, step51780⟩, True.intro⟩, step51781⟩, True.intro⟩, step51782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51783 : Forces 14 118 12 [1,3,0,7,0,5,0,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51784 : Forces 14 118 12 [1,3,11,7,0,5,0,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step51785 : Forces 14 118 12 [1,3,0,7,11,5,0,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step51786 : Forces 14 118 12 [1,3,0,7,0,5,11,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step90799 : Forces 14 118 13 [1,3,0,7,0,5,0,9,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90800 : Forces 14 118 13 [1,3,12,7,0,5,0,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step90801 : Forces 14 118 13 [1,3,0,7,12,5,0,9,11,0,10,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step134826 : Forces 14 118 14 [1,3,0,7,0,5,12,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134827 : Forces 14 118 14 [1,3,13,7,0,5,12,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134828 : Forces 14 118 14 [1,3,0,7,13,5,12,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step134829 : Forces 14 118 14 [1,3,0,7,0,5,12,9,11,13,10,6,2] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step90802 : Forces 14 118 13 [1,3,0,7,0,5,12,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step134826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134827⟩, True.intro⟩, step134828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134830 : Forces 14 118 14 [1,3,0,7,0,5,0,9,11,12,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step134831 : Forces 14 118 14 [1,3,13,7,0,5,0,9,11,12,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134832 : Forces 14 118 14 [1,3,0,7,13,5,0,9,11,12,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step134833 : Forces 14 118 14 [1,3,0,7,0,5,13,9,11,12,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step90803 : Forces 14 118 13 [1,3,0,7,0,5,0,9,11,12,10,6,2] [] Required := by
  refine splitGap ?_ step134830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134831⟩, True.intro⟩, step134832⟩, True.intro⟩, step134833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51787 : Forces 14 118 12 [1,3,0,7,0,5,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step90799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90800⟩, True.intro⟩, step90801⟩, True.intro⟩, step90802⟩, True.intro⟩, True.intro⟩, step90803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90804 : Forces 14 118 13 [1,3,0,7,0,5,0,9,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step90805 : Forces 14 118 13 [1,3,12,7,0,5,0,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step134834 : Forces 14 118 14 [1,3,0,7,12,5,0,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step134835 : Forces 14 118 14 [1,3,13,7,12,5,0,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134836 : Forces 14 118 14 [1,3,0,7,12,5,13,9,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step134837 : Forces 14 118 14 [1,3,0,7,12,5,0,9,13,11,10,6,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step90806 : Forces 14 118 13 [1,3,0,7,12,5,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step134834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134836⟩, True.intro⟩, step134837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90807 : Forces 14 118 13 [1,3,0,7,0,5,12,9,0,11,10,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step90808 : Forces 14 118 13 [1,3,0,7,0,5,0,9,12,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step51788 : Forces 14 118 12 [1,3,0,7,0,5,0,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step90804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90805⟩, True.intro⟩, step90806⟩, True.intro⟩, step90807⟩, True.intro⟩, step90808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28123 : Forces 14 118 11 [1,3,0,7,0,5,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step51783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51784⟩, True.intro⟩, step51785⟩, True.intro⟩, step51786⟩, True.intro⟩, step51787⟩, step51788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14916 : Forces 14 118 10 [1,3,0,7,0,5,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28118⟩, True.intro⟩, step28119⟩, True.intro⟩, step28120⟩, True.intro⟩, step28121⟩, step28122⟩, step28123⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
