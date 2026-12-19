import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32064 : Forces 14 118 11 [1,3,0,0,0,6,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c44f34518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(2,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step32065 : Forces 14 118 11 [1,3,10,0,0,6,8,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step59628 : Forces 14 118 12 [1,3,0,10,0,6,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step59629 : Forces 14 118 12 [1,3,11,10,0,6,8,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step59630 : Forces 14 118 12 [1,3,0,10,11,6,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102489 : Forces 14 118 13 [1,3,0,10,0,6,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102490 : Forces 14 118 13 [1,3,12,10,0,6,8,9,11,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a3148)] ?_
  decide +kernel

theorem step102491 : Forces 14 118 13 [1,3,0,10,12,6,8,9,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step102492 : Forces 14 118 13 [1,3,0,10,0,6,8,9,11,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102493 : Forces 14 118 13 [1,3,0,10,0,6,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59631 : Forces 14 118 12 [1,3,0,10,0,6,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102490⟩, True.intro⟩, step102491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102492⟩, step102493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102494 : Forces 14 118 13 [1,3,0,10,0,6,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102495 : Forces 14 118 13 [1,3,12,10,0,6,8,9,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step102496 : Forces 14 118 13 [1,3,0,10,12,6,8,9,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102497 : Forces 14 118 13 [1,3,0,10,0,6,8,9,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102498 : Forces 14 118 13 [1,3,0,10,0,6,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59632 : Forces 14 118 12 [1,3,0,10,0,6,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102495⟩, True.intro⟩, step102496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102497⟩, True.intro⟩, step102498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102499 : Forces 14 118 13 [1,3,0,10,0,6,8,9,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102500 : Forces 14 118 13 [1,3,12,10,0,6,8,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102501 : Forces 14 118 13 [1,3,0,10,12,6,8,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step142781 : Forces 14 118 14 [1,3,0,10,0,6,8,9,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142782 : Forces 14 118 14 [1,3,13,10,0,6,8,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142783 : Forces 14 118 14 [1,3,0,10,13,6,8,9,12,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step142784 : Forces 14 118 14 [1,3,0,10,0,6,8,9,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step102502 : Forces 14 118 13 [1,3,0,10,0,6,8,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step142781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142782⟩, True.intro⟩, step142783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102503 : Forces 14 118 13 [1,3,0,10,0,6,8,9,0,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step59633 : Forces 14 118 12 [1,3,0,10,0,6,8,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step102499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102500⟩, True.intro⟩, step102501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102502⟩, step102503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32066 : Forces 14 118 11 [1,3,0,10,0,6,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59629⟩, True.intro⟩, step59630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59631⟩, step59632⟩, step59633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59634 : Forces 14 118 12 [1,3,0,0,10,6,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step59635 : Forces 14 118 12 [1,3,11,0,10,6,8,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step59636 : Forces 14 118 12 [1,3,0,11,10,6,8,9,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102504 : Forces 14 118 13 [1,3,0,0,10,6,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102505 : Forces 14 118 13 [1,3,12,0,10,6,8,9,11,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102506 : Forces 14 118 13 [1,3,0,12,10,6,8,9,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step102507 : Forces 14 118 13 [1,3,0,0,10,6,8,9,11,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102508 : Forces 14 118 13 [1,3,0,0,10,6,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59637 : Forces 14 118 12 [1,3,0,0,10,6,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102505⟩, step102506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102507⟩, step102508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102509 : Forces 14 118 13 [1,3,0,0,10,6,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102510 : Forces 14 118 13 [1,3,12,0,10,6,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102511 : Forces 14 118 13 [1,3,0,12,10,6,8,9,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step102512 : Forces 14 118 13 [1,3,0,0,10,6,8,9,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102513 : Forces 14 118 13 [1,3,0,0,10,6,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59638 : Forces 14 118 12 [1,3,0,0,10,6,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102510⟩, step102511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102512⟩, True.intro⟩, step102513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59639 : Forces 14 118 12 [1,3,0,0,10,6,8,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32067 : Forces 14 118 11 [1,3,0,0,10,6,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59635⟩, step59636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59637⟩, step59638⟩, step59639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59640 : Forces 14 118 12 [1,3,0,0,0,6,8,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step59641 : Forces 14 118 12 [1,3,11,0,0,6,8,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102514 : Forces 14 118 13 [1,3,0,11,0,6,8,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step102515 : Forces 14 118 13 [1,3,12,11,0,6,8,9,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step102516 : Forces 14 118 13 [1,3,0,11,12,6,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step142785 : Forces 14 118 14 [1,3,0,11,0,6,8,9,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142786 : Forces 14 118 14 [1,3,13,11,0,6,8,9,10,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step142787 : Forces 14 118 14 [1,3,0,11,13,6,8,9,10,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142788 : Forces 14 118 14 [1,3,0,11,0,6,8,9,10,12,13,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102517 : Forces 14 118 13 [1,3,0,11,0,6,8,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142786⟩, True.intro⟩, step142787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102518 : Forces 14 118 13 [1,3,0,11,0,6,8,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59642 : Forces 14 118 12 [1,3,0,11,0,6,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102515⟩, True.intro⟩, step102516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102517⟩, step102518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59643 : Forces 14 118 12 [1,3,0,0,11,6,8,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102519 : Forces 14 118 13 [1,3,0,0,0,6,8,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step102520 : Forces 14 118 13 [1,3,12,0,0,6,8,9,10,11,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e68841842082102),(1428,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step142789 : Forces 14 118 14 [1,3,0,12,0,6,8,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142790 : Forces 14 118 14 [1,3,13,12,0,6,8,9,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step142791 : Forces 14 118 14 [1,3,0,12,13,6,8,9,10,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142792 : Forces 14 118 14 [1,3,0,12,0,6,8,9,10,11,13,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102521 : Forces 14 118 13 [1,3,0,12,0,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step142789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142790⟩, True.intro⟩, step142791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142793 : Forces 14 118 14 [1,3,0,0,12,6,8,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142794 : Forces 14 118 14 [1,3,13,0,12,6,8,9,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step142795 : Forces 14 118 14 [1,3,0,13,12,6,8,9,10,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step142796 : Forces 14 118 14 [1,3,0,0,12,6,8,9,10,11,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step102522 : Forces 14 118 13 [1,3,0,0,12,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step142793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142794⟩, step142795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102523 : Forces 14 118 13 [1,3,0,0,0,6,8,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59644 : Forces 14 118 12 [1,3,0,0,0,6,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102520⟩, step102521⟩, step102522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102524 : Forces 14 118 13 [1,3,0,0,0,6,8,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step102525 : Forces 14 118 13 [1,3,12,0,0,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step142797 : Forces 14 118 14 [1,3,0,12,0,6,8,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142798 : Forces 14 118 14 [1,3,13,12,0,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142799 : Forces 14 118 14 [1,3,0,12,13,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142800 : Forces 14 118 14 [1,3,0,12,0,6,8,9,10,13,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step102526 : Forces 14 118 13 [1,3,0,12,0,6,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step142797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142798⟩, True.intro⟩, step142799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102527 : Forces 14 118 13 [1,3,0,0,12,6,8,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step102528 : Forces 14 118 13 [1,3,0,0,0,6,8,9,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step59645 : Forces 14 118 12 [1,3,0,0,0,6,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step102524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102525⟩, step102526⟩, step102527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32068 : Forces 14 118 11 [1,3,0,0,0,6,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59641⟩, step59642⟩, step59643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59644⟩, step59645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59646 : Forces 14 118 12 [1,3,0,0,0,6,8,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step59647 : Forces 14 118 12 [1,3,11,0,0,6,8,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step102529 : Forces 14 118 13 [1,3,0,11,0,6,8,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102530 : Forces 14 118 13 [1,3,12,11,0,6,8,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step102531 : Forces 14 118 13 [1,3,0,11,12,6,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step142801 : Forces 14 118 14 [1,3,0,11,0,6,8,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142802 : Forces 14 118 14 [1,3,13,11,0,6,8,9,12,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step142803 : Forces 14 118 14 [1,3,0,11,13,6,8,9,12,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142804 : Forces 14 118 14 [1,3,0,11,0,6,8,9,12,10,13,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step102532 : Forces 14 118 13 [1,3,0,11,0,6,8,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142802⟩, True.intro⟩, step142803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102533 : Forces 14 118 13 [1,3,0,11,0,6,8,9,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59648 : Forces 14 118 12 [1,3,0,11,0,6,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102530⟩, True.intro⟩, step102531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102532⟩, True.intro⟩, step102533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59649 : Forces 14 118 12 [1,3,0,0,11,6,8,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102534 : Forces 14 118 13 [1,3,0,0,0,6,8,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step142805 : Forces 14 118 14 [1,3,12,0,0,6,8,9,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step142806 : Forces 14 118 14 [1,3,12,13,0,6,8,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step142807 : Forces 14 118 14 [1,3,12,0,13,6,8,9,11,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a088e41862083102),(5,p 0xc5ac2108)] ?_
  decide +kernel

theorem step142808 : Forces 14 118 14 [1,3,12,0,0,6,8,9,11,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102535 : Forces 14 118 13 [1,3,12,0,0,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step142805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142806⟩, step142807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142809 : Forces 14 118 14 [1,3,0,12,0,6,8,9,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142810 : Forces 14 118 14 [1,3,13,12,0,6,8,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step142811 : Forces 14 118 14 [1,3,0,12,13,6,8,9,11,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142812 : Forces 14 118 14 [1,3,0,12,0,6,8,9,11,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102536 : Forces 14 118 13 [1,3,0,12,0,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step142809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142810⟩, True.intro⟩, step142811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142813 : Forces 14 118 14 [1,3,0,0,12,6,8,9,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142814 : Forces 14 118 14 [1,3,13,0,12,6,8,9,11,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step142815 : Forces 14 118 14 [1,3,0,13,12,6,8,9,11,10,0,5,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab50d5a45ad034618830c2),(833,p 0x6cd5a85ad224418820c2)] ?_
  decide +kernel

theorem step142816 : Forces 14 118 14 [1,3,0,0,12,6,8,9,11,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102537 : Forces 14 118 13 [1,3,0,0,12,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step142813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142814⟩, step142815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102538 : Forces 14 118 13 [1,3,0,0,0,6,8,9,11,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step59650 : Forces 14 118 12 [1,3,0,0,0,6,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102535⟩, step102536⟩, step102537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59651 : Forces 14 118 12 [1,3,0,0,0,6,8,9,0,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step32069 : Forces 14 118 11 [1,3,0,0,0,6,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59647⟩, step59648⟩, step59649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59650⟩, True.intro⟩, step59651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32070 : Forces 14 118 11 [1,3,0,0,0,6,8,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17388 : Forces 14 118 10 [1,3,0,0,0,6,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32065⟩, step32066⟩, step32067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32068⟩, step32069⟩, step32070⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
