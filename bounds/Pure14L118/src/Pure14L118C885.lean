import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39644 : Forces 14 118 11 [1,6,0,8,0,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step39645 : Forces 14 118 11 [1,6,10,8,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step75777 : Forces 14 118 12 [1,6,0,8,10,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step75778 : Forces 14 118 12 [1,6,11,8,10,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step123460 : Forces 14 118 13 [1,6,0,8,10,9,11,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step123461 : Forces 14 118 13 [1,6,12,8,10,9,11,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step123462 : Forces 14 118 13 [1,6,0,8,10,9,11,4,12,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step123463 : Forces 14 118 13 [1,6,0,8,10,9,11,4,0,12,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35281493894984a4a34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step123464 : Forces 14 118 13 [1,6,0,8,10,9,11,4,0,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75779 : Forces 14 118 12 [1,6,0,8,10,9,11,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123462⟩, step123463⟩, step123464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75780 : Forces 14 118 12 [1,6,0,8,10,9,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123465 : Forces 14 118 13 [1,6,0,8,10,9,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123466 : Forces 14 118 13 [1,6,12,8,10,9,0,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step155977 : Forces 14 118 14 [1,6,0,8,10,9,12,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step155978 : Forces 14 118 14 [1,6,13,8,10,9,12,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step155979 : Forces 14 118 14 [1,6,0,8,10,9,12,4,13,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step155980 : Forces 14 118 14 [1,6,0,8,10,9,12,4,0,11,13,3,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step123467 : Forces 14 118 13 [1,6,0,8,10,9,12,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155979⟩, True.intro⟩, step155980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123468 : Forces 14 118 13 [1,6,0,8,10,9,0,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step155981 : Forces 14 118 14 [1,6,0,8,10,9,0,4,0,11,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step155982 : Forces 14 118 14 [1,6,13,8,10,9,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 4 9 13 28 ?_
  decide +kernel

theorem step155983 : Forces 14 118 14 [1,6,0,8,10,9,13,4,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155984 : Forces 14 118 14 [1,6,0,8,10,9,0,4,13,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123469 : Forces 14 118 13 [1,6,0,8,10,9,0,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step155981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155983⟩, True.intro⟩, step155984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75781 : Forces 14 118 12 [1,6,0,8,10,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123467⟩, True.intro⟩, step123468⟩, True.intro⟩, step123469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123470 : Forces 14 118 13 [1,6,0,8,10,9,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123471 : Forces 14 118 13 [1,6,12,8,10,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123472 : Forces 14 118 13 [1,6,0,8,10,9,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123473 : Forces 14 118 13 [1,6,0,8,10,9,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step155985 : Forces 14 118 14 [1,6,0,8,10,9,0,4,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step155986 : Forces 14 118 14 [1,6,13,8,10,9,0,4,0,12,11,3,2] [] Required := by
  refine collision 0 4 9 13 28 ?_
  decide +kernel

theorem step155987 : Forces 14 118 14 [1,6,0,8,10,9,13,4,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step155988 : Forces 14 118 14 [1,6,0,8,10,9,0,4,13,12,11,3,2] [] Required := by
  refine priced 9998 [(417,p 0xa92730939441c834618830c2),(416,p 0x992730839441c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step123474 : Forces 14 118 13 [1,6,0,8,10,9,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step155985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155987⟩, True.intro⟩, step155988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75782 : Forces 14 118 12 [1,6,0,8,10,9,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123472⟩, True.intro⟩, step123473⟩, step123474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39646 : Forces 14 118 11 [1,6,0,8,10,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75779⟩, True.intro⟩, step75780⟩, step75781⟩, step75782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75783 : Forces 14 118 12 [1,6,0,8,0,9,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step75784 : Forces 14 118 12 [1,6,11,8,0,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step75785 : Forces 14 118 12 [1,6,0,8,11,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step123475 : Forces 14 118 13 [1,6,0,8,0,9,10,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step123476 : Forces 14 118 13 [1,6,12,8,0,9,10,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123477 : Forces 14 118 13 [1,6,0,8,12,9,10,4,11,0,0,3,2] [] Required := by
  refine priced 5002 [(349,p 0x6db35491aa40a51c528c3c618830c2),(116,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123478 : Forces 14 118 13 [1,6,0,8,0,9,10,4,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step123479 : Forces 14 118 13 [1,6,0,8,0,9,10,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step75786 : Forces 14 118 12 [1,6,0,8,0,9,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123476⟩, True.intro⟩, step123477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123478⟩, step123479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123480 : Forces 14 118 13 [1,6,0,8,0,9,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123481 : Forces 14 118 13 [1,6,12,8,0,9,10,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123482 : Forces 14 118 13 [1,6,0,8,12,9,10,4,0,11,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123483 : Forces 14 118 13 [1,6,0,8,0,9,10,4,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step123484 : Forces 14 118 13 [1,6,0,8,0,9,10,4,0,11,12,3,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step75787 : Forces 14 118 12 [1,6,0,8,0,9,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123481⟩, True.intro⟩, step123482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123483⟩, True.intro⟩, step123484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75788 : Forces 14 118 12 [1,6,0,8,0,9,10,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39647 : Forces 14 118 11 [1,6,0,8,0,9,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75784⟩, True.intro⟩, step75785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75786⟩, step75787⟩, step75788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75789 : Forces 14 118 12 [1,6,0,8,0,9,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step75790 : Forces 14 118 12 [1,6,11,8,0,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step75791 : Forces 14 118 12 [1,6,0,8,11,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123485 : Forces 14 118 13 [1,6,0,8,0,9,11,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step123486 : Forces 14 118 13 [1,6,12,8,0,9,11,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step123487 : Forces 14 118 13 [1,6,0,8,12,9,11,4,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123488 : Forces 14 118 13 [1,6,0,8,0,9,11,4,10,12,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a86ad2356826414834518828c2),(694,p 0x1b356a1e314824418820c2),(278,p 0x356b1a314824418820c2)] ?_
  decide +kernel

theorem step123489 : Forces 14 118 13 [1,6,0,8,0,9,11,4,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75792 : Forces 14 118 12 [1,6,0,8,0,9,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123486⟩, True.intro⟩, step123487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123488⟩, step123489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75793 : Forces 14 118 12 [1,6,0,8,0,9,0,4,10,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step75794 : Forces 14 118 12 [1,6,0,8,0,9,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39648 : Forces 14 118 11 [1,6,0,8,0,9,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75790⟩, True.intro⟩, step75791⟩, True.intro⟩, step75792⟩, True.intro⟩, True.intro⟩, step75793⟩, step75794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75795 : Forces 14 118 12 [1,6,0,8,0,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step75796 : Forces 14 118 12 [1,6,11,8,0,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51529282641cc3c62902946),(1,p 0xd9ab51529282641cc3462902946),(1,p 0xd96b51529282641cc3462902946)] ?_
  decide +kernel

theorem step123490 : Forces 14 118 13 [1,6,0,8,11,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123491 : Forces 14 118 13 [1,6,12,8,11,9,0,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step155989 : Forces 14 118 14 [1,6,0,8,11,9,12,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step155990 : Forces 14 118 14 [1,6,13,8,11,9,12,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step155991 : Forces 14 118 14 [1,6,0,8,11,9,12,4,13,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step155992 : Forces 14 118 14 [1,6,0,8,11,9,12,4,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step123492 : Forces 14 118 13 [1,6,0,8,11,9,12,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155991⟩, True.intro⟩, step155992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123493 : Forces 14 118 13 [1,6,0,8,11,9,0,4,12,10,0,3,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step155993 : Forces 14 118 14 [1,6,0,8,11,9,0,4,0,10,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step155994 : Forces 14 118 14 [1,6,13,8,11,9,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step155995 : Forces 14 118 14 [1,6,0,8,11,9,13,4,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155996 : Forces 14 118 14 [1,6,0,8,11,9,0,4,13,10,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step123494 : Forces 14 118 13 [1,6,0,8,11,9,0,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step155993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155995⟩, True.intro⟩, step155996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75797 : Forces 14 118 12 [1,6,0,8,11,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123492⟩, True.intro⟩, step123493⟩, True.intro⟩, step123494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123495 : Forces 14 118 13 [1,6,0,8,0,9,11,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123496 : Forces 14 118 13 [1,6,12,8,0,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step123497 : Forces 14 118 13 [1,6,0,8,12,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123498 : Forces 14 118 13 [1,6,0,8,0,9,11,4,12,10,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step123499 : Forces 14 118 13 [1,6,0,8,0,9,11,4,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75798 : Forces 14 118 12 [1,6,0,8,0,9,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123496⟩, True.intro⟩, step123497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123498⟩, True.intro⟩, step123499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75799 : Forces 14 118 12 [1,6,0,8,0,9,0,4,11,10,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step123500 : Forces 14 118 13 [1,6,0,8,0,9,0,4,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step123501 : Forces 14 118 13 [1,6,12,8,0,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step123502 : Forces 14 118 13 [1,6,0,8,12,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step123503 : Forces 14 118 13 [1,6,0,8,0,9,12,4,0,10,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123504 : Forces 14 118 13 [1,6,0,8,0,9,0,4,12,10,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step75800 : Forces 14 118 12 [1,6,0,8,0,9,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step123500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123501⟩, True.intro⟩, step123502⟩, True.intro⟩, step123503⟩, True.intro⟩, step123504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39649 : Forces 14 118 11 [1,6,0,8,0,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75796⟩, True.intro⟩, step75797⟩, True.intro⟩, step75798⟩, True.intro⟩, step75799⟩, True.intro⟩, step75800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75801 : Forces 14 118 12 [1,6,0,8,0,9,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step75802 : Forces 14 118 12 [1,6,11,8,0,9,0,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(1818,p 0x36a92941120e61a3148),(909,p 0xaa64a50447398314a),(909,p 0x94a4294a),(1819,p 0x4a52)] ?_
  decide +kernel

theorem step123505 : Forces 14 118 13 [1,6,0,8,11,9,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123506 : Forces 14 118 13 [1,6,12,8,11,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step171424 : Forces 14 118 15 [1,6,0,8,11,9,12,4,0,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step171425 : Forces 14 118 15 [1,6,14,8,11,9,12,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171426 : Forces 14 118 15 [1,6,0,8,11,9,12,4,14,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step186156 : Forces 14 118 18 [1,6,0,8,11,9,12,4,0,14,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step186157 : Forces 14 118 18 [1,6,17,8,11,9,12,4,0,14,10,3,2] [] Required := by
  refine collision 0 3 9 11 24 ?_
  decide +kernel

theorem step186158 : Forces 14 118 18 [1,6,0,8,11,9,12,4,17,14,10,3,2] [] Required := by
  refine collision 3 8 8 12 44 ?_
  decide +kernel

theorem step184301 : Forces 14 118 17 [1,6,0,8,11,9,12,4,0,14,10,3,2] [] Required := by
  refine splitGap ?_ step186156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179649 : Forces 14 118 16 [1,6,0,8,11,9,12,4,0,14,10,3,2] [] Required := by
  refine advance 6 8 ?_ step184301
  decide +kernel

theorem step171427 : Forces 14 118 15 [1,6,0,8,11,9,12,4,0,14,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179649
  decide +kernel

theorem step155997 : Forces 14 118 14 [1,6,0,8,11,9,12,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step171424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171426⟩, step171427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123507 : Forces 14 118 13 [1,6,0,8,11,9,12,4,0,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155997
  decide +kernel

theorem step171428 : Forces 14 118 15 [1,6,0,8,11,9,0,4,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step171429 : Forces 14 118 15 [1,6,14,8,11,9,0,4,12,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step171430 : Forces 14 118 15 [1,6,0,8,11,9,14,4,12,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step171431 : Forces 14 118 15 [1,6,0,8,11,9,0,4,12,14,10,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step155998 : Forces 14 118 14 [1,6,0,8,11,9,0,4,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step171428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171430⟩, True.intro⟩, True.intro⟩, step171431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123508 : Forces 14 118 13 [1,6,0,8,11,9,0,4,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155998
  decide +kernel

theorem step171432 : Forces 14 118 15 [1,6,0,8,11,9,0,4,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171433 : Forces 14 118 15 [1,6,14,8,11,9,0,4,0,12,10,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step171434 : Forces 14 118 15 [1,6,0,8,11,9,14,4,0,12,10,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step171435 : Forces 14 118 15 [1,6,0,8,11,9,0,4,14,12,10,3,2] [] Required := by
  refine priced 10001 [(19,p 0xa92730939449c83c618830c2),(651,p 0xa92730839439c834518828c2),(10,p 0x992730739439c82c418820c2),(19,p 0x4c939839ca24418820c2),(349,p 0x4c839839ca24418820c2),(161,p 0x2641cc24418820c2),(113,p 0x39ce)] ?_
  decide +kernel

theorem step155999 : Forces 14 118 14 [1,6,0,8,11,9,0,4,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step171432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171434⟩, True.intro⟩, step171435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123509 : Forces 14 118 13 [1,6,0,8,11,9,0,4,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155999
  decide +kernel

theorem step75803 : Forces 14 118 12 [1,6,0,8,11,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step123505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123507⟩, True.intro⟩, step123508⟩, step123509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75804 : Forces 14 118 12 [1,6,0,8,0,9,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75805 : Forces 14 118 12 [1,6,0,8,0,9,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step123510 : Forces 14 118 13 [1,6,0,8,0,9,0,4,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step123511 : Forces 14 118 13 [1,6,12,8,0,9,0,4,0,11,10,3,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step123512 : Forces 14 118 13 [1,6,0,8,12,9,0,4,0,11,10,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step123513 : Forces 14 118 13 [1,6,0,8,0,9,12,4,0,11,10,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step123514 : Forces 14 118 13 [1,6,0,8,0,9,0,4,12,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step75806 : Forces 14 118 12 [1,6,0,8,0,9,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step123510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123511⟩, True.intro⟩, step123512⟩, True.intro⟩, step123513⟩, True.intro⟩, step123514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39650 : Forces 14 118 11 [1,6,0,8,0,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step75801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75802⟩, True.intro⟩, step75803⟩, True.intro⟩, step75804⟩, True.intro⟩, step75805⟩, step75806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21305 : Forces 14 118 10 [1,6,0,8,0,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39645⟩, True.intro⟩, step39646⟩, True.intro⟩, step39647⟩, True.intro⟩, step39648⟩, step39649⟩, step39650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39651 : Forces 14 118 11 [1,6,0,8,0,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step39652 : Forces 14 118 11 [1,6,10,8,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step75807 : Forces 14 118 12 [1,6,0,8,10,0,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step75808 : Forces 14 118 12 [1,6,11,8,10,0,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step123515 : Forces 14 118 13 [1,6,0,8,10,11,9,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step123516 : Forces 14 118 13 [1,6,12,8,10,11,9,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step123517 : Forces 14 118 13 [1,6,0,8,10,11,9,4,12,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step123518 : Forces 14 118 13 [1,6,0,8,10,11,9,4,0,12,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35281493894984a4a34518828c2),(833,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step171436 : Forces 14 118 15 [1,6,0,8,10,11,9,4,0,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step171437 : Forces 14 118 15 [1,6,14,8,10,11,9,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step171438 : Forces 14 118 15 [1,6,0,8,10,11,9,4,14,0,12,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step171439 : Forces 14 118 15 [1,6,0,8,10,11,9,4,0,14,12,3,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step156000 : Forces 14 118 14 [1,6,0,8,10,11,9,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step171436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171438⟩, step171439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123519 : Forces 14 118 13 [1,6,0,8,10,11,9,4,0,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156000
  decide +kernel

theorem step75809 : Forces 14 118 12 [1,6,0,8,10,11,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123517⟩, step123518⟩, step123519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123520 : Forces 14 118 13 [1,6,0,8,10,0,9,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123521 : Forces 14 118 13 [1,6,12,8,10,0,9,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123522 : Forces 14 118 13 [1,6,0,8,10,12,9,4,11,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step123523 : Forces 14 118 13 [1,6,0,8,10,0,9,4,11,12,0,3,2] [] Required := by
  refine priced 10000 [(217,p 0xd9ab50d5a46ad04c9314418834518828c2),(435,p 0xd9ab50d5a45ad04c831439882c518828c2),(435,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123524 : Forces 14 118 13 [1,6,0,8,10,0,9,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step75810 : Forces 14 118 12 [1,6,0,8,10,0,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123521⟩, True.intro⟩, True.intro⟩, step123522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123523⟩, step123524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123525 : Forces 14 118 13 [1,6,0,8,10,0,9,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123526 : Forces 14 118 13 [1,6,12,8,10,0,9,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step171440 : Forces 14 118 15 [1,6,0,8,10,12,9,4,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171441 : Forces 14 118 15 [1,6,14,8,10,12,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171442 : Forces 14 118 15 [1,6,0,8,10,12,9,4,14,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step171443 : Forces 14 118 15 [1,6,0,8,10,12,9,4,0,11,14,3,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step156001 : Forces 14 118 14 [1,6,0,8,10,12,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step171440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171442⟩, True.intro⟩, step171443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123527 : Forces 14 118 13 [1,6,0,8,10,12,9,4,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156001
  decide +kernel

theorem step171444 : Forces 14 118 15 [1,6,0,8,10,0,9,4,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171445 : Forces 14 118 15 [1,6,14,8,10,0,9,4,12,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad44473143188)] ?_
  decide +kernel

theorem step171446 : Forces 14 118 15 [1,6,0,8,10,14,9,4,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step171447 : Forces 14 118 15 [1,6,0,8,10,0,9,4,12,11,14,3,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step156002 : Forces 14 118 14 [1,6,0,8,10,0,9,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step171444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171445⟩, True.intro⟩, True.intro⟩, step171446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123528 : Forces 14 118 13 [1,6,0,8,10,0,9,4,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156002
  decide +kernel

theorem step171448 : Forces 14 118 15 [1,6,0,8,10,0,9,4,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171449 : Forces 14 118 15 [1,6,14,8,10,0,9,4,0,11,12,3,2] [] Required := by
  refine collision 1 4 9 13 28 ?_
  decide +kernel

theorem step171450 : Forces 14 118 15 [1,6,0,8,10,14,9,4,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step171451 : Forces 14 118 15 [1,6,0,8,10,0,9,4,14,11,12,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step156003 : Forces 14 118 14 [1,6,0,8,10,0,9,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step171448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171449⟩, True.intro⟩, True.intro⟩, step171450⟩, True.intro⟩, True.intro⟩, step171451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123529 : Forces 14 118 13 [1,6,0,8,10,0,9,4,0,11,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156003
  decide +kernel

theorem step75811 : Forces 14 118 12 [1,6,0,8,10,0,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123526⟩, True.intro⟩, True.intro⟩, step123527⟩, True.intro⟩, True.intro⟩, step123528⟩, True.intro⟩, step123529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123530 : Forces 14 118 13 [1,6,0,8,10,0,9,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123531 : Forces 14 118 13 [1,6,12,8,10,0,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step179650 : Forces 14 118 16 [1,6,0,8,10,12,9,4,0,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179651 : Forces 14 118 16 [1,6,15,8,10,12,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step179652 : Forces 14 118 16 [1,6,0,8,10,12,9,4,15,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step179653 : Forces 14 118 16 [1,6,0,8,10,12,9,4,0,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step171452 : Forces 14 118 15 [1,6,0,8,10,12,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step179650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179652⟩, step179653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156004 : Forces 14 118 14 [1,6,0,8,10,12,9,4,0,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171452
  decide +kernel

theorem step123532 : Forces 14 118 13 [1,6,0,8,10,12,9,4,0,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step156004
  decide +kernel

theorem step123533 : Forces 14 118 13 [1,6,0,8,10,0,9,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step179654 : Forces 14 118 16 [1,6,0,8,10,0,9,4,0,12,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179655 : Forces 14 118 16 [1,6,15,8,10,0,9,4,0,12,11,3,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step179656 : Forces 14 118 16 [1,6,0,8,10,15,9,4,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step179657 : Forces 14 118 16 [1,6,0,8,10,0,9,4,15,12,11,3,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step171453 : Forces 14 118 15 [1,6,0,8,10,0,9,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step179654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179655⟩, True.intro⟩, True.intro⟩, step179656⟩, True.intro⟩, True.intro⟩, step179657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156005 : Forces 14 118 14 [1,6,0,8,10,0,9,4,0,12,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171453
  decide +kernel

theorem step123534 : Forces 14 118 13 [1,6,0,8,10,0,9,4,0,12,11,3,2] [] Required := by
  refine advance 6 8 ?_ step156005
  decide +kernel

theorem step75812 : Forces 14 118 12 [1,6,0,8,10,0,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123531⟩, True.intro⟩, True.intro⟩, step123532⟩, True.intro⟩, True.intro⟩, step123533⟩, step123534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39653 : Forces 14 118 11 [1,6,0,8,10,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75808⟩, True.intro⟩, True.intro⟩, step75809⟩, True.intro⟩, True.intro⟩, step75810⟩, step75811⟩, step75812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75813 : Forces 14 118 12 [1,6,0,8,0,10,9,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step75814 : Forces 14 118 12 [1,6,11,8,0,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step75815 : Forces 14 118 12 [1,6,0,8,11,10,9,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step123535 : Forces 14 118 13 [1,6,0,8,0,10,9,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step123536 : Forces 14 118 13 [1,6,12,8,0,10,9,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123537 : Forces 14 118 13 [1,6,0,8,12,10,9,4,11,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step123538 : Forces 14 118 13 [1,6,0,8,0,10,9,4,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step123539 : Forces 14 118 13 [1,6,0,8,0,10,9,4,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step75816 : Forces 14 118 12 [1,6,0,8,0,10,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123536⟩, True.intro⟩, step123537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123538⟩, step123539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123540 : Forces 14 118 13 [1,6,0,8,0,10,9,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123541 : Forces 14 118 13 [1,6,12,8,0,10,9,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123542 : Forces 14 118 13 [1,6,0,8,12,10,9,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(244,p 0xd9ab51b312814938a4984a4a34518828c2),(244,p 0x6cd5a8a94940a49c4a4c2c418820c2),(975,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123543 : Forces 14 118 13 [1,6,0,8,0,10,9,4,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step123544 : Forces 14 118 13 [1,6,0,8,0,10,9,4,0,11,12,3,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step75817 : Forces 14 118 12 [1,6,0,8,0,10,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123541⟩, True.intro⟩, step123542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123543⟩, True.intro⟩, step123544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123545 : Forces 14 118 13 [1,6,0,8,0,10,9,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123546 : Forces 14 118 13 [1,6,12,8,0,10,9,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step179658 : Forces 14 118 16 [1,6,0,8,12,10,9,4,0,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step179659 : Forces 14 118 16 [1,6,15,8,12,10,9,4,0,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step179660 : Forces 14 118 16 [1,6,0,8,12,10,9,4,15,0,11,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179661 : Forces 14 118 16 [1,6,0,8,12,10,9,4,0,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step171454 : Forces 14 118 15 [1,6,0,8,12,10,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step179658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179660⟩, step179661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156006 : Forces 14 118 14 [1,6,0,8,12,10,9,4,0,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171454
  decide +kernel

theorem step123547 : Forces 14 118 13 [1,6,0,8,12,10,9,4,0,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step156006
  decide +kernel

theorem step123548 : Forces 14 118 13 [1,6,0,8,0,10,9,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step123549 : Forces 14 118 13 [1,6,0,8,0,10,9,4,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step75818 : Forces 14 118 12 [1,6,0,8,0,10,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123546⟩, True.intro⟩, step123547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123548⟩, step123549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39654 : Forces 14 118 11 [1,6,0,8,0,10,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75814⟩, True.intro⟩, step75815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75816⟩, step75817⟩, step75818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75819 : Forces 14 118 12 [1,6,0,8,0,0,9,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step75820 : Forces 14 118 12 [1,6,11,8,0,0,9,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1250,p 0xdb25292294814a3913c52902946),(833,p 0x1b54a52489a2948),(417,p 0x6d529491a294a)] ?_
  decide +kernel

theorem step123550 : Forces 14 118 13 [1,6,0,8,11,0,9,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step123551 : Forces 14 118 13 [1,6,12,8,11,0,9,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123552 : Forces 14 118 13 [1,6,0,8,11,12,9,4,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step123553 : Forces 14 118 13 [1,6,0,8,11,0,9,4,10,12,0,3,2] [] Required := by
  refine priced 10000 [(217,p 0xd9ab50d5a46ad04c9314418834518828c2),(435,p 0xd9ab50d5a45ad04c831439882c518828c2),(435,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step123554 : Forces 14 118 13 [1,6,0,8,11,0,9,4,10,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step75821 : Forces 14 118 12 [1,6,0,8,11,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123551⟩, True.intro⟩, True.intro⟩, step123552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123553⟩, step123554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123555 : Forces 14 118 13 [1,6,0,8,0,11,9,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step123556 : Forces 14 118 13 [1,6,12,8,0,11,9,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step123557 : Forces 14 118 13 [1,6,0,8,12,11,9,4,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step123558 : Forces 14 118 13 [1,6,0,8,0,11,9,4,10,12,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step123559 : Forces 14 118 13 [1,6,0,8,0,11,9,4,10,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step75822 : Forces 14 118 12 [1,6,0,8,0,11,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step123555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123556⟩, True.intro⟩, step123557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123558⟩, step123559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75823 : Forces 14 118 12 [1,6,0,8,0,0,9,4,10,11,0,3,2] [] Required := by
  refine priced 5000 [(263,p 0x366ad435691ab40b59caa6414834518828c2),(395,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step75824 : Forces 14 118 12 [1,6,0,8,0,0,9,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39655 : Forces 14 118 11 [1,6,0,8,0,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75820⟩, True.intro⟩, step75821⟩, step75822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75823⟩, step75824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75825 : Forces 14 118 12 [1,6,0,8,0,0,9,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step75826 : Forces 14 118 12 [1,6,11,8,0,0,9,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step123560 : Forces 14 118 13 [1,6,0,8,11,0,9,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123561 : Forces 14 118 13 [1,6,12,8,11,0,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step171455 : Forces 14 118 15 [1,6,0,8,11,12,9,4,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step171456 : Forces 14 118 15 [1,6,14,8,11,12,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step171457 : Forces 14 118 15 [1,6,0,8,11,12,9,4,14,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step171458 : Forces 14 118 15 [1,6,0,8,11,12,9,4,0,10,14,3,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step156007 : Forces 14 118 14 [1,6,0,8,11,12,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step171455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171457⟩, True.intro⟩, step171458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123562 : Forces 14 118 13 [1,6,0,8,11,12,9,4,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step156007
  decide +kernel

theorem step123563 : Forces 14 118 13 [1,6,0,8,11,0,9,4,12,10,0,3,2] [] Required := by
  refine priced 73 [(1,p 0xd9ab50d5a46ad0549314418834518828c2),(4,p 0xd9ab50d5a45ad04c831439882c518828c2),(3,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step171459 : Forces 14 118 15 [1,6,0,8,11,0,9,4,0,10,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171460 : Forces 14 118 15 [1,6,14,8,11,0,9,4,0,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step171461 : Forces 14 118 15 [1,6,0,8,11,14,9,4,0,10,12,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step171462 : Forces 14 118 15 [1,6,0,8,11,0,9,4,14,10,12,3,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step156008 : Forces 14 118 14 [1,6,0,8,11,0,9,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step171459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171460⟩, True.intro⟩, True.intro⟩, step171461⟩, True.intro⟩, True.intro⟩, step171462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123564 : Forces 14 118 13 [1,6,0,8,11,0,9,4,0,10,12,3,2] [] Required := by
  refine advance 6 8 ?_ step156008
  decide +kernel

theorem step75827 : Forces 14 118 12 [1,6,0,8,11,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123561⟩, True.intro⟩, True.intro⟩, step123562⟩, True.intro⟩, True.intro⟩, step123563⟩, True.intro⟩, step123564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123565 : Forces 14 118 13 [1,6,0,8,0,11,9,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step123566 : Forces 14 118 13 [1,6,12,8,0,11,9,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step123567 : Forces 14 118 13 [1,6,0,8,12,11,9,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123568 : Forces 14 118 13 [1,6,0,8,0,11,9,4,12,10,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a86ad2356826414834518828c2),(476,p 0x1b356a2231482c418820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step123569 : Forces 14 118 13 [1,6,0,8,0,11,9,4,0,10,12,3,2] [] Required := by
  refine priced 2500 [(43,p 0x6cd4a06a4e292626414834518828c2),(345,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step75828 : Forces 14 118 12 [1,6,0,8,0,11,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123566⟩, True.intro⟩, step123567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123568⟩, True.intro⟩, step123569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75829 : Forces 14 118 12 [1,6,0,8,0,0,9,4,11,10,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step75830 : Forces 14 118 12 [1,6,0,8,0,0,9,4,0,10,11,3,2] [] Required := by
  refine priced 10000 [(303,p 0xd9a940a49c9a241482c518828c2),(1061,p 0xa94940949c89e314824418820c2),(151,p 0xa94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step39656 : Forces 14 118 11 [1,6,0,8,0,0,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75826⟩, True.intro⟩, step75827⟩, step75828⟩, True.intro⟩, True.intro⟩, step75829⟩, True.intro⟩, step75830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39657 : Forces 14 118 11 [1,6,0,8,0,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21306 : Forces 14 118 10 [1,6,0,8,0,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39652⟩, True.intro⟩, step39653⟩, step39654⟩, True.intro⟩, True.intro⟩, step39655⟩, step39656⟩, step39657⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
